module

public import ABG5.FrameTiling
import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Positive frame children and their full partners

A clipped positive child either has all sides equal to the parent's pitch or
has a truncated coordinate. In a two-width parent every truncated coordinate
has the same remainder. Decrementing precisely those indices produces a full
cube and bounds the number of residuals paired with any full cube.
-/

@[expose] public section

namespace ABG5

noncomputable section

open Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem framePitch_le_width (b : Box ι) (i : ι) : pitch b ≤ b.width i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem frameLe_pitch (b : Box ι) {r : ℝ} (h : ∀ i, r ≤ b.width i) :
    r ≤ pitch b :=
  Finset.le_inf' _ _ fun i _ => h i

private theorem clipped_le_of_pitch_nonneg {s a : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    clipped s a j ≤ s :=
  max_le hs (min_le_left _ _)

private theorem sub_pos_of_clipped_pos {s a : ℝ} {j : ℕ} (hj : 0 < clipped s a j) :
    0 < a-j*s := by
  have h : 0 < min s (a - j*s) := (lt_max_iff.mp hj).resolve_left (lt_irrefl 0)
  exact h.trans_le (min_le_right _ _)

/-- The positive children are exactly the indices inside the coordinatewise
ceilings of the width-to-pitch ratios. This includes the zero-index cube. -/
theorem framePositiveChild_iff_index_lt_ceil {b : Box ι} (hs : 0 < pitch b) (j : ι → ℕ) :
    0 < pitch (subdivide b j) ↔ ∀ i, j i < ⌈b.width i / pitch b⌉₊ := by
  constructor
  · intro hj i
    have h := sub_pos_of_clipped_pos
      (show 0 < clipped (pitch b) (b.width i) (j i) from hj.trans_le (framePitch_le_width _ i))
    exact Nat.lt_ceil.mpr ((lt_div_iff₀ hs).mpr (by linarith))
  · intro hj
    have h (i : ι) : 0 < (subdivide b j).width i := by
      have hlt := (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp (hj i))
      exact (lt_min hs (sub_pos.mpr hlt)).trans_le (le_max_right _ _)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      (subdivide b j).width
    change 0 < Finset.univ.inf' Finset.univ_nonempty (subdivide b j).width
    rw [hi]
    exact h i

/-- There are finitely many actual positive one-step children. -/
theorem finite_framePositiveChildren {b : Box ι} (hs : 0 < pitch b) :
    {j : ι → ℕ | 0 < pitch (subdivide b j)}.Finite := by
  let J (i : ι) := ⌈b.width i / pitch b⌉₊
  let place (u : ∀ i, Fin (J i)) (i : ι) : ℕ := (u i).val
  refine (Set.finite_range place).subset ?_
  intro j hj
  exact ⟨fun i => ⟨j i, (framePositiveChild_iff_index_lt_ceil hs j).mp hj i⟩, rfl⟩

/-- The countable coordinate seams of the first pitch subdivision. -/
def frameCoordinatePlanes (b : Box ι) : Set (ι → ℝ) :=
  ⋃ i : ι, ⋃ k : ℕ, {x | x i = b.corner i + (k : ℝ) * pitch b}

/-- Although each coordinate plane is generally uncountable, the seam is a
countable union of those planes: its index type is `ι × ℕ`. -/
theorem frameCoordinatePlanes_explicit_countable_union (b : Box ι) :
    ∃ f : ι × ℕ → Set (ι → ℝ), frameCoordinatePlanes b = ⋃ q, f q := by
  refine ⟨fun q => {x | x q.1 = b.corner q.1 + (q.2 : ℝ) * pitch b}, ?_⟩
  ext x
  simp [frameCoordinatePlanes]

theorem countable_frameCoordinatePlane_family (b : Box ι) :
    Set.Countable (Set.range (fun q : ι × ℕ =>
      {x : ι → ℝ | x q.1 = b.corner q.1 + (q.2 : ℝ) * pitch b})) :=
  Set.countable_range _

/-- Away from the countable coordinate seams, every point of a positive-width
frame interior belongs to a literal one-step `subdivide` child. -/
theorem frameInterior_sdiff_coordinatePlanes_subset_one_step_children
    (b : Box ι) (hpitch : 0 < pitch b) :
    frameInterior b \ frameCoordinatePlanes b ⊆
      ⋃ j : ι → ℕ, frameInterior (subdivide b j) := by
  intro x hx
  let j : ι → ℕ := fun i => ⌊(x i - b.corner i) / pitch b⌋₊
  refine mem_iUnion.mpr ⟨j, ?_⟩
  intro i
  have hxi := hx.1 i
  have ht0 : 0 ≤ (x i - b.corner i) / pitch b :=
    div_nonneg (by linarith [hxi.1]) hpitch.le
  have hfloor : (j i : ℝ) ≤ (x i - b.corner i) / pitch b := by
    dsimp [j]
    exact Nat.floor_le ht0
  have hfloor_lt : (x i - b.corner i) / pitch b < (j i : ℝ) + 1 := by
    dsimp [j]
    simpa using Nat.lt_floor_add_one ((x i - b.corner i) / pitch b)
  have hne : x i ≠ b.corner i + (j i : ℝ) * pitch b := by
    intro he
    apply hx.2
    refine mem_iUnion.mpr ⟨i, ?_⟩
    refine mem_iUnion.mpr ⟨j i, ?_⟩
    exact he
  have hlow : b.corner i + (j i : ℝ) * pitch b < x i := by
    have hle : b.corner i + (j i : ℝ) * pitch b ≤ x i := by
      apply (le_div_iff₀ hpitch).mp at hfloor
      linarith
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have huppitch : x i < b.corner i + ((j i : ℝ) + 1) * pitch b := by
    apply (div_lt_iff₀ hpitch).mp at hfloor_lt
    linarith
  have huparent : x i < b.corner i + b.width i := hxi.2
  have hrem : 0 < b.width i - (j i : ℝ) * pitch b := by
    linarith
  have hmin : 0 < min (pitch b) (b.width i - (j i : ℝ) * pitch b) :=
    lt_min hpitch hrem
  change b.corner i + (j i : ℝ) * pitch b < x i ∧
    x i < b.corner i + (j i : ℝ) * pitch b + clipped (pitch b) (b.width i) (j i)
  refine ⟨hlow, ?_⟩
  rw [clipped, max_eq_right hmin.le]
  have hu₁ : x i - (b.corner i + (j i : ℝ) * pitch b) < pitch b := by
    linarith [huppitch]
  have hu₂ : x i - (b.corner i + (j i : ℝ) * pitch b) <
      b.width i - (j i : ℝ) * pitch b := by
    linarith [huparent]
  have hu : x i - (b.corner i + (j i : ℝ) * pitch b) <
      min (pitch b) (b.width i - (j i : ℝ) * pitch b) :=
    lt_min hu₁ hu₂
  linarith

private theorem pitch_subdivide_pos_of_mem_frameInterior (b : Box ι) (j : ι → ℕ)
    {x : ι → ℝ} (hx : x ∈ frameInterior (subdivide b j)) :
    0 < pitch (subdivide b j) := by
  change 0 < Finset.univ.inf' Finset.univ_nonempty (subdivide b j).width
  refine (Finset.lt_inf'_iff _).2 fun i _ => ?_
  have h := hx i
  change b.corner i + (j i : ℝ) * pitch b < x i ∧
    x i < b.corner i + (j i : ℝ) * pitch b + (subdivide b j).width i at h
  linarith

private theorem frameInterior_subdivide_subset_sdiff_coordinatePlanes
    (b : Box ι) (hpitch : 0 < pitch b)
    (j : ι → ℕ) :
    frameInterior (subdivide b j) ⊆ frameInterior b \ frameCoordinatePlanes b := by
  intro x hx
  constructor
  · intro i
    have h := hx i
    change b.corner i + (j i : ℝ) * pitch b < x i ∧
      x i < b.corner i + (j i : ℝ) * pitch b + clipped (pitch b) (b.width i) (j i) at h
    have hj : 0 ≤ (j i : ℝ) * pitch b := mul_nonneg (Nat.cast_nonneg _) hpitch.le
    have hclip : 0 < clipped (pitch b) (b.width i) (j i) := by linarith [h.1, h.2]
    have hmin : 0 < min (pitch b) (b.width i - (j i : ℝ) * pitch b) := by
      change 0 < max 0 (min (pitch b) (b.width i - (j i : ℝ) * pitch b)) at hclip
      exact (lt_max_iff.mp hclip).resolve_left (lt_irrefl 0)
    have hclip_eq : clipped (pitch b) (b.width i) (j i) =
        min (pitch b) (b.width i - (j i : ℝ) * pitch b) := by
      rw [clipped, max_eq_right hmin.le]
    have hmin_le := min_le_right (pitch b) (b.width i - (j i : ℝ) * pitch b)
    rw [hclip_eq] at h
    exact ⟨by linarith, by linarith⟩
  · intro hplane
    rcases mem_iUnion.mp hplane with ⟨i, hplane⟩
    rcases mem_iUnion.mp hplane with ⟨k, hk⟩
    have h := hx i
    change b.corner i + (j i : ℝ) * pitch b < x i ∧
      x i < b.corner i + (j i : ℝ) * pitch b + clipped (pitch b) (b.width i) (j i) at h
    have hclip : 0 < clipped (pitch b) (b.width i) (j i) := by linarith [h.1, h.2]
    have hmin : 0 < min (pitch b) (b.width i - (j i : ℝ) * pitch b) := by
      change 0 < max 0 (min (pitch b) (b.width i - (j i : ℝ) * pitch b)) at hclip
      exact (lt_max_iff.mp hclip).resolve_left (lt_irrefl 0)
    have hclip_eq : clipped (pitch b) (b.width i) (j i) =
        min (pitch b) (b.width i - (j i : ℝ) * pitch b) := by
      rw [clipped, max_eq_right hmin.le]
    rw [hclip_eq] at h
    have hupper : x i < b.corner i + ((j i : ℝ) + 1) * pitch b := by
      have hmin_le := min_le_left (pitch b) (b.width i - (j i : ℝ) * pitch b)
      linarith
    change x i = b.corner i + (k : ℝ) * pitch b at hk
    rcases le_total k (j i) with hkj | hkj
    · have hcast : (k : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hkj
      have hmul := mul_le_mul_of_nonneg_right hcast hpitch.le
      linarith
    · rcases hkj.eq_or_lt with rfl | hlt
      · linarith
      · have hkj' : j i + 1 ≤ k := Nat.succ_le_iff.mpr hlt
        have hcast : (j i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkj'
        have hmul := mul_le_mul_of_nonneg_right hcast hpitch.le
        linarith

/-- Exact one-step partition of the open frame away from its coordinate grid
seams, retaining only children of positive pitch. -/
theorem frameInterior_sdiff_coordinatePlanes_eq_positive_children
    (b : Box ι) (hpitch : 0 < pitch b) :
    frameInterior b \ frameCoordinatePlanes b =
      ⋃ j : {j : ι → ℕ // 0 < pitch (subdivide b j)}, frameInterior (subdivide b j) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp
      (frameInterior_sdiff_coordinatePlanes_subset_one_step_children b hpitch hx)
    exact mem_iUnion.mpr ⟨⟨j, pitch_subdivide_pos_of_mem_frameInterior b j hj⟩, hj⟩
  · refine iUnion_subset fun j => ?_
    exact frameInterior_subdivide_subset_sdiff_coordinatePlanes b hpitch j.val

private theorem frameChild_strict_grid_bounds {b : Box ι} {j : ι → ℕ}
    (hs : 0 < pitch b) {x : ι → ℝ} (hx : x ∈ frameInterior (subdivide b j)) (i : ι) :
    b.corner i + (j i : ℝ)*pitch b < x i ∧
      x i < b.corner i + ((j i : ℝ)+1)*pitch b := by
  have h := hx i
  change b.corner i + (j i : ℝ)*pitch b < x i ∧
    x i < b.corner i + (j i : ℝ)*pitch b + (subdivide b j).width i at h
  have hw : (subdivide b j).width i ≤ pitch b := clipped_le_of_pitch_nonneg hs.le _
  exact ⟨h.1, by linarith [h.2, hw]⟩

/-- Distinct indices have disjoint open child boxes. -/
theorem framePositiveChildren_pairwise_disjoint {b : Box ι} (hs : 0 < pitch b) :
    Pairwise (fun j k : ι → ℕ =>
      Disjoint (frameInterior (subdivide b j)) (frameInterior (subdivide b k))) := by
  intro j k hjk
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
    by_contra! h
    exact hjk (funext h)
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h1 := frameChild_strict_grid_bounds hs hx i
  have h2 := frameChild_strict_grid_bounds hs hy i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hcast : (j i : ℝ)+1 ≤ k i := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hcast hs.le, h1.2, h2.1]
  · have hcast : (k i : ℝ)+1 ≤ j i := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [mul_le_mul_of_nonneg_right hcast hs.le, h2.2, h1.1]

/-- A positive child is geometrically partial when at least one side is
shorter than the parent pitch. The other positive children are full cubes. -/
def framePartialChild (b : Box ι) (j : ι → ℕ) : Prop :=
  0 < pitch (subdivide b j) ∧ ∃ i, (subdivide b j).width i < pitch b

/-- The common residue for the larger width of a two-width parent. -/
def frameWidthRemainder (b : Box ι) (large : ℝ) : ℝ :=
  large - (⌊large / pitch b⌋₊ : ℝ)*pitch b

theorem frameWidthRemainder_nonneg_lt {b : Box ι} (hs : 0 < pitch b)
    {large : ℝ} (hLarge : 0 ≤ large) :
    0 ≤ frameWidthRemainder b large ∧ frameWidthRemainder b large < pitch b := by
  have hlo := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hLarge hs.le))
  have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (large/pitch b))
  unfold frameWidthRemainder
  exact ⟨by linarith, by linarith⟩

private theorem partial_clipped_eq_remainder {s a : ℝ} (hs : 0 < s) (hsa : s ≤ a)
    {j : ℕ} (hpos : 0 < clipped s a j) (hshort : clipped s a j < s) :
    j = ⌊a/s⌋₊ ∧ clipped s a j = a - (⌊a/s⌋₊ : ℝ)*s := by
  have htail := sub_pos_of_clipped_pos hpos
  have htail_lt : a - (j : ℝ)*s < s := by
    by_contra! h
    have hFull : clipped s a j = s := by simp [clipped, min_eq_left h, max_eq_right hs.le]
    exact hshort.ne hFull
  have haj : (j : ℝ) ≤ a/s := (le_div_iff₀ hs).mpr (by linarith)
  have hjA : a/s < (j : ℝ)+1 := (div_lt_iff₀ hs).mpr (by linarith)
  have hindex := ((Nat.floor_eq_iff (div_nonneg (hs.le.trans hsa) hs.le)).mpr ⟨haj, hjA⟩).symm
  refine ⟨hindex, ?_⟩
  change max 0 (min s (a-(j:ℝ)*s)) = _
  rw [min_eq_right htail_lt.le, max_eq_right htail.le, hindex]

/-- Each truncated positive coordinate is at the last grid index of the
larger width. It ends exactly on the corresponding outer parent wall. -/
theorem framePartialChild_coordinate {b : Box ι} (hs : 0 < pitch b)
    {large : ℝ} (hWidths : ∀ i, b.width i = pitch b ∨ b.width i = large)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) (i : ι)
    (hShort : (subdivide b j).width i < pitch b) :
    b.width i = large ∧ j i = ⌊large / pitch b⌋₊ ∧
      (subdivide b j).width i = frameWidthRemainder b large ∧
      (subdivide b j).corner i + (subdivide b j).width i = b.corner i + large := by
  have hPos := hj.trans_le (framePitch_le_width (subdivide b j) i)
  have hLarge : b.width i = large := by
    rcases hWidths i with hSmall | hLarge
    · have hTail := sub_pos_of_clipped_pos (show 0 < clipped (pitch b) (b.width i) (j i) from hPos)
      have hz : j i = 0 := by
        by_contra hn
        have hi : (1 : ℝ) ≤ j i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hm := mul_le_mul_of_nonneg_right hi hs.le
        linarith [one_mul (pitch b)]
      have hFull : (subdivide b j).width i = pitch b := by
        change clipped (pitch b) (b.width i) (j i) = pitch b
        rw [hz, hSmall]
        simp [clipped, max_eq_right hs.le]
      exact (hShort.ne hFull).elim
    · exact hLarge
  have hFit := partial_clipped_eq_remainder hs (framePitch_le_width b i)
    (show 0 < clipped (pitch b) (b.width i) (j i) from hPos) hShort
  rw [hLarge] at hFit
  obtain ⟨hLast, hR⟩ := hFit
  have hWidth : (subdivide b j).width i = frameWidthRemainder b large := by
    change clipped (pitch b) (b.width i) (j i) = _
    simpa only [hLarge, frameWidthRemainder] using hR
  refine ⟨hLarge, hLast, hWidth, ?_⟩
  rw [hWidth, frameWidthRemainder]
  change b.corner i + (j i : ℝ)*pitch b + _ = _
  rw [hLast]
  ring

/-- All partial children of the same two-width parent have the same positive
shorter pitch. Their coordinate widths again take only two values. -/
theorem framePartialChild_pitch_eq_remainder {b : Box ι} (hs : 0 < pitch b)
    {large : ℝ} (hWidths : ∀ i, b.width i = pitch b ∨ b.width i = large)
    {j : ι → ℕ} (hj : framePartialChild b j) :
    0 < frameWidthRemainder b large ∧ frameWidthRemainder b large < pitch b ∧
      pitch (subdivide b j) = frameWidthRemainder b large ∧
      ∀ i, (subdivide b j).width i = pitch (subdivide b j) ∨
        (subdivide b j).width i = pitch b := by
  obtain ⟨hPos, i₀, hShort⟩ := hj
  have hWidth₀ := (framePartialChild_coordinate hs hWidths hPos i₀ hShort).2.2.1
  have hRpos : 0 < frameWidthRemainder b large :=
    hWidth₀ ▸ hPos.trans_le (framePitch_le_width (subdivide b j) i₀)
  have hRlt : frameWidthRemainder b large < pitch b := hWidth₀ ▸ hShort
  have hCases (i : ι) : (subdivide b j).width i = frameWidthRemainder b large ∨
      (subdivide b j).width i = pitch b := by
    have hle : (subdivide b j).width i ≤ pitch b := clipped_le_of_pitch_nonneg hs.le _
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (framePartialChild_coordinate hs hWidths hPos i hlt).2.2.1
    · exact Or.inr heq
  have hPitch : pitch (subdivide b j) = frameWidthRemainder b large := by
    refine le_antisymm ((framePitch_le_width (subdivide b j) i₀).trans_eq hWidth₀) ?_
    exact frameLe_pitch _ fun i => (hCases i).elim (fun h => h.ge) (fun h => h ▸ hRlt.le)
  exact ⟨hRpos, hRlt, hPitch, by simpa only [hPitch] using hCases⟩

/-- A point in a positive partial child is in one of the outer coordinate
strips of width equal to the common remainder. -/
theorem framePartialChild_mem_outer_strip {b : Box ι} (hs : 0 < pitch b)
    {large : ℝ} (hWidths : ∀ i, b.width i = pitch b ∨ b.width i = large)
    {j : ι → ℕ} (hj : framePartialChild b j) {x : ι → ℝ}
    (hx : x ∈ frameInterior (subdivide b j)) :
    ∃ i, b.width i = large ∧
      b.corner i + large - frameWidthRemainder b large < x i ∧ x i < b.corner i + large := by
  obtain ⟨hpos, i, hshort⟩ := hj
  obtain ⟨hwidth, _, hrem, hwall⟩ := framePartialChild_coordinate hs hWidths hpos i hshort
  have hlo := (hx i).1
  have hhi := (hx i).2
  exact ⟨i, hwidth, by linarith, hwall ▸ hhi⟩

/-- A positive child retains a full coordinate from a minimum-width parent
side. A geometrically partial child therefore has both of its two widths. -/
theorem framePositiveChild_exists_full_coordinate {b : Box ι}
    (hs : 0 < pitch b) {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) :
    ∃ i, (subdivide b j).width i = pitch b := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty b.width
  have hwi : b.width i = pitch b := hi.symm
  have hPos := hj.trans_le (framePitch_le_width (subdivide b j) i)
  have hTail := sub_pos_of_clipped_pos (show 0 < clipped (pitch b) (b.width i) (j i) from hPos)
  have hj0 : j i = 0 := by
    by_contra hne
    have hcast : (1 : ℝ) ≤ j i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have hmul := mul_le_mul_of_nonneg_right hcast hs.le
    linarith [one_mul (pitch b)]
  refine ⟨i, ?_⟩
  change clipped (pitch b) (b.width i) (j i) = _
  simp [clipped, hwi, hj0, max_eq_right hs.le]

/-- Clamp a truncated coordinate to its preceding full interval. Leave the
other coordinates at the same indices. -/
def framePartnerIndex (b : Box ι) (j : ι → ℕ) : ι → ℕ :=
  fun i => if (subdivide b j).width i < pitch b then j i - 1 else j i

private theorem frameTruncated_index_pos {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} {i : ι} (hi : (subdivide b j).width i < pitch b) :
    0 < j i := by
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  have hf : (subdivide b j).width i = pitch b := by
    change clipped (pitch b) (b.width i) (j i) = pitch b
    rw [hz]
    simp [clipped, min_eq_left (framePitch_le_width b i), max_eq_right hs.le]
  exact hi.ne hf

/-- A positive child always has a full partner. This part of the pairing
does not require that the parent have only two widths. The partner may be
the zero-index cube emitted by the parent. -/
theorem framePartner_width_eq_pitch {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) (i : ι) :
    (subdivide b (framePartnerIndex b j)).width i = pitch b := by
  by_cases hi : (subdivide b j).width i < pitch b
  · have hjpos := frameTruncated_index_pos hs hi
    have hTail := sub_pos_of_clipped_pos
      (show 0 < clipped (pitch b) (b.width i) (j i) from hj.trans_le (framePitch_le_width _ i))
    have hcast : ((j i - 1 : ℕ) : ℝ) = (j i : ℝ) - 1 := by
      exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ j i from hjpos))
    change clipped (pitch b) (b.width i) (framePartnerIndex b j i) = pitch b
    rw [framePartnerIndex, ite_eq_left hi]
    unfold clipped
    rw [hcast, min_eq_left (by linarith), max_eq_right hs.le]
  · have hWidth : (subdivide b j).width i = pitch b :=
      le_antisymm (clipped_le_of_pitch_nonneg hs.le _) (le_of_not_gt hi)
    change clipped (pitch b) (b.width i) (framePartnerIndex b j i) = pitch b
    rw [framePartnerIndex, ite_eq_right hi]
    exact hWidth

theorem framePartner_pitch_eq {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) :
    pitch (subdivide b (framePartnerIndex b j)) = pitch b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_antisymm ((framePitch_le_width _ i).trans_eq (framePartner_width_eq_pitch hs hj i))
    (frameLe_pitch _ fun k => (framePartner_width_eq_pitch hs hj k).ge)

/-- The full partner emits itself and has no deeper positive emission. -/
theorem framePartner_full_emission {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) :
    frameCubeAt (subdivide b (framePartnerIndex b j)) [] = subdivide b (framePartnerIndex b j) ∧
      ∀ word : FrameWord ι, word ≠ [] → frameCubeSide (subdivide b (framePartnerIndex b j)) word = 0 := by
  apply full_frameCube_emission
  · intro i
    rw [framePartner_pitch_eq hs hj, framePartner_width_eq_pitch hs hj]
  · exact (framePartner_pitch_eq hs hj).symm ▸ hs.le

/-- In the sup metric, every pair of interior points of a child and its
full partner is at distance at most twice the parent pitch. -/
theorem framePartner_interiors_dist_le {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) {x y : ι → ℝ}
    (hx : x ∈ frameInterior (subdivide b j))
    (hy : y ∈ frameInterior (subdivide b (framePartnerIndex b j))) :
    dist x y ≤ 2*pitch b := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2*pitch b)).mpr
  intro i
  rw [Real.dist_eq]
  have hBound : (subdivide b j).width i ≤ pitch b := clipped_le_of_pitch_nonneg hs.le _
  have hxL := (hx i).1
  have hxU := (hx i).2
  have hyL := (hy i).1
  have hyU := (hy i).2
  rw [framePartner_width_eq_pitch hs hj] at hyU
  have hCorner :
      (subdivide b (framePartnerIndex b j)).corner i ≤ (subdivide b j).corner i ∧
      (subdivide b j).corner i ≤ (subdivide b (framePartnerIndex b j)).corner i + pitch b := by
    change b.corner i + (framePartnerIndex b j i : ℝ)*pitch b ≤ b.corner i + (j i : ℝ)*pitch b ∧
      b.corner i + (j i : ℝ)*pitch b ≤ b.corner i + (framePartnerIndex b j i : ℝ)*pitch b + pitch b
    by_cases h : (subdivide b j).width i < pitch b
    · have hcast : ((j i - 1 : ℕ) : ℝ) = (j i : ℝ) - 1 := by
        exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ j i from frameTruncated_index_pos hs h))
      rw [framePartnerIndex, ite_eq_left h, hcast, sub_mul, one_mul]
      constructor <;> linarith
    · rw [framePartnerIndex, ite_eq_right h]
      constructor <;> linarith
  exact abs_le.mpr ⟨by linarith [hCorner.1], by linarith [hCorner.2]⟩

/-- A paired partial child is distinct from its full partner. -/
theorem framePartialChild_partner_ne {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : framePartialChild b j) : framePartnerIndex b j ≠ j := by
  obtain ⟨i, hi⟩ := hj.2
  intro h
  have he := congrFun h i
  have hp := frameTruncated_index_pos hs hi
  rw [framePartnerIndex, ite_eq_left hi] at he
  omega

/-- In Euclidean coordinates the partner lies within twice the parent pitch
times the square root of the number of coordinates. -/
theorem framePartner_interiors_euclidean_dist_le {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : 0 < pitch (subdivide b j)) {x y : ι → ℝ}
    (hx : x ∈ frameInterior (subdivide b j))
    (hy : y ∈ frameInterior (subdivide b (framePartnerIndex b j))) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y) ≤
      2*pitch b*Real.sqrt (Fintype.card ι) := by
  have hd := (dist_pi_le_iff (by positivity : 0 ≤ 2*pitch b)).mp
    (framePartner_interiors_dist_le hs hj hx hy)
  rw [PiLp.dist_eq_of_L2]
  calc
    _ ≤ Real.sqrt (∑ _i : ι, (2*pitch b)^2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hd i) _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ 2*pitch b)]
      ring

/-- The positive partial children assigned to one particular full index. -/
def framePartnerFiber (b : Box ι) (k : ι → ℕ) : Set (ι → ℕ) :=
  {j | framePartialChild b j ∧ framePartnerIndex b j = k}

private def framePartnerMask (b : Box ι) (j : ι → ℕ) : ι → Bool :=
  fun i => decide ((subdivide b j).width i < pitch b)

private theorem framePartnerMask_injective {b : Box ι} {k : ι → ℕ} (hs : 0 < pitch b) :
    Function.Injective (fun j : framePartnerFiber b k => framePartnerMask b j.1) := by
  intro u v huv
  have hRecover (j : framePartnerFiber b k) (i : ι) :
      j.1 i = k i + (framePartnerMask b j.1 i).toNat := by
    have hk : framePartnerIndex b j.1 i = k i := congrFun j.property.2 i
    rw [← hk]
    by_cases h : (subdivide b j.1).width i < pitch b
    · have hpos := frameTruncated_index_pos hs h
      simp [framePartnerIndex, framePartnerMask, h]
      omega
    · simp [framePartnerIndex, framePartnerMask, h]
  apply Subtype.ext
  funext i
  have hm : framePartnerMask b u.1 i = framePartnerMask b v.1 i := congrFun huv i
  rw [hRecover u i, hRecover v i, hm]

theorem finite_framePartner_fiber {b : Box ι} (hs : 0 < pitch b) (k : ι → ℕ) :
    (framePartnerFiber b k).Finite := by
  let _ : Finite (framePartnerFiber b k) := Finite.of_injective _ (framePartnerMask_injective hs)
  exact Set.toFinite _

/-- At most `2^d - 1` positive partial children are assigned to any full
index. A fibre embeds into the coordinate masks and omits the empty mask. -/
theorem framePartner_fiber_ncard {b : Box ι} (hs : 0 < pitch b) (k : ι → ℕ) :
    (framePartnerFiber b k).ncard < 2 ^ Fintype.card ι := by
  classical
  let _ : Fintype (framePartnerFiber b k) := (finite_framePartner_fiber hs k).fintype
  have h := Fintype.card_lt_of_injective_of_notMem
    (fun j : framePartnerFiber b k => framePartnerMask b j.1) (framePartnerMask_injective hs)
    (b := fun _ : ι => false) ?_
  · simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fun, Fintype.card_bool] using h
  · rintro ⟨⟨j, hj, _⟩, hMask⟩
    obtain ⟨i, hi⟩ := hj.2
    simpa [framePartnerMask, hi] using congrFun hMask i

end

end ABG5
