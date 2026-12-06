module

public import ABG5.Geometry
public import Mathlib.Data.Set.Finite.List

@[expose] public section

namespace ABG5

open Set
open scoped BigOperators

/-- A recursive step follows a clipped box with a nonzero index vector. -/
abbrev FrameIndex (ι : Type*) := {j : ι → ℕ // j ≠ 0}

abbrev FrameWord (ι : Type*) := List (FrameIndex ι)

section Tiling

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The box at the end of a fixed address, including addresses of dormant calls. -/
noncomputable def frameBoxAt (b : Box ι) (word : FrameWord ι) : Box ι :=
  follow b (word.map Subtype.val)

/-- A call emits its one minimum-side cube. All other indices, including full
clipped cubes, are handled by recursive calls. -/
noncomputable def frameCubeAt (b : Box ι) (word : FrameWord ι) : Box ι :=
  let c := frameBoxAt b word
  ⟨c.corner, fun _ => pitch c⟩

noncomputable def frameCubeSide (b : Box ι) (word : FrameWord ι) : ℝ :=
  pitch (frameBoxAt b word)

@[simp] theorem frameBoxAt_nil (b : Box ι) : frameBoxAt b [] = b := rfl

@[simp] theorem frameBoxAt_cons (b : Box ι) (j : FrameIndex ι) (word : FrameWord ι) :
    frameBoxAt b (j :: word) = frameBoxAt (subdivide b j.val) word := rfl

theorem frameBoxAt_append_single (b : Box ι) (word : FrameWord ι) (j : FrameIndex ι) :
    frameBoxAt b (word ++ [j]) = subdivide (frameBoxAt b word) j.val := by
  induction word generalizing b with
  | nil => rfl
  | cons k word ih => exact ih (subdivide b k.val)

@[simp] theorem frameCubeAt_cons (b : Box ι) (j : FrameIndex ι) (word : FrameWord ι) :
    frameCubeAt b (j :: word) = frameCubeAt (subdivide b j.val) word := rfl

@[simp] theorem frameCubeSide_cons (b : Box ι) (j : FrameIndex ι) (word : FrameWord ι) :
    frameCubeSide b (j :: word) = frameCubeSide (subdivide b j.val) word := rfl

theorem continuous_frameCubeAt {X : Type*} [TopologicalSpace X] {b : X → Box ι}
    (hb : ContinuousBox b) (word : FrameWord ι) :
    ContinuousBox (fun x => frameCubeAt (b x) word) where
  corner i := (continuous_word (word.map Subtype.val) b hb).corner i
  width _ := continuous_pitch (continuous_word (word.map Subtype.val) b hb)

theorem continuous_frameCubeSide {X : Type*} [TopologicalSpace X] {b : X → Box ι}
    (hb : ContinuousBox b) (word : FrameWord ι) :
    Continuous (fun x => frameCubeSide (b x) word) :=
  continuous_pitch (continuous_word (word.map Subtype.val) b hb)

private theorem pitch_le_width (b : Box ι) (i : ι) : pitch b ≤ b.width i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem le_pitch (b : Box ι) {s : ℝ} (hs : ∀ i, s ≤ b.width i) :
    s ≤ pitch b :=
  Finset.le_inf' _ _ fun i _ => hs i

private theorem subdivide_width_nonneg (b : Box ι) (j : ι → ℕ) (i : ι) :
    0 ≤ (subdivide b j).width i :=
  le_max_left _ _

private theorem subdivide_width_le_pitch {b : Box ι} (hs : 0 ≤ pitch b) (j : ι → ℕ)
    (i : ι) : (subdivide b j).width i ≤ pitch b :=
  max_le hs (min_le_left _ _)

private theorem subdivide_width_le {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (j : ι → ℕ)
    (i : ι) : (subdivide b j).width i ≤ b.width i :=
  (subdivide_width_le_pitch (le_pitch b hb) j i).trans (pitch_le_width b i)

private theorem subdivide_width_le_sub {b : Box ι} (j : ι → ℕ) (i : ι)
    (hpos : 0 < (subdivide b j).width i) :
    (subdivide b j).width i ≤ b.width i - (j i : ℝ) * pitch b := by
  change 0 < max 0 _ at hpos
  have hmin : 0 < min (pitch b) (b.width i - (j i : ℝ) * pitch b) :=
    (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
  change max 0 _ ≤ _
  rw [max_eq_right hmin.le]
  exact min_le_right _ _

private theorem pitch_subdivide_le {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (j : ι → ℕ) :
    pitch (subdivide b j) ≤ pitch b := by
  let i : ι := Classical.choice inferInstance
  exact (pitch_le_width _ i).trans (subdivide_width_le_pitch (le_pitch b hb) j i)

theorem frameCubeSide_le_pitch {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (word : FrameWord ι) :
    frameCubeSide b word ≤ pitch b := by
  induction word generalizing b with
  | nil => exact le_rfl
  | cons j word ih =>
    exact (ih (subdivide_width_nonneg b j.val)).trans (pitch_subdivide_le hb j.val)

theorem frameCubeSide_nonneg {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (word : FrameWord ι) :
    0 ≤ frameCubeSide b word := by
  induction word generalizing b with
  | nil => exact le_pitch b hb
  | cons j word ih => exact ih (subdivide_width_nonneg b j.val)

theorem frameCubeAt_nil_eq_zero_cell {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) :
    frameCubeAt b [] = subdivide b 0 := by
  change Box.mk b.corner (fun _ => pitch b) =
    Box.mk (fun i => b.corner i + ((0 : ι → ℕ) i : ℝ) * pitch b)
      (fun i => clipped (pitch b) (b.width i) ((0 : ι → ℕ) i))
  congr 1
  · funext i
    simp
  · funext i
    simp [clipped, min_eq_left (pitch_le_width b i), max_eq_right (le_pitch b hb)]

/-- An open interior uses strict inequalities also in a dormant coordinate. -/
def frameInterior (b : Box ι) : Set (ι → ℝ) :=
  {x | ∀ i, b.corner i < x i ∧ x i < b.corner i + b.width i}

theorem frameInterior_subdivide_subset {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    (j : ι → ℕ) : frameInterior (subdivide b j) ⊆ frameInterior b := by
  intro x hx i
  have h := hx i
  change b.corner i + (j i : ℝ) * pitch b < x i ∧
    x i < b.corner i + (j i : ℝ) * pitch b + (subdivide b j).width i at h
  have hd : 0 < (subdivide b j).width i := by linarith [h.1, h.2]
  have hw := subdivide_width_le_sub j i hd
  have hj : 0 ≤ (j i : ℝ) * pitch b := mul_nonneg (Nat.cast_nonneg _) (le_pitch b hb)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem frameInterior_cube_subset {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    (word : FrameWord ι) : frameInterior (frameCubeAt b word) ⊆ frameInterior b := by
  induction word generalizing b with
  | nil =>
    rw [frameCubeAt_nil_eq_zero_cell hb]
    exact frameInterior_subdivide_subset hb 0
  | cons j word ih =>
    exact (ih (subdivide_width_nonneg b j.val)).trans (frameInterior_subdivide_subset hb j.val)

/-- Every projected recursive call stays inside the initial box. -/
theorem frameInterior_boxAt_subset {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    (word : FrameWord ι) : frameInterior (frameBoxAt b word) ⊆ frameInterior b := by
  induction word generalizing b with
  | nil => exact subset_rfl
  | cons j word ih =>
    exact (ih (subdivide_width_nonneg b j.val)).trans (frameInterior_subdivide_subset hb j.val)

private theorem frameInterior_subdivide_disjoint {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    {j k : ι → ℕ} (hjk : j ≠ k) :
    Disjoint (frameInterior (subdivide b j)) (frameInterior (subdivide b k)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
    by_contra! h
    exact hjk (funext h)
  have hs := le_pitch b hb
  have hsep (u v : ι → ℕ) (huv : u i < v i) {x : ι → ℝ}
      (hu : x ∈ frameInterior (subdivide b u)) (hv : x ∈ frameInterior (subdivide b v)) :
      False := by
    have hu' := (hu i).2
    have hv' := (hv i).1
    change x i < b.corner i + (u i : ℝ) * pitch b + (subdivide b u).width i at hu'
    change b.corner i + (v i : ℝ) * pitch b < x i at hv'
    have hcast : (u i : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt huv)
    have hmul := mul_le_mul_of_nonneg_right hcast hs
    linarith [subdivide_width_le_pitch hs u i]
  refine Set.disjoint_left.mpr fun x hj hk => ?_
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hsep j k hlt hj hk
  · exact hsep k j hgt hk hj

/-- Distinct recursive labels have disjoint emitted interiors, including when
one label is an ancestor of the other. -/
theorem frameInterior_pairwise {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) :
    Pairwise (fun u v : FrameWord ι =>
      Disjoint (frameInterior (frameCubeAt b u)) (frameInterior (frameCubeAt b v))) := by
  intro u
  induction u generalizing b with
  | nil =>
    rintro (_ | ⟨j, v⟩) huv
    · exact (huv rfl).elim
    rw [frameCubeAt_nil_eq_zero_cell hb, frameCubeAt_cons]
    exact (frameInterior_subdivide_disjoint hb j.property.symm).mono_right
      (frameInterior_cube_subset (subdivide_width_nonneg b j.val) v)
  | cons j u ih =>
    rintro (_ | ⟨k, v⟩) huv
    · rw [frameCubeAt_nil_eq_zero_cell hb, frameCubeAt_cons]
      exact (frameInterior_subdivide_disjoint hb j.property).mono_left
        (frameInterior_cube_subset (subdivide_width_nonneg b j.val) u)
    rw [frameCubeAt_cons, frameCubeAt_cons]
    by_cases hjk : j = k
    · subst k
      exact ih (subdivide_width_nonneg b j.val) (fun huv' => huv (congrArg (List.cons j) huv'))
    · exact (frameInterior_subdivide_disjoint hb (fun h => hjk (Subtype.ext h))).mono
        (frameInterior_cube_subset (subdivide_width_nonneg b j.val) u)
        (frameInterior_cube_subset (subdivide_width_nonneg b k.val) v)

/-- On an already full clipped cube, the current call emits the box itself;
every deeper label has zero emitted side length. -/
theorem full_frameCube_emission {b : Box ι} (hb : ∀ i, b.width i = pitch b)
    (hs : 0 ≤ pitch b) :
    frameCubeAt b [] = b ∧
      ∀ word : FrameWord ι, word ≠ [] → frameCubeSide b word = 0 := by
  constructor
  · cases b with
    | mk corner width =>
      change Box.mk corner (fun _ => pitch ⟨corner, width⟩) = Box.mk corner width
      congr 1
      exact funext fun i => (hb i).symm
  · rintro (_ | ⟨j, word⟩) hword
    · exact (hword rfl).elim
    rw [frameCubeSide_cons]
    have hj : ∃ i, (j.val i) ≠ 0 := by
      by_contra! h
      exact j.property (funext h)
    obtain ⟨i, hi⟩ := hj
    have hj' : (1 : ℝ) ≤ j.val i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    have hm := mul_le_mul_of_nonneg_right hj' hs
    rw [one_mul] at hm
    have hzero : (subdivide b j.val).width i = 0 := by
      change max 0 (min (pitch b) (b.width i - (j.val i : ℝ) * pitch b)) = 0
      rw [hb i, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hm))]
    exact le_antisymm
      ((frameCubeSide_le_pitch (subdivide_width_nonneg b j.val) word).trans
        ((pitch_le_width _ i).trans_eq hzero))
      (frameCubeSide_nonneg (subdivide_width_nonneg b j.val) word)

private theorem subdivide_sumWidth_budget {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    (j : FrameIndex ι) (hpos : 0 < pitch (subdivide b j.val)) :
    (∑ i, (subdivide b j.val).width i) + pitch b ≤ ∑ i, b.width i := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, j.val i ≠ 0 := by
    by_contra! h
    exact j.property (funext h)
  have hj : (1 : ℝ) ≤ j.val i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hmul := mul_le_mul_of_nonneg_right hj (le_pitch b hb)
  rw [one_mul] at hmul
  have hw := subdivide_width_le_sub j.val i (hpos.trans_le (pitch_le_width _ i))
  have hsum : b.width i - (subdivide b j.val).width i ≤
      ∑ k, (b.width k - (subdivide b j.val).width k) :=
    Finset.single_le_sum (fun k _ => sub_nonneg.mpr (subdivide_width_le hb j.val k))
      (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- A positive emitted cube of depth `n` spends at least `n` times its
side length from the initial sum of coordinate widths. -/
theorem frameCubeDepth_budget {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (word : FrameWord ι)
    (hpos : 0 < frameCubeSide b word) :
    (∑ i, (frameBoxAt b word).width i) + word.length * frameCubeSide b word ≤
      ∑ i, b.width i := by
  induction word generalizing b with
  | nil => simp
  | cons j word ih =>
    simp only [frameBoxAt_cons, List.length_cons, frameCubeSide_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, ← add_assoc]
    have hchild := subdivide_width_nonneg b j.val
    have hside := frameCubeSide_le_pitch hchild word
    have hchildPitch := hpos.trans_le hside
    exact (add_le_add (ih hchild hpos) (hside.trans (pitch_subdivide_le hb j.val))).trans
      (subdivide_sumWidth_budget hb j hchildPitch)

private theorem frameCube_index_lt {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    {R ε : ℝ} (hR : ∀ i, b.width i ≤ R) (hε : 0 < ε) (word : FrameWord ι)
    (hside : ε ≤ frameCubeSide b word) :
    ∀ j ∈ word, ∀ i, (j.val i : ℝ) < R / ε := by
  induction word generalizing b with
  | nil => simp
  | cons j word ih =>
    intro k hk i
    rw [List.mem_cons] at hk
    have hchild := subdivide_width_nonneg b j.val
    have hbound := frameCubeSide_le_pitch hchild word
    rcases hk with rfl | hk
    · have hpos := (hε.trans_le (hside.trans hbound)).trans_le (pitch_le_width _ i)
      have hw := subdivide_width_le_sub k.val i hpos
      have hεp := hside.trans (hbound.trans (pitch_subdivide_le hb k.val))
      have hm := mul_le_mul_of_nonneg_left hεp (Nat.cast_nonneg (k.val i))
      exact (lt_div_iff₀ hε).mpr (by linarith [hR i])
    · exact ih hchild (fun i => (subdivide_width_le hb j.val i).trans (hR i)) hside k hk i

/-- Width bounds give a finite set of labels containing every emitted cube
with side at least `ε`, uniformly in the initial box and its position. -/
theorem finite_uniform_frameCube_labels (R ε : ℝ) (hε : 0 < ε) :
    {word : FrameWord ι | ∃ b : Box ι, (∀ i, 0 ≤ b.width i ∧ b.width i ≤ R) ∧
      ε ≤ frameCubeSide b word}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card ι : ℝ) * R / ε)
  obtain ⟨J, hJ⟩ := exists_nat_gt (R / ε)
  let BoundedIndex := {j : ι → Fin J // (fun i => (j i).val) ≠ 0}
  let widen : BoundedIndex → FrameIndex ι := fun j => ⟨fun i => (j.val i).val, j.property⟩
  refine ((List.finite_length_le BoundedIndex N).image (List.map widen)).subset ?_
  rintro word ⟨b, hb, hsize⟩
  have hw : ∀ i, 0 ≤ (frameBoxAt b word).width i := by
    induction word generalizing b with
    | nil => exact fun i => (hb i).1
    | cons j word ih =>
      exact ih _ (fun i => ⟨subdivide_width_nonneg b j.val i,
        (subdivide_width_le (fun k => (hb k).1) j.val i).trans (hb i).2⟩) hsize
  have hlen : word.length ≤ N := by
    have hsum : (∑ i, b.width i) ≤ (Fintype.card ι : ℝ) * R := by
      calc
        _ ≤ ∑ _i : ι, R := Finset.sum_le_sum (fun i _ => (hb i).2)
        _ = _ := by simp [nsmul_eq_mul]
    have hbudget := frameCubeDepth_budget (fun i => (hb i).1) word (hε.trans_le hsize)
    have hmul := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg word.length)
    have hnonneg : 0 ≤ ∑ i, (frameBoxAt b word).width i := Finset.sum_nonneg fun i _ => hw i
    have hlen' : (word.length : ℝ) < N :=
      ((lt_of_le_of_lt ((le_div_iff₀ hε).mpr (by linarith)) hN))
    exact (show word.length < N by exact_mod_cast hlen').le
  have hind (j : FrameIndex ι) (hj : j ∈ word) (i : ι) : j.val i < J := by
    have h := frameCube_index_lt (fun k => (hb k).1) (fun k => (hb k).2) hε word hsize j hj i
    exact_mod_cast h.trans hJ
  let narrow (j : FrameIndex ι) (hj : ∀ i, j.val i < J) : BoundedIndex :=
    ⟨fun i => ⟨j.val i, hj i⟩, j.property⟩
  refine ⟨word.pmap narrow hind, ?_, ?_⟩
  · simpa using hlen
  · have hwiden (j : FrameIndex ι) (hj : ∀ i, j.val i < J) : widen (narrow j hj) = j := by
      exact Subtype.ext rfl
    simp [List.map_pmap, hwiden]

end Tiling

end ABG5
