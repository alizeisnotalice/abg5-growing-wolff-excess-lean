module

public import ABG5.FrameTiling

/-!
# The initial concentric attenuation frame

Fixed ternary masks parametrize the central cube and all initial flat boxes,
including the dormant boxes at the two endpoints of the amplitude interval.
-/

@[expose] public section

namespace ABG5

open Set

noncomputable section

variable {d : ℕ}

/-- A coordinate label is left (0), central (1), or right (2). -/
abbrev InitialFrameMask (d : ℕ) := Fin d → Fin 3

def initialCenterMask : InitialFrameMask d := fun _ => 1

/-- The flat frame uses every mask except the central one. -/
abbrev InitialFrameLabel (d : ℕ) := {m : InitialFrameMask d // m ≠ initialCenterMask}

def initialFrameOffset (x : ℝ) : ℝ := (1 - x) / 2

private def initialFrameLower (x : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then 0 else if k = 1 then initialFrameOffset x else 1 - initialFrameOffset x

private def initialFrameWidth (x : ℝ) (k : Fin 3) : ℝ :=
  if k = 1 then x else initialFrameOffset x

private def initialFrameUpper (x : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then initialFrameOffset x else if k = 1 then 1 - initialFrameOffset x else 1

private theorem initialFrameLower_add_width (x : ℝ) (k : Fin 3) :
    initialFrameLower x k + initialFrameWidth x k = initialFrameUpper x k := by
  fin_cases k <;>
    norm_num [initialFrameLower, initialFrameWidth, initialFrameUpper, initialFrameOffset]
  ring

/-- Literal corners and widths vary on the same masks for every real amplitude. -/
def initialFrameBox (x : ℝ) (m : InitialFrameMask d) : Box (Fin d) where
  corner i := if m i = 0 then 0 else if m i = 1 then initialFrameOffset x else 1 - initialFrameOffset x
  width i := if m i = 1 then x else initialFrameOffset x

theorem continuous_initialFrameBox (m : InitialFrameMask d) :
    ContinuousBox (fun x : ℝ => initialFrameBox x m) := by
  have h : Continuous initialFrameOffset :=
    (continuous_const.sub continuous_id).div_const _
  constructor <;> intro i
  · change Continuous (fun x => initialFrameLower x (m i))
    simp only [initialFrameLower]
    split_ifs
    · exact continuous_const
    · exact h
    · exact continuous_const.sub h
  · change Continuous (fun x => initialFrameWidth x (m i))
    simp only [initialFrameWidth]
    split_ifs
    · exact continuous_id
    · exact h

theorem initialFrameBox_width (x : ℝ) (m : InitialFrameMask d) (i : Fin d) :
    (initialFrameBox x m).width i = if m i = 1 then x else initialFrameOffset x := rfl

theorem initialFrameBox_width_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (m : InitialFrameMask d) (i : Fin d) : 0 ≤ (initialFrameBox x m).width i := by
  rw [initialFrameBox_width]
  split_ifs
  · exact hx.1
  · exact div_nonneg (sub_nonneg.mpr hx.2) (by norm_num)

def initialRootBox (d : ℕ) : Box (Fin d) := ⟨fun _ => 0, fun _ => 1⟩

/-- The central box, written as the unit box dilated by x about its center. -/
def initialCenterBox (x : ℝ) (d : ℕ) : Box (Fin d) := ⟨fun _ => initialFrameOffset x, fun _ => x⟩

theorem initialFrameBox_center (x : ℝ) :
    initialFrameBox x (initialCenterMask : InitialFrameMask d) = initialCenterBox x d := by
  change Box.mk _ _ = Box.mk _ _
  congr 1

/-- The two moving cuts in each coordinate, with coincident cuts allowed. -/
def initialFrameSeams (x : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  {z | ∃ i, z i = initialFrameOffset x ∨ z i = 1 - initialFrameOffset x}

private theorem mem_initialFrameBox_iff {x : ℝ} {m : InitialFrameMask d} {z : Fin d → ℝ} :
    z ∈ frameInterior (initialFrameBox x m) ↔
      ∀ i, initialFrameLower x (m i) < z i ∧ z i < initialFrameUpper x (m i) := by
  change (∀ i, initialFrameLower x (m i) < z i ∧
    z i < initialFrameLower x (m i) + initialFrameWidth x (m i)) ↔ _
  simp only [initialFrameLower_add_width]

private theorem initialFrameCoordinate_disjoint {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) {j k : Fin 3} (hjk : j ≠ k)
    (hj : initialFrameLower x j < y ∧ y < initialFrameUpper x j)
    (hk : initialFrameLower x k < y ∧ y < initialFrameUpper x k) : False := by
  have hx₀ := hx.1
  fin_cases j <;> fin_cases k <;>
    norm_num [initialFrameLower, initialFrameUpper, initialFrameOffset] at * <;>
    linarith [hj.1, hj.2, hk.1, hk.2]

theorem initialFrameBox_pairwise_disjoint {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Pairwise (fun m n : InitialFrameMask d =>
      Disjoint (frameInterior (initialFrameBox x m)) (frameInterior (initialFrameBox x n))) := by
  intro m n hmn
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
    by_contra! h
    exact hmn (funext h)
  exact Set.disjoint_left.mpr fun z hz hw =>
    initialFrameCoordinate_disjoint hx hi
      (mem_initialFrameBox_iff.mp hz i) (mem_initialFrameBox_iff.mp hw i)

private theorem initialFrameCoordinate_mem {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {k : Fin 3} (h : initialFrameLower x k < y ∧ y < initialFrameUpper x k) :
    (0 < y ∧ y < 1) ∧ y ≠ initialFrameOffset x ∧ y ≠ 1 - initialFrameOffset x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  fin_cases k <;>
    norm_num [initialFrameLower, initialFrameUpper, initialFrameOffset] at h ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals
    linarith [h.1, h.2]

private theorem initialFrameCoordinate_exists {x y : ℝ}
    (hy : 0 < y ∧ y < 1) (hl : y ≠ initialFrameOffset x)
    (hu : y ≠ 1 - initialFrameOffset x) :
    ∃ k : Fin 3, initialFrameLower x k < y ∧ y < initialFrameUpper x k := by
  rcases lt_or_gt_of_ne hl with h | h
  · exact ⟨0, by norm_num [initialFrameLower, initialFrameUpper, hy.1, h]⟩
  · rcases lt_or_gt_of_ne hu with h' | h'
    · exact ⟨1, by norm_num [initialFrameLower, initialFrameUpper, h, h']⟩
    · exact ⟨2, by norm_num [initialFrameLower, initialFrameUpper, h', hy.2]⟩

/-- Every nonseam point in the open root belongs to one of the ternary boxes.
The exact set equality includes degenerate labels at both endpoints. -/
theorem initialFrameBox_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (⋃ m : InitialFrameMask d, frameInterior (initialFrameBox x m)) =
      frameInterior (initialRootBox d) \ initialFrameSeams x d := by
  ext z
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    have h i := initialFrameCoordinate_mem hx (mem_initialFrameBox_iff.mp hm i)
    refine ⟨fun i => ?_, ?_⟩
    · simpa [initialRootBox] using (h i).1
    · rintro ⟨i, hi | hi⟩
      · exact (h i).2.1 hi
      · exact (h i).2.2 hi
  · intro hz
    have h (i : Fin d) : ∃ k : Fin 3,
        initialFrameLower x k < z i ∧ z i < initialFrameUpper x k :=
      initialFrameCoordinate_exists (by simpa [initialRootBox] using hz.1 i)
        (fun hi => hz.2 ⟨i, Or.inl hi⟩) (fun hi => hz.2 ⟨i, Or.inr hi⟩)
    choose m hm using h
    exact mem_iUnion.mpr ⟨m, mem_initialFrameBox_iff.mpr hm⟩

/-- The flat boxes cover precisely the nonseam points outside the open core. -/
theorem initialFrameBox_flat_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (⋃ m : InitialFrameLabel d, frameInterior (initialFrameBox x m.val)) =
      (frameInterior (initialRootBox d) \ initialFrameSeams x d) \
        frameInterior (initialCenterBox x d) := by
  classical
  rw [← initialFrameBox_cover hx, ← initialFrameBox_center]
  ext z
  simp only [mem_iUnion, mem_sdiff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨⟨m.val, hm⟩, fun h =>
      Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint hx m.property) hm h⟩
  · rintro ⟨⟨m, hm⟩, hc⟩
    exact ⟨⟨m, fun he => hc (he ▸ hm)⟩, hm⟩

/-- In a nonempty dimension the pitch equals a literal coordinate width. -/
private theorem initialFrameBox_pitch_attained [Nonempty (Fin d)]
    (x : ℝ) (m : InitialFrameMask d) :
    ∃ i : Fin d, pitch (initialFrameBox x m) = (initialFrameBox x m).width i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (initialFrameBox x m).width
  exact ⟨i, hi⟩

/-- The two-width hypothesis consumed by the recursive clipped frame. -/
theorem initialFrameBox_two_widths [Nonempty (Fin d)] (x : ℝ) (m : InitialFrameMask d) :
    ∃ a : ℝ, ∀ i, (initialFrameBox x m).width i = pitch (initialFrameBox x m) ∨
      (initialFrameBox x m).width i = a := by
  have h (i : Fin d) : (initialFrameBox x m).width i = x ∨
      (initialFrameBox x m).width i = initialFrameOffset x := by
    rw [initialFrameBox_width]
    split_ifs <;> simp
  obtain ⟨i, hi⟩ := initialFrameBox_pitch_attained x m
  rcases h i with hx | hx
  · exact ⟨initialFrameOffset x, fun j => by simpa only [hi.trans hx] using h j⟩
  · exact ⟨x, fun j => by simpa only [hi.trans hx, or_comm] using h j⟩

theorem initialFrameBox_positive_iff [Nonempty (Fin d)] {x : ℝ} {m : InitialFrameMask d} :
    0 < pitch (initialFrameBox x m) ↔
      ∀ i, 0 < if m i = 1 then x else initialFrameOffset x := by
  change 0 < Finset.univ.inf' Finset.univ_nonempty (initialFrameBox x m).width ↔ _
  simp [Finset.lt_inf'_iff, initialFrameBox_width]

theorem initialFrameBox_positive_of_interior [Nonempty (Fin d)] {x : ℝ} {m : InitialFrameMask d}
    {z : Fin d → ℝ} (hz : z ∈ frameInterior (initialFrameBox x m)) :
    0 < pitch (initialFrameBox x m) := by
  apply initialFrameBox_positive_iff.mpr
  intro i
  rw [← initialFrameBox_width]
  linarith [(hz i).1, (hz i).2]

theorem initialFrameBox_zero_positive_iff [Nonempty (Fin d)] (m : InitialFrameMask d) :
    0 < pitch (initialFrameBox 0 m) ↔ ∀ i, m i ≠ 1 := by
  rw [initialFrameBox_positive_iff]
  apply forall_congr'
  intro i
  by_cases h : m i = 1 <;> simp [h, initialFrameOffset]

theorem initialCenterBox_zero [Nonempty (Fin d)] :
    frameInterior (initialCenterBox 0 d) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let ⟨i⟩ := ‹Nonempty (Fin d)›
  have hi := hz i
  change initialFrameOffset 0 < z i ∧ z i < initialFrameOffset 0 + 0 at hi
  linarith [hi.1, hi.2]

theorem initialFrameBox_flat_zero_cover [Nonempty (Fin d)] :
    (⋃ m : InitialFrameLabel d, frameInterior (initialFrameBox 0 m.val)) =
      frameInterior (initialRootBox d) \ {z | ∃ i, z i = (1 : ℝ) / 2} := by
  rw [initialFrameBox_flat_cover (by exact ⟨le_rfl, zero_le_one⟩),
    initialCenterBox_zero, sdiff_empty]
  norm_num [initialFrameSeams, initialFrameOffset]

theorem initialCenterBox_one : initialCenterBox 1 d = initialRootBox d := by
  simp [initialCenterBox, initialRootBox, initialFrameOffset]

theorem initialFrameBox_flat_one (m : InitialFrameLabel d) :
    frameInterior (initialFrameBox 1 m.val) = ∅ := by
  obtain ⟨i, hi⟩ : ∃ i, m.val i ≠ 1 := by
    by_contra! h
    exact m.property (funext h)
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hw : (initialFrameBox 1 m.val).width i = 0 := by
    simp [initialFrameBox_width, hi, initialFrameOffset]
  have h := hz i
  rw [hw, add_zero] at h
  exact (lt_asymm h.1) h.2

/-- An initial box lies in a slab of thickness its pitch about one coordinate
plane, chosen from the lower faces of the box. The plane is fixed across the box. -/
theorem initialFrameBox_subset_pitch_strip [Nonempty (Fin d)]
    (x : ℝ) (m : InitialFrameMask d) :
    ∃ i : Fin d, ∃ c : ℝ, frameInterior (initialFrameBox x m) ⊆
      {z | |z i - c| < pitch (initialFrameBox x m)} := by
  obtain ⟨i, hi⟩ := initialFrameBox_pitch_attained x m
  refine ⟨i, (initialFrameBox x m).corner i, fun z hz => ?_⟩
  change |z i - (initialFrameBox x m).corner i| < pitch (initialFrameBox x m)
  rw [abs_of_pos (sub_pos.mpr (hz i).1), hi]
  linarith [(hz i).2]

end

end ABG5
