module

public import ABG5.AttenuationDomains
public import ABG5.ResetHoles

/-!
# Truncation of repeated reset geometry

The truncation uses the physical side of the reset support, before
attenuating the cap inside that support. The first omitted prefix controls
all of its descendants by the geometric sum of its relative placements.
At zero amplitude the normal foot displacement gives the vanishing bound.
-/

open MeasureTheory Metric Set Filter Harmonic
open scoped Topology

@[expose] public section

namespace ABG5

noncomputable section

/-- The coordinates of one outward reset rule in its reference chart.
The chart orientation at a fixed label is constant through attenuation. -/
structure ResetMotion (n : ℕ) (X ι : Type*) [TopologicalSpace X] where
  base : Set (Ambient n)
  open_base : IsOpen base
  base_nonempty : base.Nonempty
  prototype : Set (Ambient n)
  open_prototype : IsOpen prototype
  amplitude : X → ℝ
  continuous_amplitude : Continuous amplitude
  amplitude_bounds : ∀ t, amplitude t ∈ Icc 0 1
  offset : X → ι → Ambient n
  continuous_offset : ∀ i, Continuous fun t ↦ offset t i
  turn : ι → Ambient n ≃ₗᵢ[ℝ] Ambient n
  ratio : X → ι → ℝ
  continuous_ratio : ∀ i, Continuous fun t ↦ ratio t i
  contraction : ℝ
  contraction_nonneg : 0 ≤ contraction
  contraction_lt_one : contraction < 1
  ratio_bounds : ∀ t i, ratio t i ∈ Icc 0 contraction
  finite_large_labels : ∀ u > 0, {i | ∃ t, u ≤ ratio t i}.Finite
  offsetBound : ℝ
  offsetBound_nonneg : 0 ≤ offsetBound
  offset_bound : ∀ t i, ‖offset t i‖ ≤ offsetBound
  prototypeRadius : ℝ
  prototypeRadius_nonneg : 0 ≤ prototypeRadius
  prototype_bound : ∀ z ∈ prototype, ‖z‖ ≤ prototypeRadius
  foot : Ambient n → Ambient n
  heightBound : ℝ
  heightBound_nonneg : 0 ≤ heightBound
  foot_bound : ∀ z ∈ prototype, dist z (foot z) ≤ heightBound

namespace ResetMotion

variable {n : ℕ} {X ι : Type*} [TopologicalSpace X] (G : ResetMotion n X ι)

/-- The exact physical site width of a reset word. -/
def siteWidth (t : X) (w : List ι) : ℝ :=
  resetSide 1 (w.map (G.ratio t))

@[simp] theorem siteWidth_nil (t : X) : G.siteWidth t [] = 1 := rfl

@[simp] theorem siteWidth_cons (t : X) (i : ι) (w : List ι) :
    G.siteWidth t (i :: w) = G.ratio t i * G.siteWidth t w := by
  simp [siteWidth, resetSide_eq]

theorem siteWidth_append (t : X) (w v : List ι) :
    G.siteWidth t (w ++ v) = G.siteWidth t w * G.siteWidth t v := by
  simp [siteWidth, resetSide_eq, List.prod_append]

theorem siteWidth_bounds (t : X) (w : List ι) :
    0 ≤ G.siteWidth t w ∧ G.siteWidth t w ≤ G.contraction ^ w.length := by
  have hr (r : ℝ) (hr : r ∈ w.map (G.ratio t)) : r ∈ Icc 0 G.contraction := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact G.ratio_bounds t i
  simpa only [siteWidth, List.length_map, one_mul] using
    (reset_decay (w.map (G.ratio t)) (s := 1) zero_le_one G.contraction_nonneg hr)

theorem siteWidth_le_one (t : X) (w : List ι) : G.siteWidth t w ≤ 1 :=
  (G.siteWidth_bounds t w).2.trans (pow_le_one₀ G.contraction_nonneg G.contraction_lt_one.le)

theorem continuous_siteWidth (w : List ι) : Continuous (fun t ↦ G.siteWidth t w) := by
  induction w with
  | nil => simpa using (continuous_const : Continuous (fun _ : X ↦ (1 : ℝ)))
  | cons i w ih =>
    simpa only [siteWidth_cons, Pi.mul_def] using (G.continuous_ratio i).mul ih

/-- The recursively placed oriented similarity at a finite reset word. -/
def wordMap (t : X) : List ι → Ambient n → Ambient n
  | [], z => z
  | i :: w, z => G.offset t i + G.ratio t i • G.turn i (wordMap t w z)

/-- The cumulative orientation of a word is independent of the amplitude. -/
def wordTurn : List ι → Ambient n ≃ₗᵢ[ℝ] Ambient n
  | [] => LinearIsometryEquiv.refl ℝ (Ambient n)
  | i :: w => (wordTurn w).trans (G.turn i)

theorem wordMap_append (t : X) (w v : List ι) (z : Ambient n) :
    G.wordMap t (w ++ v) z = G.wordMap t w (G.wordMap t v z) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, wordMap, ih]

theorem wordMap_eq (t : X) (w : List ι) (z : Ambient n) :
    G.wordMap t w z = G.wordMap t w 0 + G.siteWidth t w • G.wordTurn w z := by
  induction w with
  | nil => simp [wordMap, wordTurn]
  | cons i w ih =>
    simp only [wordMap, wordTurn, siteWidth_cons, LinearIsometryEquiv.trans_apply]
    rw [ih, map_add, map_smul, smul_add, smul_smul, add_assoc]

theorem continuous_wordMap (w : List ι) (z : Ambient n) :
    Continuous (fun t ↦ G.wordMap t w z) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact (G.continuous_offset i).add
      ((G.continuous_ratio i).smul ((G.turn i).continuous.comp ih))

theorem wordMap_dist (t : X) (w : List ι) (z y : Ambient n) :
    dist (G.wordMap t w z) (G.wordMap t w y) = G.siteWidth t w * dist z y := by
  rw [G.wordMap_eq t w z, G.wordMap_eq t w y, dist_add_left,
    dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (G.siteWidth_bounds t w).1, (G.wordTurn w).dist_map]

/-- The cap scale is the site width multiplied by its attenuation. -/
def physicalWidth (t : X) (w : List ι) : ℝ :=
  G.siteWidth t w * G.amplitude t

theorem continuous_physicalWidth (w : List ι) : Continuous (fun t ↦ G.physicalWidth t w) :=
  (G.continuous_siteWidth w).mul G.continuous_amplitude

theorem physicalWidth_append (t : X) (w v : List ι) :
    G.physicalWidth t (w ++ v) = G.physicalWidth t w * G.siteWidth t v := by
  rw [physicalWidth, G.siteWidth_append, physicalWidth]
  ring

/-- The added cap in a word's physical chart. -/
def piece (t : X) (w : List ι) : Set (Ambient n) :=
  motionPiece (G.wordTurn w '' G.prototype) (G.wordMap t w 0) (G.physicalWidth t w)

theorem mem_piece_iff (t : X) (w : List ι) (y : Ambient n) :
    y ∈ G.piece t w ↔ 0 < G.physicalWidth t w ∧
      ∃ z ∈ G.prototype, G.wordMap t w (G.amplitude t • z) = y := by
  by_cases hp : 0 < G.physicalWidth t w
  · simp only [piece, motionPiece, hp, true_and]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, hz, ?_⟩
      rw [G.wordMap_eq, map_smul, smul_smul]
      exact hy
    · rintro ⟨z, hz, hy⟩
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [G.wordMap_eq, map_smul, smul_smul] at hy
      exact hy
  · simp [piece, motionPiece, hp]

theorem open_piece (t : X) (w : List ι) : IsOpen (G.piece t w) :=
  isOpen_motionPiece ((G.wordTurn w).toHomeomorph.isOpenMap _ G.open_prototype) _ _

/-- A strict ancestor is a prefix having a nonempty remaining suffix. -/
def StrictResetPrefix (v w : List ι) : Prop :=
  ∃ suffix : List ι, suffix ≠ [] ∧ v ++ suffix = w

private theorem StrictResetPrefix.length_lt {v w : List ι} (h : StrictResetPrefix v w) :
    v.length < w.length := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [List.length_append]
  exact Nat.lt_add_right_iff_pos.mpr (List.length_pos_iff.mpr hs)

def ancestorFluid (t : X) (w : List ι) : Set (Ambient n) :=
  G.base ∪ ⋃ v ∈ {v | StrictResetPrefix v w}, G.piece t v

/-- The local mounting condition. A projected generator foot is in the
closed fluid already present in the same ancestry, including the base.
It is a condition on one insertion, with no approximation radius. -/
def Mounted : Prop :=
  ∀ t w z, z ∈ G.prototype → 0 < G.physicalWidth t w →
    G.wordMap t w (G.amplitude t • G.foot z) ∈ closure (G.ancestorFluid t w)

def generationPiece (t : X) (j : ℕ) (w : List ι) : Set (Ambient n) :=
  if w.length = j then G.piece t w else ∅

/-- The actual open fluid formed by all activated finite reset words. -/
def fluid (t : X) : Set (Ambient n) :=
  repeatedResetFluid G.base (G.generationPiece t)

theorem fluid_eq_motionDomain (t : X) :
    G.fluid t = motionDomain G.base (fun w ↦ G.wordTurn w '' G.prototype)
      (fun w ↦ G.wordMap t w 0) (G.physicalWidth t) := by
  ext y
  rw [fluid, mem_repeatedResetFluid_iff]
  change y ∈ G.base ∨ (∃ j w, y ∈ G.generationPiece t j w) ↔
    y ∈ G.base ∪ ⋃ w, G.piece t w
  rw [mem_union]
  apply or_congr_right
  constructor
  · rintro ⟨j, w, hy⟩
    refine mem_iUnion.mpr ⟨w, ?_⟩
    by_cases h : w.length = j
    · simpa [generationPiece, h] using hy
    · simp [generationPiece, h] at hy
  · intro hy
    obtain ⟨w, hw⟩ := mem_iUnion.mp hy
    exact ⟨w.length, w, by simpa [generationPiece] using hw⟩

theorem open_fluid (t : X) : IsOpen (G.fluid t) := by
  rw [fluid_eq_motionDomain]
  exact isOpen_motionDomain G.open_base (fun w ↦
    (G.wordTurn w).toHomeomorph.isOpenMap _ G.open_prototype) _ _

private theorem base_subset_stage (t : X) (j : ℕ) :
    G.base ⊆ resetStage G.base (G.generationPiece t) j := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact ih.trans subset_union_left

private theorem piece_subset_stage (t : X) (w : List ι) {j : ℕ} (hj : w.length < j) :
    G.piece t w ⊆ resetStage G.base (G.generationPiece t) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : w.length = j
    · exact fun _ hz ↦ Or.inr (mem_iUnion.mpr ⟨w, by simpa [generationPiece, h] using hz⟩)
    · exact (ih (by omega)).trans subset_union_left

private theorem ancestorFluid_subset_stage (t : X) (w : List ι) :
    G.ancestorFluid t w ⊆ resetStage G.base (G.generationPiece t) w.length := by
  intro z hz
  rcases hz with hBase | hAnc
  · exact G.base_subset_stage t _ hBase
  · obtain ⟨v, hv⟩ := mem_iUnion.mp hAnc
    obtain ⟨hp, hz⟩ := mem_iUnion.mp hv
    exact G.piece_subset_stage t v (StrictResetPrefix.length_lt hp) hz

private theorem first_bad_prefix (w : List ι) (P : List ι → Prop) (hw : ¬ P w) :
    ∃ p s : List ι, w = p ++ s ∧ ¬ P p ∧ ∀ v, StrictResetPrefix v p → P v := by
  classical
  have hex : ∃ j : ℕ, ¬ P (w.take j) := ⟨w.length, by simpa using hw⟩
  let j := Nat.find hex
  refine ⟨w.take j, w.drop j, (List.take_append_drop j w).symm, Nat.find_spec hex, ?_⟩
  intro v hv
  obtain ⟨r, hr, hvr⟩ := hv
  have hrl : 0 < r.length := List.length_pos_iff.mpr hr
  have hLen : v.length + r.length = (w.take j).length := by
    simpa using congrArg List.length hvr
  have hlt : v.length < j := by
    have hle : (w.take j).length ≤ j := List.length_take_le _ _
    omega
  have hTake : w.take v.length = v := by
    rw [← Nat.min_eq_left hlt.le, ← List.take_take, ← hvr, List.take_append_length]
  by_contra h
  exact (Nat.find_min hex hlt) (by simpa [hTake] using h)

/-- Keep precisely the physical sites above the width floor and up to the
chosen depth, including the fixed closed fluid. -/
def truncatedFluid (t : X) (k : ℕ) (u : ℝ) : Set (Ambient n) :=
  closure G.base ∪ ⋃ w ∈ {w | w.length ≤ k ∧ u ≤ G.siteWidth t w}, closure (G.piece t w)

private theorem scaled_norm_le (t : X) {z : Ambient n} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hR : 0 ≤ R) : ‖G.amplitude t • z‖ ≤ R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (G.amplitude_bounds t).1]
  exact (mul_le_mul_of_nonneg_left hz (G.amplitude_bounds t).1).trans
    (mul_le_of_le_one_left hR (G.amplitude_bounds t).2)

private theorem norm_foot_le {z : Ambient n} (hz : z ∈ G.prototype) :
    ‖G.foot z‖ ≤ G.prototypeRadius + G.heightBound := by
  have hDist : ‖G.foot z - z‖ ≤ G.heightBound := by
    rw [← dist_eq_norm, dist_comm]
    exact G.foot_bound z hz
  simpa only [sub_add_cancel, add_comm G.heightBound] using
    (norm_add_le (G.foot z - z) z).trans (add_le_add hDist (G.prototype_bound z hz))

private theorem norm_wordMap_le (t : X) (w : List ι) {z : Ambient n} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hR : 0 ≤ R) :
    ‖G.wordMap t w z‖ ≤ G.offsetBound / (1 - G.contraction) + R := by
  let K := G.offsetBound / (1 - G.contraction)
  have hPos : 0 < 1 - G.contraction := sub_pos.mpr G.contraction_lt_one
  have hK : 0 ≤ K := div_nonneg G.offsetBound_nonneg hPos.le
  have heq : K * (1 - G.contraction) = G.offsetBound :=
    div_mul_cancel₀ _ hPos.ne'
  induction w with
  | nil =>
      change ‖z‖ ≤ K + R
      exact hz.trans (le_add_of_nonneg_left hK)
  | cons i w ih =>
      change ‖G.offset t i + G.ratio t i • G.turn i (G.wordMap t w z)‖ ≤ K + R
      calc
        _ ≤ ‖G.offset t i‖ + ‖G.ratio t i • G.turn i (G.wordMap t w z)‖ := norm_add_le _ _
        _ = ‖G.offset t i‖ + G.ratio t i * ‖G.wordMap t w z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (G.ratio_bounds t i).1,
            (G.turn i).norm_map]
        _ ≤ G.offsetBound + G.contraction * (K + R) := by
          exact add_le_add (G.offset_bound t i)
            ((mul_le_mul_of_nonneg_left ih (G.ratio_bounds t i).1).trans
              (mul_le_mul_of_nonneg_right (G.ratio_bounds t i).2 (add_nonneg hK hR)))
        _ ≤ K + R := by nlinarith [mul_nonneg (sub_nonneg.mpr G.contraction_lt_one.le) hR]

/-- A uniform bound for the distance from an insertion in a descendant
chart to a foot in its ancestor chart, in the ancestor's coordinates. -/
def truncationConstant : ℝ :=
  G.offsetBound / (1 - G.contraction) + 2 * G.prototypeRadius + G.heightBound + 1

theorem truncationConstant_pos : 0 < G.truncationConstant := by
  have h₁ : 0 ≤ G.offsetBound / (1 - G.contraction) :=
    div_nonneg G.offsetBound_nonneg (sub_nonneg.mpr G.contraction_lt_one.le)
  unfold truncationConstant
  linarith [G.prototypeRadius_nonneg, G.heightBound_nonneg]

private theorem dist_suffix_to_foot_le (t : X) (suffix : List ι) {z : Ambient n}
    (hz : z ∈ G.prototype) :
    dist (G.wordMap t suffix (G.amplitude t • z)) (G.amplitude t • G.foot z) ≤ G.truncationConstant := by
  have hFootR := add_nonneg G.prototypeRadius_nonneg G.heightBound_nonneg
  have hImage := G.norm_wordMap_le t suffix
    (G.scaled_norm_le t (G.prototype_bound z hz) G.prototypeRadius_nonneg)
    G.prototypeRadius_nonneg
  have hFoot := G.scaled_norm_le t (G.norm_foot_le hz) hFootR
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by
    unfold truncationConstant
    linarith)

private theorem width_first_omitted_le (t : X) (w : List ι) (k : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hOmitted : ¬ (w.length ≤ k ∧ u ≤ G.siteWidth t w)) :
    G.siteWidth t w ≤ G.contraction ^ k + u := by
  by_cases hDepth : w.length ≤ k
  · exact (lt_of_not_ge (fun hw ↦ hOmitted ⟨hDepth, hw⟩)).le.trans
      (le_add_of_nonneg_left (pow_nonneg G.contraction_nonneg _))
  · refine (G.siteWidth_bounds t w).2.trans ?_
    exact (pow_le_pow_of_le_one G.contraction_nonneg G.contraction_lt_one.le
      (le_of_lt (lt_of_not_ge hDepth))).trans (le_add_of_nonneg_right hu)

/-- Depth-width error for the actual closed repeated phase. A point on an
omitted word is compared to the mounted foot of its first omitted prefix,
and the size of that prefix controls the entire suffix. -/
theorem closure_fluid_subset_truncation (hMount : G.Mounted) (t : X) (k : ℕ) (u : ℝ)
    (hu : 0 ≤ u) :
    closure (G.fluid t) ⊆
      cthickening (G.truncationConstant * (G.contraction ^ k + u)) (G.truncatedFluid t k u) := by
  apply closure_minimal _ isClosed_cthickening
  intro y hy
  rw [G.fluid_eq_motionDomain] at hy
  rcases hy with hyBase | hyPieces
  · exact self_subset_cthickening _ (Or.inl (subset_closure hyBase))
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hyPieces
    change y ∈ G.piece t w at hw
    by_cases hwKeep : w.length ≤ k ∧ u ≤ G.siteWidth t w
    · exact self_subset_cthickening _
        (Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hwKeep, subset_closure hw⟩⟩))
    · obtain ⟨p, suffix, hpw, hpBad, hpAll⟩ :=
        first_bad_prefix w (fun v ↦ v.length ≤ k ∧ u ≤ G.siteWidth t v) hwKeep
      obtain ⟨hPos, z, hz, rfl⟩ := (G.mem_piece_iff t w y).mp hw
      rw [hpw, G.physicalWidth_append] at hPos
      have hpPos : 0 < G.physicalWidth t p :=
        pos_of_mul_pos_left hPos (G.siteWidth_bounds t suffix).1
      let f := G.wordMap t p (G.amplitude t • G.foot z)
      have hf : f ∈ closure (G.ancestorFluid t p) := hMount t p z hz hpPos
      have hAnc : G.ancestorFluid t p ⊆ G.truncatedFluid t k u := by
        intro v hv
        rcases hv with hv | hv
        · exact Or.inl (subset_closure hv)
        · obtain ⟨a, ha⟩ := mem_iUnion.mp hv
          obtain ⟨haP, hva⟩ := mem_iUnion.mp ha
          exact Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hpAll a haP, subset_closure hva⟩⟩)
      have hDist : dist (G.wordMap t w (G.amplitude t • z)) f ≤
          G.truncationConstant * (G.contraction ^ k + u) := by
        rw [hpw, G.wordMap_append, G.wordMap_dist]
        calc
          _ ≤ G.siteWidth t p * G.truncationConstant :=
            mul_le_mul_of_nonneg_left (G.dist_suffix_to_foot_le t suffix hz) (G.siteWidth_bounds t p).1
          _ ≤ _ := by
            rw [mul_comm (G.siteWidth t p)]
            exact mul_le_mul_of_nonneg_left (G.width_first_omitted_le t p k u hu hpBad)
              G.truncationConstant_pos.le
      have hf' := closure_mono hAnc hf
      have hNear := mem_cthickening_of_dist_le _ _ _ _ hf' hDist
      rwa [cthickening_closure] at hNear

/-- Retaining any collection of sites gives a subset of the full closed
fluid; hence the truncation estimate is two-sided in Hausdorff distance. -/
theorem truncatedFluid_subset_closure_fluid (t : X) (k : ℕ) (u : ℝ) :
    G.truncatedFluid t k u ⊆ closure (G.fluid t) := by
  intro y hy
  rcases hy with hyBase | hyPiece
  · exact closure_mono (fun z hz ↦ (mem_repeatedResetFluid_iff _ _ z).mpr (Or.inl hz)) hyBase
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hyPiece
    obtain ⟨_, hwMem⟩ := mem_iUnion.mp hw
    exact closure_mono (fun z hz ↦ (mem_repeatedResetFluid_iff _ _ z).mpr (Or.inr
      ⟨w.length, w, by simpa [generationPiece] using hz⟩)) hwMem

/-- The closed fluid and its truncation have the stated Hausdorff bound,
including points of the closure that do not have a finite address. -/
theorem hausdorffDist_fluid_truncation (hMount : G.Mounted) (t : X) (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    hausdorffDist (closure (G.fluid t)) (G.truncatedFluid t k u) ≤
      G.truncationConstant * (G.contraction ^ k + u) := by
  let B := G.truncationConstant * (G.contraction ^ k + u)
  have hB : 0 ≤ B := mul_nonneg G.truncationConstant_pos.le
    (add_nonneg (pow_nonneg G.contraction_nonneg k) hu)
  have hEDist : hausdorffEDist (closure (G.fluid t)) (G.truncatedFluid t k u) ≤ ENNReal.ofReal B :=
    hausdorffEDist_le_of_infEDist
      (fun _ hy ↦ mem_cthickening_iff.mp (G.closure_fluid_subset_truncation hMount t k u hu hy))
      (fun _ hy ↦ (infEDist_zero_of_mem (G.truncatedFluid_subset_closure_fluid t k u hy)).trans_le bot_le)
  simpa only [hausdorffDist, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hEDist

/-- The local mount gives the actual one-generation normal displacement;
it has the extra amplitude factor that is needed at the flat endpoint. -/
theorem stage_step (hMount : G.Mounted) (t : X) (j : ℕ) {y : Ambient n}
    (hy : y ∈ resetStage G.base (G.generationPiece t) (j + 1)) :
    ∃ f ∈ closure (resetStage G.base (G.generationPiece t) j),
      dist y f ≤ (G.amplitude t * G.heightBound) * G.contraction ^ j := by
  rcases hy with hold | hnew
  · exact ⟨y, subset_closure hold, by
      rw [dist_self]
      exact mul_nonneg (mul_nonneg (G.amplitude_bounds t).1 G.heightBound_nonneg)
        (pow_nonneg G.contraction_nonneg _)⟩
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hnew
    by_cases hDepth : w.length = j
    · have hw' : y ∈ G.piece t w := by simpa [generationPiece, hDepth] using hw
      obtain ⟨hPos, z, hz, rfl⟩ := (G.mem_piece_iff t w y).mp hw'
      have hf := closure_mono (G.ancestorFluid_subset_stage t w) (hMount t w z hz hPos)
      rw [hDepth] at hf
      refine ⟨G.wordMap t w (G.amplitude t • G.foot z), hf, ?_⟩
      rw [G.wordMap_dist, dist_smul₀, Real.norm_eq_abs,
        abs_of_nonneg (G.amplitude_bounds t).1]
      calc
        _ ≤ G.contraction ^ j * (G.amplitude t * G.heightBound) := by
          refine mul_le_mul ?_ ?_ (mul_nonneg (G.amplitude_bounds t).1 dist_nonneg)
            (pow_nonneg G.contraction_nonneg _)
          · simpa only [hDepth] using (G.siteWidth_bounds t w).2
          · exact mul_le_mul_of_nonneg_left (G.foot_bound z hz) (G.amplitude_bounds t).1
        _ = _ := mul_comm _ _
    · simp [generationPiece, hDepth] at hw

/-- The full repeated closure lies within the amplitude times a geometric
normal displacement of the closed unmodified phase. -/
theorem fluid_shadow_base (hMount : G.Mounted) (t : X) {y : Ambient n}
    (hy : y ∈ closure (G.fluid t)) :
    ∃ f ∈ closure G.base, dist y f ≤ G.amplitude t * G.heightBound / (1 - G.contraction) := by
  obtain ⟨f, hf, hDist⟩ := generation_shadow (resetStage G.base (G.generationPiece t))
    G.base_nonempty (mul_nonneg (G.amplitude_bounds t).1 G.heightBound_nonneg)
    G.contraction_nonneg G.contraction_lt_one (fun j _ hy' ↦ G.stage_step hMount t j hy') y hy
  exact ⟨f, hf, by rwa [dist_comm]⟩

/-- At the octadic reset ratio the geometric normal sum has the
paper's factor of eight sevenths. -/
theorem fluid_shadow_base_octadic (hMount : G.Mounted) (hOctadic : G.contraction = 1 / 8)
    (t : X) {y : Ambient n} (hy : y ∈ closure (G.fluid t)) :
    ∃ f ∈ closure G.base, dist y f ≤ (8 / 7 : ℝ) * (G.amplitude t * G.heightBound) := by
  obtain ⟨f, hf, hDist⟩ := G.fluid_shadow_base hMount t hy
  refine ⟨f, hf, hDist.trans_eq ?_⟩
  rw [hOctadic]
  ring

private theorem siteWidth_le_ratio_of_mem (t : X) {i : ι} {w : List ι} (hi : i ∈ w) :
    G.siteWidth t w ≤ G.ratio t i := by
  induction w with
  | nil => simp at hi
  | cons j w ih =>
    rw [siteWidth_cons]
    rcases List.mem_cons.mp hi with rfl | hw
    · exact mul_le_of_le_one_right (G.ratio_bounds t i).1 (G.siteWidth_le_one t w)
    · exact (mul_le_of_le_one_left (G.siteWidth_bounds t w).1
        ((G.ratio_bounds t j).2.trans G.contraction_lt_one.le)).trans (ih hw)

/-- A positive physical width cutoff leaves finitely many complete reset
words. Contraction bounds their lengths, and every letter must itself
belong to the common finite width cutoff. -/
theorem finite_large_words (u : ℝ) (hu : 0 < u) :
    {w : List ι | ∃ t, u ≤ G.siteWidth t w}.Finite := by
  classical
  let A := {i | ∃ t, u ≤ G.ratio t i}
  let _ : Finite A := (G.finite_large_labels u hu).to_subtype
  have hPow : Tendsto (fun k : ℕ ↦ G.contraction ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg G.contraction_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hPow.eventually (gt_mem_nhds hu))
  refine ((List.finite_length_le A N).image (List.map Subtype.val)).subset ?_
  rintro w ⟨t, hw⟩
  have hLen : w.length ≤ N := by
    by_contra h
    exact (not_lt_of_ge (hw.trans (G.siteWidth_bounds t w).2))
      (hN w.length (le_of_lt (lt_of_not_ge h)))
  have hLetters : ∀ i ∈ w, i ∈ A :=
    fun i hi ↦ ⟨t, hw.trans (G.siteWidth_le_ratio_of_mem t hi)⟩
  exact ⟨w.attachWith (· ∈ A) hLetters, by simpa using hLen, by simp⟩

/-- For each positive width cutoff, the retained pieces are a finite union
of compact closed copies and the fixed closed phase. -/
theorem isClosed_truncatedFluid (t : X) (k : ℕ) (u : ℝ) (hu : 0 < u) :
    IsClosed (G.truncatedFluid t k u) := by
  classical
  have hFinite : {w : List ι | w.length ≤ k ∧ u ≤ G.siteWidth t w}.Finite :=
    (G.finite_large_words u hu).subset (fun _ hw ↦ ⟨t, hw.2⟩)
  rw [truncatedFluid, ← hFinite.coe_toFinset]
  exact isClosed_closure.union (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)

theorem fluid_eq_base_of_amplitude_zero {t : X} (ht : G.amplitude t = 0) :
    G.fluid t = G.base := by
  rw [G.fluid_eq_motionDomain]
  simp [motionDomain, motionPiece, physicalWidth, ht]

private theorem compactSideConvergence_fluid_at_zero (hMount : G.Mounted)
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀)) (hZero : G.amplitude t₀ = 0) :
    CompactSideConvergence (fun j ↦ G.fluid (t j)) (G.fluid t₀) := by
  rw [G.fluid_eq_base_of_amplitude_zero hZero]
  constructor
  · intro K _ hK
    exact Eventually.of_forall fun j ↦ hK.trans (interior_subset.trans
      (show G.base ⊆ G.fluid (t j) from (fun x hx ↦
        (mem_repeatedResetFluid_iff _ _ x).mpr (Or.inl hx))))
  · intro K hK hSub
    have hDisjoint : Disjoint K (closure G.base) := by
      simpa only [compl_compl] using hSub.disjoint_compl_right
    obtain ⟨δ, hδ, hSep⟩ := hDisjoint.exists_cthickenings hK isClosed_closure
    have hBudget : Tendsto ((fun x ↦ G.amplitude x * G.heightBound / (1 - G.contraction)) ∘ t)
        atTop (𝓝 0) := by
      have hCont : Continuous (fun x ↦ G.amplitude x * G.heightBound / (1 - G.contraction)) :=
        (G.continuous_amplitude.mul continuous_const).div_const _
      simpa only [hZero, zero_mul, zero_div] using hCont.continuousAt.tendsto.comp ht
    filter_upwards [hBudget.eventually (gt_mem_nhds hδ)] with j hj y hy hFluid
    obtain ⟨f, hf, hDist⟩ := G.fluid_shadow_base hMount (t j) hFluid
    have hNear := mem_cthickening_of_dist_le y f δ (closure G.base) hf (hDist.trans hj.le)
    exact (disjoint_left.mp hSep) (self_subset_cthickening (δ := δ) K hy) hNear

/-- The actual infinite reset union satisfies compact-side convergence.
At positive amplitude the retained physical labels stabilize at a
threshold off their limiting widths. At zero amplitude the normal
displacement bound gives convergence to the fixed base. -/
theorem compactSideConvergence_fluid (hMount : G.Mounted)
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀)) :
    CompactSideConvergence (fun j ↦ G.fluid (t j)) (G.fluid t₀) := by
  classical
  rcases (G.amplitude_bounds t₀).1.eq_or_lt with hZero | hPos
  · exact G.compactSideConvergence_fluid_at_zero hMount ht hZero.symm
  simp only [G.fluid_eq_motionDomain]
  apply compactSideConvergence_motionDomain ht G.open_base
    (fun w ↦ (G.wordTurn w).toHomeomorph.isOpenMap _ G.open_prototype)
  · intro w
    apply (isBounded_closedBall (x := (0 : Ambient n)) (r := G.prototypeRadius)).subset
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    change ‖G.wordTurn w z‖ ≤ G.prototypeRadius
    exact (G.wordTurn w).norm_map z ▸ G.prototype_bound z hz
  · exact fun w ↦ (G.continuous_wordMap w 0).continuousAt
  · exact fun w ↦ (G.continuous_physicalWidth w).continuousAt
  · intro ε hε
    let u₀ := ε / (4 * G.truncationConstant)
    have hu₀ : 0 < u₀ := div_pos hε (by positivity [G.truncationConstant_pos])
    let S := {w | ∃ x, u₀ ≤ G.siteWidth x w}
    have hS : S.Finite := G.finite_large_words u₀ hu₀
    let I := hS.toFinset
    have hInf : (Ioo u₀ (2 * u₀)).Infinite := Ioo_infinite (by linarith)
    obtain ⟨u, hu, huAvoid⟩ := hInf.exists_notMem_finite (hS.image (G.siteWidth t₀))
    have hu' : 0 < u := hu₀.trans hu.1
    have hNoTie (w : List ι) (hw : w ∈ I) : G.siteWidth t₀ w ≠ u :=
      fun h ↦ huAvoid ⟨w, hS.mem_toFinset.mp hw, h⟩
    have hAll (x : X) (w : List ι) (hw : u ≤ G.siteWidth x w) : w ∈ I :=
      hS.mem_toFinset.mpr ⟨x, hu.1.le.trans hw⟩
    have hBig : Tendsto (fun k : ℕ ↦ G.contraction ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg G.contraction_lt_one
    obtain ⟨k, hk⟩ := (hBig.eventually
      (gt_mem_nhds (show (0 : ℝ) < 2 * u₀ from by positivity))).exists
    let J := I.filter (fun w ↦ w.length ≤ k ∧ u ≤ G.siteWidth t₀ w)
    have hJ : (J : Set (List ι)) = {w | w.length ≤ k ∧ u ≤ G.siteWidth t₀ w} := by
      ext w
      constructor
      · intro hw
        exact (Finset.mem_filter.mp hw).2
      · rintro ⟨hd, hw⟩
        exact Finset.mem_filter.mpr ⟨hAll t₀ w hw, hd, hw⟩
    refine ⟨J, ?_, ?_⟩
    · intro w hw
      exact mul_pos (hu'.trans_le (Finset.mem_filter.mp hw).2.2) hPos
    · filter_upwards [eventually_widthCut_eq List.length k u I hAll hNoTie
        (fun w ↦ (G.continuous_siteWidth w).continuousAt)] with x hx
      have hEq : G.truncatedFluid x k u =
          truncatedMotionDomain G.base (fun w ↦ G.wordTurn w '' G.prototype)
            (fun w ↦ G.wordMap x w 0) (G.physicalWidth x) J := by
        unfold truncatedFluid truncatedMotionDomain
        rw [hx, ← hJ]
        rfl
      have hSmall : G.truncationConstant * (G.contraction ^ k + u) < ε := by
        have h := mul_lt_mul_of_pos_left (add_lt_add hk hu.2) G.truncationConstant_pos
        have hEq : G.truncationConstant * (2 * u₀ + 2 * u₀) = ε := by
          dsimp [u₀]
          field_simp [G.truncationConstant_pos.ne']
          ring
        exact h.trans_eq hEq
      change motionDomain G.base (fun w ↦ G.wordTurn w '' G.prototype)
          (fun w ↦ G.wordMap x w 0) (G.physicalWidth x) ⊆
        thickening ε (truncatedMotionDomain G.base (fun w ↦ G.wordTurn w '' G.prototype)
          (fun w ↦ G.wordMap x w 0) (G.physicalWidth x) J)
      rw [← hEq, ← G.fluid_eq_motionDomain]
      exact (subset_closure.trans (G.closure_fluid_subset_truncation hMount x k u hu'.le)).trans
        (cthickening_subset_thickening' hε hSmall _)

/-- A local inward collar suffices to mount the insertion. This makes
the mounting condition applicable when the phase at the supporting
plane is supplied as an open collar rather than a closed foot. -/
theorem mounted_of_inward_collar
    (hCollar : ∀ t w z, z ∈ G.prototype → 0 < G.physicalWidth t w →
      ∃ direction : Ambient n, ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo 0 r,
        G.wordMap t w (G.amplitude t • G.foot z) + s • direction ∈ G.ancestorFluid t w) :
    G.Mounted := by
  intro t w z hz hp
  obtain ⟨direction, r, hr, hInside⟩ := hCollar t w z hz hp
  let f := G.wordMap t w (G.amplitude t • G.foot z)
  let ray := fun s : ℝ ↦ f + s • direction
  have hRay : Continuous ray := by unfold ray; fun_prop
  have hZero : 0 ∈ closure (Ioo (0 : ℝ) r) := by rw [closure_Ioo hr.ne]; exact ⟨le_rfl, hr.le⟩
  have hSub : ray '' Ioo (0 : ℝ) r ⊆ G.ancestorFluid t w := by
    rintro _ ⟨s, hs, rfl⟩
    exact hInside s hs
  have hStart : f ∈ ray '' closure (Ioo (0 : ℝ) r) :=
    ⟨0, hZero, by simp [ray]⟩
  exact closure_mono hSub (image_closure_subset_closure_image hRay hStart)

end ResetMotion

section PlanarReset

variable {n : ℕ} {X ι : Type*} [TopologicalSpace X] (G : ResetMotion (n + 1) X ι)

/-- The common horizontal footprint supplied by the bound on the word
coordinates, independent of the attenuation parameter. -/
def ResetMotion.planarFootprint : Set (Ambient n) :=
  closedBall 0 (G.offsetBound / (1 - G.contraction) + G.prototypeRadius)

/-- A planar base gives a common lower height for the full reset family. -/
theorem ResetMotion.lower_height_of_planar_base (hBase : G.base = upperHalfSpace n)
    (hMount : G.Mounted) (t : X) {z : Ambient (n + 1)} (hz : z ∈ G.fluid t) :
    -(G.heightBound / (1 - G.contraction)) ≤ z.ofLp (Fin.last n) := by
  obtain ⟨f, hf, hd⟩ := G.fluid_shadow_base hMount t (subset_closure hz)
  have hNonnegative : closure G.base ⊆ {z : Ambient (n + 1) | 0 ≤ z.ofLp (Fin.last n)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)))
    rw [hBase]
    exact fun y hy ↦ (show 0 < y.ofLp (Fin.last n) from hy).le
  have hBudget : dist z f ≤ G.heightBound / (1 - G.contraction) :=
    hd.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left G.heightBound_nonneg (G.amplitude_bounds t).2)
      (sub_nonneg.mpr G.contraction_lt_one.le))
  have hCoord : f.ofLp (Fin.last n) - z.ofLp (Fin.last n) ≤ dist z f := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.dist_eq, dist_comm z f] using PiLp.dist_apply_le f z (Fin.last n)
  have hfHeight := hNonnegative hf
  change 0 ≤ f.ofLp (Fin.last n) at hfHeight
  linarith

/-- Planar points outside the common footprint remain exterior at every parameter. -/
theorem ResetMotion.exterior_of_notMem_planarFootprint (hBase : G.base = upperHalfSpace n)
    (t : X) {x : Ambient n} (hx : x ∉ G.planarFootprint) : planeEmbed x ∉ G.fluid t := by
  intro hy
  rw [G.fluid_eq_motionDomain] at hy
  rcases hy with hyBase | hyPiece
  · rw [hBase] at hyBase
    change 0 < (planeEmbed x).ofLp (Fin.last n) at hyBase
    exact (lt_irrefl (0 : ℝ)) (by simpa only [← horizontalLayer_zero x, horizontalLayer_height] using hyBase)
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hyPiece
    obtain ⟨_, z, hz, hEq⟩ := (G.mem_piece_iff t w (planeEmbed x)).mp hw
    have hBounds := G.norm_wordMap_le t w
      (G.scaled_norm_le t (G.prototype_bound z hz) G.prototypeRadius_nonneg) G.prototypeRadius_nonneg
    have hDrop : dropLast (planeEmbed x) = x := by
      change Harmonic.dropLast (planeEmbed x) = x
      rw [← horizontalLayer_zero x, dropLast_horizontalLayer]
    have hZero : dropLast (0 : Ambient (n + 1)) = 0 := rfl
    have hNorm : ‖x‖ ≤ ‖planeEmbed x‖ := by
      simpa only [hDrop, hZero, dist_zero_right] using dropLast_dist_le (planeEmbed x) 0
    exact hx (mem_closedBall.mpr (by rw [dist_zero_right]; exact hNorm.trans (hEq ▸ hBounds)))

/-- The actual reset geometry supplies the domain-motion, common floor, and
compact footprint hypotheses for planar continuity. The limiting exterior
corkscrews are the independent aperture input. -/
def ResetMotion.planarMotionAlong (hBase : G.base = upperHalfSpace n) (hMount : G.Mounted)
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀))
    (hc : HasExteriorCorkscrews (G.fluid t₀)) :
    PlanarMotionAlong (fun j ↦ G.fluid (t j)) (G.fluid t₀) where
  open_stages j := G.open_fluid (t j)
  open_limit := G.open_fluid t₀
  sides := G.compactSideConvergence_fluid hMount ht
  corkscrews := hc
  floor := -(G.heightBound / (1 - G.contraction))
  lower_stages j _ hz := G.lower_height_of_planar_base hBase hMount (t j) hz
  lower_limit _ hz := G.lower_height_of_planar_base hBase hMount t₀ hz
  footprint := G.planarFootprint
  compact_footprint := isCompact_closedBall _ _
  exterior_stages j _ hx := G.exterior_of_notMem_planarFootprint hBase (t j) hx
  exterior_limit _ hx := G.exterior_of_notMem_planarFootprint hBase t₀ hx

end PlanarReset

section RelativeFrameSites

variable {X d J : Type*} [TopologicalSpace X] [Fintype d] [Nonempty d]

/-- The physical side of a site in a raw frame cube is its fixed relative
Whitney side times the continuously varying raw cube side. -/
def frameSiteWidth (b : Box d) (relative : J → ℝ) (w : FrameWord d × J) : ℝ :=
  frameCubeSide b w.1 * relative w.2

theorem continuous_frameSiteWidth {box : X → Box d} (hBox : ContinuousBox box)
    (relative : J → ℝ) (w : FrameWord d × J) :
    Continuous (fun t ↦ frameSiteWidth (box t) relative w) := by
  simpa only [frameSiteWidth, Pi.mul_def] using
    (continuous_frameCubeSide hBox w.1).mul
      (continuous_const : Continuous (fun _ : X ↦ relative w.2))

/-- A relative chart origin is carried by the same raw cube placement,
including when the cube becomes full or vanishes. -/
def frameSiteOrigin (b : Box d) (relative : J → d → ℝ) (w : FrameWord d × J) : d → ℝ :=
  (frameCubeAt b w.1).corner + frameCubeSide b w.1 • relative w.2

theorem continuous_frameSiteOrigin {box : X → Box d} (hBox : ContinuousBox box)
    (relative : J → d → ℝ) (w : FrameWord d × J) :
    Continuous (fun t ↦ frameSiteOrigin (box t) relative w) := by
  apply continuous_pi
  intro i
  have hPart := ((continuous_frameCubeAt hBox w.1).corner i).add
    ((continuous_frameCubeSide hBox w.1).mul (continuous_const : Continuous (fun _ : X ↦ relative w.2 i)))
  simpa only [frameSiteOrigin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_def, Pi.mul_def]
    using hPart

omit [TopologicalSpace X] in
/-- Combining finite raw frame labels with a fixed relative Whitney
system preserves finiteness above every positive physical side. -/
theorem finite_frameSite_labels (box : X → Box d) (relative : J → ℝ) {u : ℝ} (hu : 0 < u)
    (hBox : ∀ t i, 0 ≤ (box t).width i ∧ (box t).width i ≤ 1)
    (hRel : ∀ i, relative i ∈ Icc 0 1)
    (hFinite : {i | u ≤ relative i}.Finite) :
    {w : FrameWord d × J | ∃ t, u ≤ frameSiteWidth (box t) relative w}.Finite := by
  apply ((finite_movingFrame_labels box hu hBox).prod hFinite).subset
  rintro ⟨w, i⟩ ⟨t, ht⟩
  have hn := frameCubeSide_nonneg (fun j ↦ (hBox t j).1) w
  have hOne : frameCubeSide (box t) w ≤ 1 := by
    obtain ⟨j⟩ := (inferInstance : Nonempty d)
    exact (frameCubeSide_le_pitch (fun k ↦ (hBox t k).1) w).trans
      ((Finset.inf'_le _ (Finset.mem_univ j)).trans (hBox t j).2)
  exact ⟨⟨t, ht.trans (mul_le_of_le_one_right hn (hRel i).2)⟩,
    ht.trans (mul_le_of_le_one_left (hRel i).1 hOne)⟩

end RelativeFrameSites

end

end ABG5
