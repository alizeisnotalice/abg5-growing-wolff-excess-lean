module

public import ABG5.ClippedScore
public import ABG5.PlacedActiveRoot
public import ABG5.SectorPlacement

/-! The protected sector step on actual positive-score clipped states. -/

open Harmonic MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace ABG5

/-- The geometric part of a marked state. The unbounded precursor is
recovered by adjoining the upper half-space to the boxed domain. -/
structure OutwardBoxState (k : ℕ) where
  vertical : Fin (k+3)
  precursor : Set (Space k)
  lower : Fin (k+3) → ℝ
  upper : Fin (k+3) → ℝ
  pole : Space k
  isOpen_precursor : IsOpen precursor
  preconnected_precursor : IsPreconnected precursor
  core_subset : gluingHalfSpace vertical ⊆ precursor
  compact_lower : IsCompact (closure (precursor \ gluingHalfSpace vertical))
  lower_in_box : closure (precursor \ gluingHalfSpace vertical) ⊆ gluingBox lower upper
  box_above : 0 < upper vertical
  box_below : lower vertical < 0
  pole_core : pole ∈ gluingHalfSpace vertical
  pole_box : pole ∈ gluingBox lower upper
  connected_clipping : IsPreconnected (precursor ∩ gluingBox lower upper)
  positive_score : 0 < wolff (precursor ∩ gluingBox lower upper) pole

namespace OutwardBoxState

variable {k : ℕ} (s : OutwardBoxState k)

def domain : Set (Space k) :=
  s.precursor ∩ gluingBox s.lower s.upper

noncomputable def score : ℝ :=
  wolff s.domain s.pole

theorem pole_domain : s.pole ∈ s.domain :=
  ⟨s.core_subset s.pole_core, s.pole_box⟩

theorem open_connected_bounded :
    IsOpen s.domain ∧ IsConnected s.domain ∧ Bornology.IsBounded s.domain :=
  ⟨s.isOpen_precursor.inter (isOpen_gluingBox _ _),
    ⟨⟨_, s.pole_domain⟩, s.connected_clipping⟩,
    (isBounded_gluingBox _ _).subset inter_subset_right⟩

/-- A positive reference law can start the recursion in a sufficiently
large box without changing its exit dimension. -/
theorem exists_initial_state (vertical : Fin (k+3))
    {G : Set (Space k)} {p : Space k}
    (hG : IsOpen G) (hGC : IsPreconnected G) (hCore : gluingHalfSpace vertical ⊆ G)
    (hK : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hp : p ∈ gluingHalfSpace vertical) (hPos : 0 < wolff G p) :
    ∃ t : OutwardBoxState k, t.vertical = vertical ∧ t.precursor = G ∧
      t.pole = p ∧ t.score = wolff G p := by
  let H := gluingHalfSpace vertical
  let K := closure (G \ H)
  obtain ⟨R, hR⟩ := (hK.union isCompact_singleton).bddAbove_image
    (f := fun x : Space k ↦ ‖x‖) continuous_norm.continuousOn
  let T := max 1 (R+1)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  let lower := fun _ : Fin (k+3) ↦ -T
  let upper := fun _ : Fin (k+3) ↦ T
  let W := gluingBox lower upper
  let D := G ∩ W
  have hBox : K ∪ {p} ⊆ W := by
    intro x hx i
    have hCoord := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hCoord
    have hNorm : ‖x‖ ≤ R := hR ⟨x, hx, rfl⟩
    have hx' : |x.ofLp i| < T :=
      (hCoord.trans hNorm).trans_lt ((lt_add_one R).trans_le (le_max_right _ _))
    exact abs_lt.mp hx'
  have hKBox : K ⊆ W := subset_union_left.trans hBox
  have hpBox : p ∈ W := hBox (Or.inr (mem_singleton p))
  have hH : IsOpen H :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (k+3) ↦ ℝ) _)
  have hD : IsPreconnected D := isPreconnected_clip_of_core hGC hH (isOpen_gluingBox lower upper)
    hCore (subset_closure.trans hKBox) ((convex_gluingHalfSpace _).inter
      (convex_gluingBox _ _)).isPreconnected
  have hDim := clipped_outward_max_dimension_eq vertical lower upper hG hGC hCore hK hKBox hD
    ⟨hCore hp, hpBox⟩
  have hStrictG : ((k+2:ℕ):ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure G p) := by
    apply (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) (exit_dimension_finite G p)).mp
    rw [ENNReal.toReal_natCast]
    rw [wolff_eq_dimension_sub] at hPos
    exact sub_pos.mp hPos
  rw [max_eq_left hStrictG.le] at hDim
  have hStrictD : ((k+2:ℕ):ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure D p) := by
    by_contra! hNot
    have he := max_eq_right hNot
    exact hStrictG.ne (he.symm.trans hDim.symm)
  have hSame : upperHausdorffDimension (harmonicMeasure D p) =
      upperHausdorffDimension (harmonicMeasure G p) := (hDim.trans (max_eq_left hStrictD.le)).symm
  have hScore : wolff D p = wolff G p := wolff_eq_of_exit_dimensions hSame
  refine ⟨⟨vertical, G, lower, upper, p, hG, hGC, hCore, hK, hKBox, hT, neg_neg_of_pos hT,
    hp, hpBox, hD, hScore.symm ▸ hPos⟩, rfl, rfl, rfl, hScore⟩

/-- A physical active template of at least the old positive score
gives a new boxed domain with its score and the exact old zero section. -/
theorem exists_step {A : Set (Space (k+1))} {q : Space (k+1)}
    (hA : IsOpen A) (hAC : IsPreconnected A) (hq : q ∈ A)
    (hACore : gluingHalfSpace s.vertical.castSucc ⊆ A)
    (hAK : IsCompact (closure (A \ gluingHalfSpace s.vertical.castSucc)))
    (hOrder : s.score ≤ wolff A q) :
    ∃ t : OutwardBoxState (k+1),
      t.vertical = s.vertical.castSucc ∧
      (∀ i : Fin (k+3), t.lower i.castSucc = s.lower i ∧ t.upper i.castSucc = s.upper i) ∧
      t.pole = euclideanZero s.pole ∧ euclideanZero ⁻¹' t.domain = s.domain ∧
      t.score = wolff A q := by
  obtain ⟨axis, hAxis⟩ := exists_ne s.vertical
  let σ := Equiv.swap (Fin.last (k+2)) axis
  have hHorizontal : s.vertical ≠ σ (Fin.last (k+2)) := by simpa [σ] using hAxis.symm
  obtain ⟨R, c, T, _, hc, _, hRad, hProtected⟩ :=
    exists_protected_inherited_support σ s.vertical hHorizontal (isOpen_gluingBox s.lower s.upper)
      s.compact_lower s.lower_in_box
  have hK : closure (inheritedPrecursor σ s.vertical R c s.precursor \
      gluingHalfSpace s.vertical.castSucc) ⊆ extendedGluingBox s.lower s.upper T := by
    intro x hx
    obtain ⟨hBox,hHeight⟩ := hProtected hx
    exact mem_extendedGluingBox.mpr ⟨hBox, abs_lt.mp hHeight⟩
  obtain ⟨hInherit, hExcess⟩ := clipped_precursor_inherited_score_bounds s.vertical s.lower s.upper
    s.isOpen_precursor s.preconnected_precursor s.core_subset s.compact_lower s.lower_in_box
    s.connected_clipping s.pole_domain s.positive_score hOrder
  obtain ⟨r, hr, a, T', _, _, hU, hUC, _, hp, hSection, hScore, hInheritedBox, hActiveBox⟩ :=
    exists_bounded_placed_active_gluing_with_support σ s.vertical hc s.lower s.upper
      s.isOpen_precursor hA s.preconnected_precursor hAC hHorizontal s.core_subset hACore
      s.compact_lower hAK hRad hK s.box_below s.box_above (s.core_subset s.pole_core)
      s.pole_box hq hInherit hExcess
  let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Space (k+1)))
  let lo := Fin.snoc (α := fun _ ↦ ℝ) s.lower (-T')
  let hi := Fin.snoc (α := fun _ ↦ ℝ) s.upper T'
  let U := protectedGluing σ s.vertical R c s.precursor (e '' A) lo hi
  let H := gluingHalfSpace s.vertical.castSucc
  let G' := H ∪ U
  obtain ⟨hRecover, hClosed⟩ := protectedGluing_precursor_and_lowerSupport σ s.vertical R c
    s.precursor (e '' A) lo hi hInheritedBox hActiveBox
  have hBoxed : G' ∩ gluingBox lo hi = U := by
    change (H ∪ U) ∩ gluingBox lo hi = U
    rw [← hRecover]
    rfl
  have hpH : planeEmbed s.pole ∈ H := by
    change 0 < (planeEmbed s.pole).ofLp s.vertical.castSucc
    simpa only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc,
      gluingHalfSpace, mem_ofPred_eq] using s.pole_core
  have hHopen : IsOpen H :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin ((k+1)+3) ↦ ℝ) _)
  have hHconv : Convex ℝ H := (convex_Ioi (0:ℝ)).linear_preimage
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin ((k+1)+3) ↦ ℝ) s.vertical.castSucc).toLinearMap
  have hG'C : IsPreconnected G' := hHconv.isPreconnected.union _ hpH hp hUC
  have hNewPos : 0 < wolff U (planeEmbed s.pole) := by
    rw [hScore]
    exact s.positive_score.trans_le hOrder
  let t : OutwardBoxState (k+1) := {
    vertical := s.vertical.castSucc
    precursor := G'
    lower := lo
    upper := hi
    pole := planeEmbed s.pole
    isOpen_precursor := hHopen.union hU
    preconnected_precursor := hG'C
    core_subset := subset_union_left
    compact_lower := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, (isBounded_gluingBox lo hi).subset hClosed⟩
    lower_in_box := hClosed
    box_above := by simpa [hi] using s.box_above
    box_below := by simpa [lo] using s.box_below
    pole_core := hpH
    pole_box := hp.2
    connected_clipping := hBoxed.symm ▸ hUC
    positive_score := hBoxed.symm ▸ hNewPos }
  refine ⟨t, rfl, fun i ↦ ⟨by simp [t, lo], by simp [t, hi]⟩, rfl, ?_, ?_⟩
  · rw [show t.domain = U from hBoxed, ← planeEmbed_eq_euclideanZero]
    exact hSection
  · simpa only [score, show t.domain = U from hBoxed] using hScore

end OutwardBoxState

end ABG5
