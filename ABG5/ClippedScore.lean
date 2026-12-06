module

public import ABG5.GluedBoundaryCover
public import Harmonic.PoleComparison

/-! Upper exit dimensions at the unbounded precursor and its clipping. -/

open Harmonic MeasureTheory Set
open scoped ENNReal

@[expose] public section
namespace ABG5

private theorem upperDimension_le_max_of_cover {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hFull : μ (S ∪ F)ᶜ = 0) :
    upperHausdorffDimension μ ≤ max (upperHausdorffDimension (μ.restrict S)) (dimH F) := by
  have hNull : (μ.restrict Sᶜ) Fᶜ = 0 := by
    rw [Measure.restrict_apply hF.compl, inter_comm, ← compl_union]
    exact hFull
  have hμ : μ = μ.restrict S + μ.restrict Sᶜ :=
    (Measure.restrict_add_restrict_compl hS).symm
  calc
    upperHausdorffDimension μ =
        max (upperHausdorffDimension (μ.restrict S))
          (upperHausdorffDimension (μ.restrict Sᶜ)) := by
      rw [← upperHausdorffDimension_add, ← hμ]
    _ ≤ _ := max_le_max_left _ (upperHausdorffDimension_le_dimH hF hNull)

/-- Above the flat boundary dimension, the clipped outward domain and
its precursor have the same finite-pole harmonic dimension. The lower
perturbation lies strictly inside the box. -/
theorem clipped_outward_max_dimension_eq {n : ℕ} (vertical : Fin (n+1))
    (lower upper : Fin (n+1) → ℝ) {G : Set (Ambient (n+1))} {p : Ambient (n+1)}
    (hG : IsOpen G) (hGC : IsPreconnected G) (hCore : gluingHalfSpace vertical ⊆ G)
    (hK : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hKBox : closure (G \ gluingHalfSpace vertical) ⊆ gluingBox lower upper)
    (hConnected : IsPreconnected (G ∩ gluingBox lower upper))
    (hp : p ∈ G ∩ gluingBox lower upper) :
    max (upperHausdorffDimension (harmonicMeasure G p)) (n : ℝ≥0∞) =
      max (upperHausdorffDimension (harmonicMeasure (G ∩ gluingBox lower upper) p)) (n : ℝ≥0∞) := by
  let H := gluingHalfSpace vertical
  let W := gluingBox lower upper
  let D := G ∩ W
  let S := frontier G ∩ W
  have hW : IsOpen W := isOpen_gluingBox _ _
  have hD : IsOpen D := hG.inter hW
  have hS : MeasurableSet S := isClosed_frontier.measurableSet.inter hW.measurableSet
  have hGFin (z : Ambient (n+1)) : ∀ᵐ γ ∂euclideanWiener (n+1) z, exitTime G γ ≠ ⊤ := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image
      (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) vertical).continuousOn
    apply euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z vertical (a := min 0 a)
    intro x hx
    by_cases h : x ∈ H
    · exact (min_le_left _ _).trans (show 0 < x.ofLp vertical from h).le
    · exact (min_le_right _ _).trans (ha ⟨x, subset_closure ⟨hx, h⟩, rfl⟩)
  have hDFin (z : Ambient (n+1)) : ∀ᵐ γ ∂euclideanWiener (n+1) z, exitTime D γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit (n := n+1) (Nat.zero_lt_succ n) z
      ((isBounded_gluingBox lower upper).subset inter_subset_right)
  have hSOut : S ⊆ Gᶜ := by
    intro z hz
    simpa only [mem_compl_iff, hG.interior_eq] using hz.1.2
  obtain ⟨hGD, hDG⟩ := harmonicMeasure_common_window_mutuallyAbsolutelyContinuous
    (Nat.zero_lt_succ n) hG hD hW hGC hConnected (fun z _ ↦ hGFin z) (fun z _ ↦ hDFin z)
    (show G ∩ W = D ∩ W by simp [D]) hS inter_subset_right hSOut
    (hSOut.trans (compl_subset_compl.mpr inter_subset_left)) hp.1 hp
  have hRestricted := upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous hGD hDG
  have hGcover : frontier G ⊆ S ∪ frontier H := by
    have hUnion : G = H ∪ (G \ H) := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ H
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
      · rintro (h|h)
        · exact hCore h
        · exact h.1
    intro z hz
    have h := frontier_union_subset H (G \ H) (hUnion ▸ hz)
    rcases h with h | h
    · exact Or.inr h.1
    · exact Or.inl ⟨hz, hKBox (frontier_subset_closure h.2)⟩
  have hDcover : frontier D ⊆ S ∪ (frontier H ∪ frontier W) := by
    intro z hz
    rcases frontier_inter_subset G W hz with h | h
    · rcases hGcover h.1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2)
  have hGfull : harmonicMeasure G p (S ∪ frontier H)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hGcover) (harmonicMeasure_frontier_compl hG hp.1)
  have hDfull : harmonicMeasure D p (S ∪ (frontier H ∪ frontier W))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hDcover) (harmonicMeasure_frontier_compl hD hp)
  have hHdim : dimH (frontier H) ≤ (n : ℝ≥0∞) := dimH_frontier_gluingHalfSpace_le vertical
  have hWdim : dimH (frontier W) ≤ (n : ℝ≥0∞) := dimH_frontier_gluingBox_le lower upper
  have hFlatDim : dimH (frontier H ∪ frontier W) ≤ (n : ℝ≥0∞) := by
    rw [dimH_union]
    exact max_le hHdim hWdim
  have hGupper := (upperDimension_le_max_of_cover hS isClosed_frontier.measurableSet hGfull).trans
    (max_le_max_left _ hHdim)
  have hDupper := (upperDimension_le_max_of_cover hS
    (isClosed_frontier.measurableSet.union isClosed_frontier.measurableSet) hDfull).trans
    (max_le_max_left _ hFlatDim)
  have hGsmall := upperHausdorffDimension_mono (Measure.restrict_le_self (s := S) (μ := harmonicMeasure G p))
  have hDsmall := upperHausdorffDimension_mono (Measure.restrict_le_self (s := S) (μ := harmonicMeasure D p))
  have hGmax : max (upperHausdorffDimension (harmonicMeasure G p)) (n : ℝ≥0∞) =
      max (upperHausdorffDimension ((harmonicMeasure G p).restrict S)) (n : ℝ≥0∞) :=
    le_antisymm (max_le hGupper (le_max_right _ _)) (max_le_max_right _ hGsmall)
  have hDmax : max (upperHausdorffDimension (harmonicMeasure D p)) (n : ℝ≥0∞) =
      max (upperHausdorffDimension ((harmonicMeasure D p).restrict S)) (n : ℝ≥0∞) :=
    le_antisymm (max_le hDupper (le_max_right _ _)) (max_le_max_right _ hDsmall)
  change max (upperHausdorffDimension (harmonicMeasure G p)) _ =
    max (upperHausdorffDimension (harmonicMeasure D p)) _
  rw [hGmax, hDmax, hRestricted]

/-- Clipping preserves the full harmonic dimension when the clipped
law has positive excess over the ambient boundary dimension. -/
theorem clipped_outward_dimension_eq_of_strict {n : ℕ} (vertical : Fin (n+1))
    (lower upper : Fin (n+1) → ℝ) {G : Set (Ambient (n+1))} {p : Ambient (n+1)}
    (hG : IsOpen G) (hGC : IsPreconnected G) (hCore : gluingHalfSpace vertical ⊆ G)
    (hK : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hKBox : closure (G \ gluingHalfSpace vertical) ⊆ gluingBox lower upper)
    (hConnected : IsPreconnected (G ∩ gluingBox lower upper))
    (hp : p ∈ G ∩ gluingBox lower upper)
    (hStrict : (n : ℝ≥0∞) <
      upperHausdorffDimension (harmonicMeasure (G ∩ gluingBox lower upper) p)) :
    upperHausdorffDimension (harmonicMeasure G p) =
      upperHausdorffDimension (harmonicMeasure (G ∩ gluingBox lower upper) p) := by
  have h := clipped_outward_max_dimension_eq vertical lower upper hG hGC hCore hK hKBox hConnected hp
  rw [max_eq_left hStrict.le] at h
  have hStrictG : (n : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure G p) := by
    by_contra! hNot
    rw [max_eq_right hNot] at h
    exact hStrict.ne h
  rwa [max_eq_left hStrictG.le] at h

/-- The dimension hypotheses for inherited-sector gluing follow from
positivity and monotonicity of the actual bounded-domain scores. -/
theorem clipped_precursor_inherited_score_bounds {k : ℕ} (vertical : Fin (k+3))
    (lower upper : Fin (k+3) → ℝ)
    {G : Set (Space k)} {A : Set (Space (k+1))} {p : Space k} {q : Space (k+1)}
    (hG : IsOpen G) (hGC : IsPreconnected G) (hCore : gluingHalfSpace vertical ⊆ G)
    (hK : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hKBox : closure (G \ gluingHalfSpace vertical) ⊆ gluingBox lower upper)
    (hConnected : IsPreconnected (G ∩ gluingBox lower upper))
    (hp : p ∈ G ∩ gluingBox lower upper)
    (hOld : 0 < wolff (G ∩ gluingBox lower upper) p)
    (hOrder : wolff (G ∩ gluingBox lower upper) p ≤ wolff A q) :
    upperHausdorffDimension (harmonicMeasure G p) + 1 ≤
        upperHausdorffDimension (harmonicMeasure A q) ∧
      ((k+3:ℕ) : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure A q) := by
  let D := G ∩ gluingBox lower upper
  let d := upperHausdorffDimension (harmonicMeasure D p)
  let e := upperHausdorffDimension (harmonicMeasure A q)
  have hdFin : d ≠ ⊤ := exit_dimension_finite D p
  have heFin : e ≠ ⊤ := exit_dimension_finite A q
  have hdReal : ((k+2:ℕ):ℝ) < d.toReal := sub_pos.mp (by
    simpa only [wolff_eq_dimension_sub, d, D] using hOld)
  have hd : ((k+2:ℕ):ℝ≥0∞) < d :=
    (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) hdFin).mp
      (by simpa only [ENNReal.toReal_natCast] using hdReal)
  have hGd : upperHausdorffDimension (harmonicMeasure G p) = d :=
    clipped_outward_dimension_eq_of_strict vertical lower upper hG hGC hCore
      hK hKBox hConnected hp hd
  have hComparison : d.toReal - ((k+2:ℕ):ℝ) ≤ e.toReal - ((k+1+2:ℕ):ℝ) := by
    simpa only [wolff_eq_dimension_sub, d, e, D] using hOrder
  have hde : d.toReal + 1 ≤ e.toReal := by
    push_cast at hComparison
    linarith
  have heReal : ((k+3:ℕ):ℝ) < e.toReal := by
    push_cast at hdReal ⊢
    linarith
  refine ⟨?_, (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) heFin).mp
    (by simpa only [ENNReal.toReal_natCast] using heReal)⟩
  rw [hGd]
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hdFin, ENNReal.one_ne_top⟩) heFin).mp
  simpa only [ENNReal.toReal_add hdFin ENNReal.one_ne_top, ENNReal.toReal_one] using hde

end ABG5
