module

public import ABG5.LateralDimension
public import Harmonic.PoleComparison

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Set
open scoped ENNReal NNReal

/-- The active patch sets the full dimension when each of the other
two patches has dimension at most the active patch dimension. -/
theorem upperHausdorffDimension_eq_active_patch {X : Type*}
    [EMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {S L F : Set X}
    (hS : MeasurableSet S) (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hfull : μ (S ∪ L ∪ F)ᶜ = 0)
    (hldim : upperHausdorffDimension (μ.restrict L) ≤ upperHausdorffDimension (μ.restrict S))
    (hfdim : dimH F ≤ upperHausdorffDimension (μ.restrict S)) :
    upperHausdorffDimension μ = upperHausdorffDimension (μ.restrict S) := by
  let ν := μ.restrict Sᶜ
  have hν : ν (L ∪ F)ᶜ = 0 := by
    change μ.restrict Sᶜ (L ∪ F)ᶜ = 0
    rw [Measure.restrict_apply (hL.union hF).compl]
    simpa only [union_assoc, compl_union, inter_comm] using hfull
  have hRestrict : ν.restrict (L ∪ F) = ν :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν)
  have hdom : ν ≤ μ.restrict L + μ.restrict F := by
    calc
      ν = ν.restrict (L ∪ F) := hRestrict.symm
      _ ≤ ν.restrict L + ν.restrict F := Measure.restrict_union_le _ _
      _ ≤ μ.restrict L + μ.restrict F :=
        add_le_add (Measure.restrict_mono_measure Measure.restrict_le_self _)
          (Measure.restrict_mono_measure Measure.restrict_le_self _)
  have hflat : upperHausdorffDimension (μ.restrict F) ≤ dimH F :=
    upperHausdorffDimension_le_dimH hF (by rw [Measure.restrict_apply hF.compl]; simp)
  have hrest : upperHausdorffDimension ν ≤ upperHausdorffDimension (μ.restrict S) := calc
    _ ≤ upperHausdorffDimension (μ.restrict L + μ.restrict F) :=
      upperHausdorffDimension_mono hdom
    _ = max (upperHausdorffDimension (μ.restrict L)) (upperHausdorffDimension (μ.restrict F)) :=
      upperHausdorffDimension_add _ _
    _ ≤ upperHausdorffDimension (μ.restrict S) := max_le hldim (hflat.trans hfdim)
  calc
    upperHausdorffDimension μ = upperHausdorffDimension (μ.restrict S + ν) :=
      congrArg upperHausdorffDimension (Measure.restrict_add_restrict_compl hS).symm
    _ = upperHausdorffDimension (μ.restrict S) := by
      rw [upperHausdorffDimension_add, max_eq_left hrest]

/-- Gluing score for the ordinary finite-pole exit measures. The active
patch is shared with its isolated model. The radial law must transfer
old harmonic-null sets to the meridional projection of the lateral exits. -/
theorem wolff_eq_isolated_active_score {k : ℕ}
    (base : Space k ≃L[ℝ] ℝ × Ambient (k+2))
    {U V W S L F : Set (Space (k+1))} {G : Set (Space k)}
    {p q : Space (k+1)} {g : Space k} {R : ℝ} {B : ℝ≥0}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hG : IsOpen G)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V)
    (hUF : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener _ x, exitTime U γ ≠ ⊤)
    (hVF : ∀ x ∈ V, ∀ᵐ γ ∂euclideanWiener _ x, exitTime V γ ≠ ⊤)
    (hWindow : U ∩ W = V ∩ W) (hS : MeasurableSet S)
    (hSW : S ⊆ W) (hSU : S ⊆ Uᶜ) (hSV : S ⊆ Vᶜ) (hp : p ∈ U) (hq : q ∈ V)
    (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hfull : harmonicMeasure U p (S ∪ L ∪ F)ᶜ = 0)
    (hpos : ∀ v ∈ L, 0 < (sectorCoordinates base v).1.1 + R)
    (hrad : ∀ v ∈ L, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ≤ B)
    (hproj : ((harmonicMeasure U p).restrict L).map
      (base.symm ∘ meridional R ∘ sectorCoordinates base) ≪ harmonicMeasure G g)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure V q))
    (hFlat : dimH F ≤ upperHausdorffDimension (harmonicMeasure V q))
    (hActive : upperHausdorffDimension ((harmonicMeasure V q).restrict S) =
      upperHausdorffDimension (harmonicMeasure V q)) :
    wolff U p = wolff V q := by
  obtain ⟨hUV, hVU⟩ := harmonicMeasure_common_window_mutuallyAbsolutelyContinuous
    (by omega) hU hV hW hUC hVC hUF hVF hWindow hS hSW hSU hSV hp hq
  have hSDim : upperHausdorffDimension ((harmonicMeasure U p).restrict S) =
      upperHausdorffDimension (harmonicMeasure V q) :=
    (upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous hUV hVU).trans hActive
  let : IsFiniteMeasure (harmonicMeasure G g) := ⟨by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_univ hG]
    exact measure_lt_top _ _⟩
  have hLat := euclidean_lateral_dimension_le base hL hpos hrad hproj
  have hh := upperHausdorffDimension_eq_active_patch hS hL hF hfull
    (hLat.trans (hInherited.trans_eq hSDim.symm)) (hFlat.trans_eq hSDim.symm)
  exact wolff_eq_of_exit_dimensions (hh.trans hSDim)

end ABG5
