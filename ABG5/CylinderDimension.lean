module

public import ABG5.Transverse
public import ABG5.ProductDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-- Split off the final Euclidean coordinate. -/
def splitLinear (n : ℕ) : Ambient (n+1) ≃ₗ[ℝ] Ambient n × ℝ where
  toFun := splitPoint
  invFun z := WithLp.toLp 2 (Fin.snoc z.1.ofLp z.2)
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    exact Fin.lastCases (by simp [splitPoint]) (fun j => by simp [splitPoint,dropLast]) i
  right_inv z := by
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext i
      simp [splitPoint, dropLast]
    · simp [splitPoint]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dimension_map_le_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : E ≃L[ℝ] F) (m : Measure E) :
    upperHausdorffDimension (m.map f) ≤ upperHausdorffDimension m := by
  unfold upperHausdorffDimension
  apply le_sInf
  rintro _ ⟨s,hsm,hs,rfl⟩
  have hIm : MeasurableSet (f '' s) := f.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hsm
  apply sInf_le
  refine ⟨f '' s, hIm, ?_, f.dimH_image s⟩
  rw [Measure.map_apply f.continuous.measurable hIm.compl, preimage_compl,
    f.injective.preimage_image, hs]

private theorem dimension_map_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (μ : Measure E) :
    upperHausdorffDimension (μ.map e) = upperHausdorffDimension μ := by
  apply le_antisymm (dimension_map_le_linear e μ)
  have h := dimension_map_le_linear e.symm (μ.map e)
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,
    Measure.map_id] at h

/-- In the Euclidean metric the genuine exit measure of an infinite cylinder
has upper Hausdorff dimension d+1 when the old bounded domain has exact
finite-pole exit dimension d. -/
theorem harmonic_cylinder_dimension_open {n : ℕ} (p : Ambient (n+1))
    {D : Set (Ambient n)} (hD : IsOpen D) (hp : dropLast p ∈ D)
    (hμ : harmonicMeasure D (dropLast p) ≠ 0)
    {d : ℝ≥0} (hd : ∀ᵐ x ∂harmonicMeasure D (dropLast p),
      Tendsto (localDimensionQuotient (harmonicMeasure D (dropLast p)) x) (𝓝[>] 0) (𝓝 (d:ℝ))) :
    upperHausdorffDimension (harmonicMeasure (dropLast ⁻¹' D) p) = ((d+1 : ℝ≥0) : ENNReal) := by
  let N := harmonicMeasure (dropLast ⁻¹' D) p
  let M := harmonicMeasure D (dropLast p)
  let e := (splitLinear n).toContinuousLinearEquiv
  have hc (S : Set (Ambient n × ℝ)) (hS : MeasurableSet S) :
      (N.map e) S = 0 ↔ (M.prod volume) S = 0 := by
    rw [Measure.map_apply e.continuous.measurable hS]
    exact harmonic_cylinder_null_iff_open p hD hp hS
  have hclass : upperHausdorffDimension (N.map e) = upperHausdorffDimension (M.prod volume) :=
    upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous
      (Measure.AbsolutelyContinuous.mk (fun S hS => (hc S hS).mpr))
      (Measure.AbsolutelyContinuous.mk (fun S hS => (hc S hS).mp))
  have : IsFiniteMeasure M := harmonicMeasure_finite D (dropLast p)
  exact (dimension_map_linear e N).symm.trans (hclass.trans (dimension_times_lebesgue_of_nonzero M hμ hd))

theorem harmonic_cylinder_dimension {n : ℕ} (hn : 0 < n) (p : Ambient (n+1))
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hp : dropLast p ∈ D)
    {d : ℝ≥0} (hd : ∀ᵐ x ∂harmonicMeasure D (dropLast p),
      Tendsto (localDimensionQuotient (harmonicMeasure D (dropLast p)) x) (𝓝[>] 0) (𝓝 (d:ℝ))) :
    upperHausdorffDimension (harmonicMeasure (dropLast ⁻¹' D) p) = ((d+1 : ℝ≥0) : ENNReal) := by
  have : IsProbabilityMeasure (harmonicMeasure D (dropLast p)) := harmonicMeasure_isProbabilityMeasure hn _ hD hb
  exact harmonic_cylinder_dimension_open p hD hp (Measure.measure_univ_ne_zero.mp (by simp)) hd

end ABG5
