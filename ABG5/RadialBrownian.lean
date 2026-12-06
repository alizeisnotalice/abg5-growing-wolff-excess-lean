module

public import ABG5.Radial
public import Harmonic.EuclideanMarkov
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The planar Gaussian radial transition

Polar coordinates turn the product of the two scalar Gaussian densities into
a scalar density. Periodicity removes the dependence on the starting angle.
-/

@[expose] public section

namespace ABG5

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Interval BigOperators

noncomputable section

/-- The Euclidean length of a point in planar Cartesian coordinates. -/
def planarRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

@[fun_prop]
theorem continuous_planarRadius : Continuous planarRadius := by
  unfold planarRadius
  fun_prop

private lemma planarRadius_polar (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    planarRadius (polarCoord.symm p) = p.1 := by
  simp only [planarRadius, polarCoord_symm_apply]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hp]

/-- The angular integral with the value at the maximum factored out. -/
def radialAngularIntegral (z : ℝ) : ℝ :=
  ∫ θ in Ioo (-Real.pi) Real.pi, Real.exp (z * (Real.cos θ - 1))

/-- The angular factor in the ratio of radial and scalar Gaussian densities. -/
def radialAngularFactor (z : ℝ) : ℝ :=
  Real.sqrt (z / (2 * Real.pi)) * radialAngularIntegral z

/-- The density of the radius after a time increment of variance `t`,
starting at a planar point with radius `r`. -/
def radialGaussianPDF (r : ℝ) (t : ℝ≥0) (s : ℝ) : ℝ :=
  if 0 < s then
    s / (2 * Real.pi * t) * Real.exp (-((s - r)^2) / (2 * t)) *
      radialAngularIntegral (r * s / t)
  else 0

private lemma angularIntegral_shift (z a : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, Real.exp (z * (Real.cos (θ - a) - 1))) =
      radialAngularIntegral z := by
  let f : ℝ → ℝ := fun θ ↦ Real.exp (z * (Real.cos θ - 1))
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp only [f, Real.cos_add_two_pi]
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [radialAngularIntegral, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    ← intervalIntegral.integral_of_le hπ]
  change (∫ θ in -Real.pi..Real.pi, f (θ - a)) = ∫ θ in -Real.pi..Real.pi, f θ
  rw [intervalIntegral.integral_comp_sub_right]
  convert hp.intervalIntegral_add_eq (-Real.pi - a) (-Real.pi) using 2 <;> ring

private lemma planarRadius_complex (p : ℝ × ℝ) :
    planarRadius p = ‖Complex.equivRealProd.symm p‖ := by
  rw [planarRadius, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma planarRadius_sq (p : ℝ × ℝ) :
    planarRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  unfold planarRadius
  exact Real.sq_sqrt (by positivity)

private lemma planarRadius_polar_distance_sq (c p : ℝ × ℝ) :
    ((polarCoord.symm p).1 - c.1)^2 + ((polarCoord.symm p).2 - c.2)^2 =
      (p.1 - planarRadius c)^2 + 2 * (planarRadius c * p.1) *
        (1 - Real.cos (p.2 - Complex.arg (Complex.equivRealProd.symm c))) := by
  have h₁ : planarRadius c * Real.cos (Complex.arg (Complex.equivRealProd.symm c)) = c.1 := by
    rw [planarRadius_complex, Complex.norm_mul_cos_arg]
    rfl
  have h₂ : planarRadius c * Real.sin (Complex.arg (Complex.equivRealProd.symm c)) = c.2 := by
    rw [planarRadius_complex, Complex.norm_mul_sin_arg]
    rfl
  simp only [polarCoord_symm_apply, Real.cos_sub]
  linear_combination
    p.1^2 * Real.cos_sq_add_sin_sq p.2 - planarRadius_sq c +
      2 * p.1 * Real.cos p.2 * h₁ + 2 * p.1 * Real.sin p.2 * h₂

private lemma gaussianPDFReal_prod_polar (c p : ℝ × ℝ) {t : ℝ≥0} (ht : 0 < t) :
    gaussianPDFReal c.1 t (polarCoord.symm p).1 *
      gaussianPDFReal c.2 t (polarCoord.symm p).2 =
      (1 / (2 * Real.pi * t) * Real.exp (-((p.1 - planarRadius c)^2) / (2 * t))) *
        Real.exp (planarRadius c * p.1 / t *
          (Real.cos (p.2 - Complex.arg (Complex.equivRealProd.symm c)) - 1)) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have harg : 0 ≤ (2 * Real.pi * t : ℝ) := by positivity
  simp only [gaussianPDFReal, one_div]
  rw [show (√(2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp _ *
      ((√(2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp _) =
      ((√(2 * Real.pi * (t : ℝ)))⁻¹)^2 *
        (Real.exp (-(((polarCoord.symm p).1 - c.1)^2) / (2 * t)) *
          Real.exp (-(((polarCoord.symm p).2 - c.2)^2) / (2 * t))) by ring]
  rw [inv_pow, Real.sq_sqrt harg, ← Real.exp_add,
    mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  rw [← add_div, ← neg_add, planarRadius_polar_distance_sq]
  field_simp
  ring

private lemma continuous_angularIntegrand (z a : ℝ) :
    Continuous (fun θ : ℝ ↦ Real.exp (z * (Real.cos (θ - a) - 1))) := by fun_prop

private lemma integrableOn_angularIntegrand (z a : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.exp (z * (Real.cos (θ - a) - 1)))
      (Ioo (-Real.pi) Real.pi) := by
  exact ((continuous_angularIntegrand z a).integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma lintegral_angularIntegrand (z a : ℝ) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.exp (z * (Real.cos (θ - a) - 1)))) =
      ENNReal.ofReal (radialAngularIntegral z) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_angularIntegrand z a)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), angularIntegral_shift]

theorem radialAngularIntegral_nonneg (z : ℝ) : 0 ≤ radialAngularIntegral z := by
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

theorem radialGaussianPDF_nonneg (r : ℝ) (t : ℝ≥0) (s : ℝ) :
    0 ≤ radialGaussianPDF r t s := by
  unfold radialGaussianPDF
  split_ifs with hs
  · exact mul_nonneg (by positivity) (radialAngularIntegral_nonneg _)
  · rfl

/-- The exact ratio in the paper, in multiplicative form. -/
theorem radialGaussianPDF_eq_gaussianPDFReal_mul {r s : ℝ} {t : ℝ≥0}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    radialGaussianPDF r t s = gaussianPDFReal r t s *
      (Real.sqrt (s / r) * radialAngularFactor (r * s / t)) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hπ := Real.pi_pos
  rw [radialGaussianPDF, ite_eq_left hs, gaussianPDFReal, radialAngularFactor]
  have hsqrt :
      Real.sqrt (s / r) * Real.sqrt (r * s / (t : ℝ) / (2 * Real.pi)) =
        s / Real.sqrt (2 * Real.pi * t) := by
    calc
      _ = √(s / r * (r * s / (t : ℝ) / (2 * Real.pi))) := (Real.sqrt_mul (by positivity) _).symm
      _ = √(s^2 / (2 * Real.pi * (t : ℝ))) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le]
  calc
    _ = (s / (2 * Real.pi * t)) *
        (Real.exp (-((s - r)^2) / (2 * t)) * radialAngularIntegral (r * s / t)) := by ring
    _ = _ := by
      rw [← mul_assoc (√(s / r)), hsqrt]
      have hroot : √(2 * Real.pi * (t : ℝ)) ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring

/-- Polar integration gives the actual density of the pushforward of the
product Gaussian under the Euclidean radius, for every starting angle. -/
theorem planarGaussian_map_planarRadius (c : ℝ × ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ((gaussianReal c.1 t).prod (gaussianReal c.2 t)).map planarRadius =
      volume.withDensity (fun s ↦ ENNReal.ofReal (radialGaussianPDF (planarRadius c) t s)) := by
  ext B hB
  have hpre := continuous_planarRadius.measurable hB
  let h : ℝ × ℝ → ℝ≥0∞ :=
    (planarRadius ⁻¹' B).indicator (fun p ↦ gaussianPDF c.1 t p.1 * gaussianPDF c.2 t p.2)
  have hh : Measurable h :=
    (((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)).indicator hpre
  rw [Measure.map_apply continuous_planarRadius.measurable hB,
    gaussianReal_of_var_ne_zero _ ht.ne', gaussianReal_of_var_ne_zero _ ht.ne',
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod, withDensity_apply _ hpre, withDensity_apply _ hB,
    ← lintegral_indicator hpre]
  change (∫⁻ p, h p) = _
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [smul_eq_mul]
  have hF : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal x.1 * h (polarCoord.symm x)) :=
    measurable_fst.ennreal_ofReal.mul (hh.comp continuous_polarCoord_symm.measurable)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hF.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hB]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : 0 < s
  · rw [indicator_of_mem (by exact hs : s ∈ Ioi (0 : ℝ))]
    have hrad (θ : ℝ) : planarRadius (polarCoord.symm (s, θ)) = s :=
      planarRadius_polar (s, θ) hs.le
    by_cases hBs : s ∈ B
    · rw [indicator_of_mem hBs, radialGaussianPDF, ite_eq_left hs]
      have hnn : 0 ≤ s / (2 * Real.pi * (t : ℝ)) *
        Real.exp (-((s - planarRadius c)^2) / (2 * t)) := by positivity
      calc
        _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (s / (2 * Real.pi * (t : ℝ)) *
              Real.exp (-((s - planarRadius c)^2) / (2 * t))) *
                ENNReal.ofReal (Real.exp (planarRadius c * s / t *
                  (Real.cos (θ - Complex.arg (Complex.equivRealProd.symm c)) - 1))) := by
          refine lintegral_congr fun θ ↦ ?_
          change ENNReal.ofReal s * h (polarCoord.symm (s, θ)) = _
          have hm : polarCoord.symm (s, θ) ∈ planarRadius ⁻¹' B := by
            change planarRadius (polarCoord.symm (s, θ)) ∈ B
            rwa [hrad]
          simp only [h, indicator_of_mem hm, gaussianPDF_def]
          rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
            gaussianPDFReal_prod_polar c (s, θ) ht,
            ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hnn]
          congr 1
          ring
        _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_angularIntegrand,
            ← ENNReal.ofReal_mul hnn]
    · rw [indicator_of_notMem hBs]
      trans ∫⁻ _θ in Ioo (-Real.pi) Real.pi, 0
      · refine lintegral_congr fun θ ↦ ?_
        change ENNReal.ofReal s * h (polarCoord.symm (s, θ)) = 0
        have hm : polarCoord.symm (s, θ) ∉ planarRadius ⁻¹' B := by
          change planarRadius (polarCoord.symm (s, θ)) ∉ B
          rwa [hrad]
        simp only [h, indicator_of_notMem hm, mul_zero]
      · exact lintegral_zero
  · rw [indicator_of_notMem (by exact hs : s ∉ Ioi (0 : ℝ))]
    by_cases hBs : s ∈ B
    · rw [indicator_of_mem hBs, radialGaussianPDF, ite_eq_right hs, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hBs]

@[fun_prop]
theorem measurable_radialAngularIntegral : Measurable radialAngularIntegral := by
  have hInt (z : ℝ) : radialAngularIntegral z =
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.exp (z * (Real.cos θ - 1)))).toReal := by
    rw [show (fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (z * (Real.cos θ - 1)))) =
        (fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (z * (Real.cos (θ - 0) - 1)))) by simp,
      lintegral_angularIntegrand, ENNReal.toReal_ofReal (radialAngularIntegral_nonneg _)]
  rw [show radialAngularIntegral = _ from funext hInt]
  apply Measurable.ennreal_toReal
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
    ENNReal.ofReal (Real.exp (p.1 * (Real.cos p.2 - 1)))) (by fun_prop)

@[fun_prop]
theorem measurable_radialGaussianPDF (t : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ radialGaussianPDF p.1 t p.2) := by
  unfold radialGaussianPDF
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

/-- The Euclidean plane written in its two Cartesian coordinates. -/
def planarCoordinates (x : Harmonic.Ambient 2) : ℝ × ℝ :=
  (x.ofLp 0, x.ofLp 1)

@[fun_prop]
theorem measurable_planarCoordinates : Measurable planarCoordinates :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable

@[fun_prop]
private lemma measurable_planarSample (t : Harmonic.Time) :
    Measurable (fun p : Harmonic.Path (Harmonic.Ambient 2) ↦ planarCoordinates (p t)) :=
  measurable_planarCoordinates.comp (ContinuousMap.measurable_eval t)

/-- Evaluating the actual planar Wiener law yields independent Gaussian
coordinates with the given starting point and the elapsed time as variance. -/
theorem euclideanWiener_planarSample (pole : Harmonic.Ambient 2) (t : Harmonic.Time) :
    (Harmonic.euclideanWiener 2 pole).map (fun p ↦ planarCoordinates (p t)) =
      (gaussianReal (pole.ofLp 0) t).prod (gaussianReal (pole.ofLp 1) t) := by
  let sample : Harmonic.ScalarPaths 2 → Fin 2 → ℝ :=
    fun paths i ↦ pole.ofLp i + paths i t
  have hsample : Measurable sample := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
  rw [Harmonic.euclideanWiener_eq_map, Measure.map_map (measurable_planarSample t)
    (Harmonic.measurable_assemblePaths pole), Harmonic.coordinateWiener_eq_pi]
  change (Measure.pi (fun _ : Fin 2 ↦ Harmonic.wienerMeasure)).map
    (MeasurableEquiv.finTwoArrow ∘ sample) = _
  rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable hsample]
  change ((Measure.pi (fun _ : Fin 2 ↦ Harmonic.wienerMeasure)).map
    (fun paths i ↦ pole.ofLp i + paths i t)).map MeasurableEquiv.finTwoArrow = _
  rw [Measure.pi_map_pi (f := fun (i : Fin 2) (p : Harmonic.Path ℝ) ↦ pole.ofLp i + p t)
    (fun _ ↦ (measurable_const.add (ContinuousMap.measurable_eval t)).aemeasurable)]
  have hGauss (i : Fin 2) :
      Harmonic.wienerMeasure.map (fun p ↦ pole.ofLp i + p t) = gaussianReal (pole.ofLp i) t := by
    rw [show (fun p : Harmonic.Path ℝ ↦ pole.ofLp i + p t) =
      (fun x : ℝ ↦ pole.ofLp i + x) ∘ (fun p : Harmonic.Path ℝ ↦ p t) by rfl,
      ← Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval t),
      (Harmonic.isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq,
      gaussianReal_map_const_add, zero_add]
  simp_rw [hGauss]
  exact (measurePreserving_piFinTwo (fun i : Fin 2 ↦ gaussianReal (pole.ofLp i) t)).map_eq

/-- The radial marginal of planar Wiener measure at any positive time. -/
theorem euclideanWiener_radialSample (pole : Harmonic.Ambient 2) {t : Harmonic.Time}
    (ht : 0 < t) :
    (Harmonic.euclideanWiener 2 pole).map (fun p ↦ planarRadius (planarCoordinates (p t))) =
      volume.withDensity
        (fun s ↦ ENNReal.ofReal (radialGaussianPDF (planarRadius (planarCoordinates pole)) t s)) := by
  change (Harmonic.euclideanWiener 2 pole).map
    (planarRadius ∘ fun p ↦ planarCoordinates (p t)) = _
  rw [← Measure.map_map continuous_planarRadius.measurable (measurable_planarSample t),
    euclideanWiener_planarSample]
  simpa only [planarCoordinates] using
    planarGaussian_map_planarRadius (planarCoordinates pole) ht

/-- A translated centered Wiener observation has the same radial density
as the Wiener law started at the translating point. -/
private lemma euclideanWiener_shiftedRadialSample (c : Harmonic.Ambient 2)
    {t : Harmonic.Time} (ht : 0 < t) :
    (Harmonic.euclideanWiener 2 0).map
        (fun p ↦ planarRadius (planarCoordinates (c + p t))) =
      volume.withDensity
        (fun s ↦ ENNReal.ofReal (radialGaussianPDF (planarRadius (planarCoordinates c)) t s)) := by
  let addC := Prod.map (fun x : ℝ ↦ c.ofLp 0 + x) (fun y : ℝ ↦ c.ofLp 1 + y)
  have hm : Measurable addC := by unfold addC; fun_prop
  change (Harmonic.euclideanWiener 2 0).map
    (planarRadius ∘ addC ∘ fun p ↦ planarCoordinates (p t)) = _
  rw [← Measure.map_map continuous_planarRadius.measurable
    (hm.comp (measurable_planarSample t)), ← Measure.map_map hm (measurable_planarSample t),
    euclideanWiener_planarSample]
  unfold addC
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  simp only [PiLp.zero_apply, gaussianReal_map_const_add, zero_add]
  simpa only [planarCoordinates] using
    planarGaussian_map_planarRadius (planarCoordinates c) ht

private lemma euclideanWiener_transitionIntegral {S : Type*} [MeasurableSpace S]
    (pole : Harmonic.Ambient 2) (u t : Harmonic.Time)
    {observe : Harmonic.Ambient 2 → S} (hObserve : Measurable observe)
    {G : Harmonic.Path (Harmonic.Ambient 2) × S → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (Harmonic.stoppedPast u p, observe (p (u + t)))
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, (∫⁻ v, G (Harmonic.stoppedPast u p, observe (p u + v t)) ∂
        Harmonic.euclideanWiener 2 0) ∂Harmonic.euclideanWiener 2 pole := by
  let μ := Harmonic.euclideanWiener 2 pole
  let P := Harmonic.Path (Harmonic.Ambient 2)
  let F : P × P → ℝ≥0∞ :=
    fun p ↦ G (p.1, observe (p.1 u + p.2 t))
  have hu : Measurable (Harmonic.stoppedPast u : P → P) :=
    (Harmonic.measurable_stoppedPast u).mono
      ((Harmonic.pathEvaluationFiltration (E := Harmonic.Ambient 2)).le u) le_rfl
  have hfuture : Measurable (Harmonic.futurePath u : P → P) :=
    Harmonic.measurable_futurePath_stopped measurable_const
  have hF : Measurable F := by
    refine hG.comp (measurable_fst.prodMk (hObserve.comp ?_))
    exact ((ContinuousMap.measurable_eval u).comp measurable_fst).add
      ((ContinuousMap.measurable_eval t).comp measurable_snd)
  have hmap := (Harmonic.indepFun_stoppedPast_futurePath_euclideanWiener pole u)
    |>.map_prod_eq_prod_map_map hu.aemeasurable hfuture.aemeasurable
  change μ.map (fun p ↦ (Harmonic.stoppedPast u p, Harmonic.futurePath u p)) = _ at hmap
  rw [Harmonic.map_futurePath_euclideanWiener] at hmap
  have hM : Measurable (fun p : P ↦ ∫⁻ v, F (p, v) ∂Harmonic.euclideanWiener 2 0) :=
    hF.lintegral_prod_right'
  calc
    _ = ∫⁻ p, F (Harmonic.stoppedPast u p, Harmonic.futurePath u p) ∂μ := by
      refine lintegral_congr fun p ↦ ?_
      have hs : Harmonic.stoppedPast u p u + Harmonic.futurePath u p t = p (u + t) := by
        simp only [Harmonic.stoppedPast_apply, min_self, Harmonic.futurePath_apply]
        abel
      simp only [F, hs]
    _ = ∫⁻ p, F p ∂(μ.map (fun p ↦ (Harmonic.stoppedPast u p, Harmonic.futurePath u p))) :=
      (lintegral_map hF (hu.prodMk hfuture)).symm
    _ = ∫⁻ p, ∫⁻ v, F (p, v) ∂Harmonic.euclideanWiener 2 0 ∂(μ.map (Harmonic.stoppedPast u)) := by
      rw [hmap, lintegral_prod _ hF.aemeasurable]
    _ = ∫⁻ p, ∫⁻ v, F (Harmonic.stoppedPast u p, v) ∂Harmonic.euclideanWiener 2 0 ∂μ :=
      lintegral_map hM hu
    _ = _ := by
      refine lintegral_congr fun p ↦ ?_
      change (∫⁻ v, G (Harmonic.stoppedPast u p, observe
        (Harmonic.stoppedPast u p u + v t)) ∂Harmonic.euclideanWiener 2 0) = _
      simp_rw [Harmonic.stoppedPast_apply, min_self]

/-- The deterministic-time radial transition for actual planar Brownian
motion. The nonnegative test can observe the entire stopped planar history
and the radius at the subsequent time. The conditional density depends on
that history only through the current radius. -/
theorem euclideanWiener_radialTransition (pole : Harmonic.Ambient 2) (u : Harmonic.Time)
    {t : Harmonic.Time} (ht : 0 < t)
    {G : Harmonic.Path (Harmonic.Ambient 2) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (Harmonic.stoppedPast u p, planarRadius (planarCoordinates (p (u + t))))
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, (∫⁻ s : ℝ, ENNReal.ofReal
          (radialGaussianPDF (planarRadius (planarCoordinates (p u))) t s) *
          G (Harmonic.stoppedPast u p, s)) ∂Harmonic.euclideanWiener 2 pole := by
  let P := Harmonic.Path (Harmonic.Ambient 2)
  rw [euclideanWiener_transitionIntegral pole u t
    (observe := fun x ↦ planarRadius (planarCoordinates x))
    (continuous_planarRadius.measurable.comp measurable_planarCoordinates) hG]
  refine lintegral_congr fun p ↦ ?_
  let R : P → ℝ := fun v ↦ planarRadius (planarCoordinates (p u + v t))
  have hR : Measurable R := continuous_planarRadius.measurable.comp
    (measurable_planarCoordinates.comp (measurable_const.add (ContinuousMap.measurable_eval t)))
  have hG' : Measurable (fun s ↦ G (Harmonic.stoppedPast u p, s)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ v, G (Harmonic.stoppedPast u p, R v) ∂Harmonic.euclideanWiener 2 0) = _
  rw [← lintegral_map hG' hR]
  change (∫⁻ s, G (Harmonic.stoppedPast u p, s) ∂
    ((Harmonic.euclideanWiener 2 0).map
      (fun v ↦ planarRadius (planarCoordinates (p u + v t))))) = _
  rw [euclideanWiener_shiftedRadialSample (p u) ht]
  exact lintegral_withDensity_eq_lintegral_mul volume
    (((measurable_radialGaussianPDF t).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
    hG'

/-- Deterministic-time scalar Gaussian transition of a Euclidean
coordinate, against an arbitrary measurable test of the stopped history. -/
theorem euclideanWiener_coordinate_transition (pole : Harmonic.Ambient 2) (u : Harmonic.Time)
    {t : Harmonic.Time} (ht : 0 < t) (i : Fin 2)
    {G : Harmonic.Path (Harmonic.Ambient 2) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (Harmonic.stoppedPast u p, (p (u + t)).ofLp i) ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, (∫⁻ s : ℝ, gaussianPDF ((p u).ofLp i) t s *
        G (Harmonic.stoppedPast u p, s)) ∂Harmonic.euclideanWiener 2 pole := by
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  rw [euclideanWiener_transitionIntegral pole u t hm hG]
  refine lintegral_congr fun p ↦ ?_
  have hR : Measurable (fun v : Harmonic.Path (Harmonic.Ambient 2) ↦
      (p u).ofLp i + (v t).ofLp i) := measurable_const.add
      (hm.comp (ContinuousMap.measurable_eval t))
  have hG' : Measurable (fun s ↦ G (Harmonic.stoppedPast u p, s)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  simp only [PiLp.add_apply]
  rw [← lintegral_map hG' hR]
  change (∫⁻ s, G (Harmonic.stoppedPast u p, s) ∂
    ((Harmonic.euclideanWiener 2 0).map
      ((fun x : ℝ ↦ (p u).ofLp i + x) ∘ (fun v ↦ (v t).ofLp i)))) = _
  have hSample : Measurable (fun v : Harmonic.Path (Harmonic.Ambient 2) ↦ (v t).ofLp i) :=
    hm.comp (ContinuousMap.measurable_eval t)
  rw [← Measure.map_map (by fun_prop) hSample,
    (Harmonic.euclideanWiener_coordinate_hasLaw (0 : Harmonic.Ambient 2) t i).map_eq,
    gaussianReal_map_const_add, PiLp.zero_apply, zero_add, gaussianReal_of_var_ne_zero _ ht.ne']
  exact lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hG'

private theorem central_phi_sq {z x : ℝ} (hz : 0 < z) :
    1 - (2 * Real.sqrt z * Real.sin (x / 2)) ^ 2 / (4 * z) =
      Real.cos (x / 2) ^ 2 := by
  rw [mul_pow]
  field_simp
  nlinarith [Real.sq_sqrt hz.le, Real.sin_sq_add_cos_sq (x / 2)]

private theorem central_phi_right {z : ℝ} (hz : 0 < z) :
    2 * Real.sqrt z * Real.sin (Real.pi / 4) = Real.sqrt (2 * z) := by
  rw [Real.sin_pi_div_four]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  nlinarith [Real.sq_sqrt hz.le, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * z)]

/-- The sine substitution on the central half-angle avoids the endpoint singularity. -/
theorem angular_central_substitution {z : ℝ} (hz : 0 < z) :
    Real.sqrt z * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (z * (Real.cos θ - 1))) =
    ∫ u in (0 : ℝ)..Real.sqrt (2 * z),
      Real.exp (-u ^ 2 / 2) / Real.sqrt (1 - u ^ 2 / (4 * z)) := by
  let φ : ℝ → ℝ := fun θ => 2 * Real.sqrt z * Real.sin (θ / 2)
  let φ' : ℝ → ℝ := fun θ => Real.sqrt z * Real.cos (θ / 2)
  let g : ℝ → ℝ := fun u =>
    Real.exp (-u ^ 2 / 2) / Real.sqrt (1 - u ^ 2 / (4 * z))
  have hφ' : Continuous φ' := by
    dsimp [φ']
    fun_prop
  have hφderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt φ (φ' x) x := by
    intro x hx
    have hd := ((Real.hasDerivAt_sin (x / 2)).comp x
      ((hasDerivAt_id x).div_const 2)).const_mul (2 * Real.sqrt z)
    convert hd using 1
    · ext y
      simp [φ, div_eq_mul_inv]
    · simp only [φ', div_eq_mul_inv]
      ring
  have hden : ∀ u ∈ φ '' Set.uIcc (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 - u ^ 2 / (4 * z)) ≠ 0 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by
      nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    rw [central_phi_sq hz, Real.sqrt_sq_eq_abs, abs_of_pos hc]
    exact hc.ne'
  have hg : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact hden
  have hcv := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := φ) (f' := φ') (g := g)
    hφderiv hφ'.continuousOn hg
  have hpoint : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      (g ∘ φ) x * φ' x =
        Real.sqrt z * Real.exp (z * (Real.cos x - 1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by
      nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    have hsq := central_phi_sq (x := x) hz
    have hroot : Real.sqrt (1 - φ x ^ 2 / (4 * z)) = Real.cos (x / 2) := by
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hc]
    have hexp : -φ x ^ 2 / 2 = z * (Real.cos x - 1) := by
      dsimp [φ]
      rw [mul_pow]
      have hdouble : 2 * (x / 2) = x := by ring
      have hcos : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
        have hcos2 := Real.cos_two_mul (x / 2)
        rw [hdouble] at hcos2
        nlinarith [hcos2, Real.sin_sq_add_cos_sq (x / 2)]
      nlinarith [Real.sq_sqrt hz.le, hcos,
        Real.sin_sq_add_cos_sq (x / 2)]
    dsimp [Function.comp, g, φ']
    rw [hroot, hexp]
    field_simp
  calc
    Real.sqrt z * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (z * (Real.cos θ - 1))) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), (g ∘ φ) x * φ' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          exact (hpoint x hx).symm
    _ = ∫ u in φ 0..φ (Real.pi / 2), g u := hcv
    _ = ∫ u in (0 : ℝ)..Real.sqrt (2 * z),
        Real.exp (-u ^ 2 / 2) / Real.sqrt (1 - u ^ 2 / (4 * z)) := by
      rw [show φ 0 = 0 by simp [φ], show φ (Real.pi / 2) = Real.sqrt (2 * z) by
        dsimp [φ]
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring1]
        exact central_phi_right hz]

private def halfGaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

@[fun_prop]
private lemma continuous_halfGaussian : Continuous halfGaussian := by
  unfold halfGaussian
  fun_prop

private lemma halfGaussian_zero_moment :
    (∫ x in Ioi (0 : ℝ), halfGaussian x) = √(Real.pi / (1 / 2)) / 2 := by
  simpa only [halfGaussian,
    show ∀ x : ℝ, -(1 / 2) * x ^ 2 = -(x ^ 2) / 2 by intro x; ring1] using
    integral_gaussian_Ioi (1 / 2)

private lemma halfGaussian_second_moment :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * halfGaussian x) = ∫ x in Ioi (0 : ℝ), halfGaussian x := by
  have h₀ := integral_exp_neg_mul_rpow (p := 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have h₂ := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_two, show ∀ x : ℝ, -(1 / 2) * x ^ 2 = -(x ^ 2) / 2 by intro x; ring1] at h₀ h₂
  change (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(x ^ 2) / 2)) =
    ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2) / 2)
  rw [h₀, h₂]
  rw [show (2 + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    show -(2 + 1) / 2 = -(1 / 2 : ℝ) + -1 by norm_num,
    Real.rpow_add (by norm_num : 0 < (1 / 2 : ℝ)), Real.rpow_neg_one]
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring1]
  ring1

private lemma integrable_halfGaussian : Integrable halfGaussian := by
  change Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2))
  simpa only [halfGaussian,
    show ∀ x : ℝ, -(1 / 2) * x ^ 2 = -(x ^ 2) / 2 by intro x; ring1] using
    integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)

private lemma integrable_halfGaussian_second : Integrable (fun x : ℝ ↦ x ^ 2 * halfGaussian x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := 2) (by norm_num) (by norm_num)
  simpa only [halfGaussian, Real.rpow_two,
    show ∀ x : ℝ, -(1 / 2) * x ^ 2 = -(x ^ 2) / 2 by intro x; ring1] using h

private lemma centralIntegral_le {z : ℝ} (hz : 0 < z) :
    (∫ u in 0..√(2 * z), halfGaussian u / √(1 - u ^ 2 / (4 * z))) ≤
      √(Real.pi / (1 / 2)) / 2 * (1 + 1 / (4 * z)) := by
  let b := √(2 * z)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq (u : ℝ) (hu : u ∈ Icc 0 b) : u ^ 2 ≤ 2 * z := by
    have h : u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
    exact h.trans_eq (Real.sq_sqrt (by positivity))
  have hfrac (u : ℝ) (hu : u ∈ Icc 0 b) : u ^ 2 / (4 * z) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hsq u hu]
  have hf : IntervalIntegrable (fun u ↦ halfGaussian u / √(1 - u ^ 2 / (4 * z))) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    refine continuous_halfGaussian.continuousOn.div (by fun_prop) (fun u hu ↦ ?_)
    exact (Real.sqrt_pos.mpr (by linarith [hfrac u hu])).ne'
  have hg₁ : Integrable (fun u : ℝ ↦ (1 / (4 * z)) * (u ^ 2 * halfGaussian u)) :=
    integrable_halfGaussian_second.const_mul _
  have hg₂ : Integrable (fun u : ℝ ↦ halfGaussian u * (1 + u ^ 2 / (4 * z))) := by
    have heq (u : ℝ) : halfGaussian u * (1 + u ^ 2 / (4 * z)) =
        halfGaussian u + (1 / (4 * z)) * (u ^ 2 * halfGaussian u) := by ring1
    simp_rw [heq]
    exact integrable_halfGaussian.add hg₁
  calc
    _ ≤ ∫ u in 0..b, halfGaussian u * (1 + u ^ 2 / (4 * z)) := by
      apply intervalIntegral.integral_mono_on hb hf hg₂.intervalIntegrable
      intro u hu
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (angular_jacobian (by positivity) (hfrac u hu))
        (Real.exp_pos _).le
    _ ≤ ∫ u in Ioi (0 : ℝ), halfGaussian u * (1 + u ^ 2 / (4 * z)) := by
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_mono_set hg₂.integrableOn (ae_of_all _ fun u ↦ by
        exact mul_nonneg (Real.exp_pos _).le (by positivity))
        (ae_of_all _ fun u hu ↦ hu.1)
    _ = _ := by
      simp_rw [show ∀ u : ℝ, halfGaussian u * (1 + u ^ 2 / (4 * z)) =
        halfGaussian u + (1 / (4 * z)) * (u ^ 2 * halfGaussian u) by intro u; ring1]
      rw [integral_add integrable_halfGaussian.integrableOn hg₁.integrableOn, integral_const_mul,
        halfGaussian_second_moment, halfGaussian_zero_moment]
      ring1

private lemma radialAngularIntegral_halves (z : ℝ) :
    radialAngularIntegral z =
      2 * ((∫ θ in 0..(Real.pi / 2), Real.exp (z * (Real.cos θ - 1))) +
        (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * (Real.cos θ - 1)))) := by
  let f : ℝ → ℝ := fun θ ↦ Real.exp (z * (Real.cos θ - 1))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsym : (∫ θ in -Real.pi..0, f θ) = ∫ θ in 0..Real.pi, f θ := by
    rw [show (0 : ℝ) = -0 by simp, ← intervalIntegral.integral_comp_neg]
    simp [f]
  rw [radialAngularIntegral, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₁]
  change (∫ θ in -Real.pi..Real.pi, f θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Real.pi) 0) (hf.intervalIntegrable 0 Real.pi),
    hsym, ← two_mul, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (Real.pi / 2)) (hf.intervalIntegrable (Real.pi / 2) Real.pi)]

private lemma radialAngularTail_le {z : ℝ} (hz : 0 < z) :
    (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (z * (Real.cos θ - 1))) ≤
      (Real.pi / 2) * Real.exp (-z) := by
  have hπ := Real.pi_pos
  calc
    _ ≤ ∫ _θ in (Real.pi / 2)..Real.pi, Real.exp (-z) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · intro θ hθ
        apply Real.exp_le_exp.mpr
        have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
          hθ.1 (by linarith [hθ.2])
        nlinarith
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring1

private lemma radialAngularFactor_le_of_centralIdentity {z : ℝ} (hz : 1 ≤ z)
    (hsub : (∫ θ in 0..(Real.pi / 2), Real.exp (z * (Real.cos θ - 1))) =
      (1 / √z) * ∫ u in 0..√(2 * z), Real.exp (-(u ^ 2) / 2) / √(1 - u ^ 2 / (4 * z))) :
    radialAngularFactor z ≤ Real.exp (7 / z) := by
  have hz' : 0 < z := by linarith
  have hp := Real.pi_pos
  let c := √(z / (2 * Real.pi))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hs : 0 < √z := Real.sqrt_pos.mpr hz'
  have hNorm : c * √(Real.pi / (1 / 2)) = √z := by
    unfold c
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hcentr : (c * 2) * ((1 / √z) * (√(Real.pi / (1 / 2)) / 2 * (1 + 1 / (4*z)))) =
      1 + 1/(4*z) := by
    calc
      _ = (c * √(Real.pi / (1 / 2))) * (1 / √z) * (1 + 1 / (4*z)) := by ring1
      _ = _ := by rw [hNorm, mul_one_div_cancel (by positivity), one_mul]
  have htail : (c * 2) * (Real.pi / 2 * Real.exp (-z)) ≤
      √(2 * Real.pi * z) * Real.exp (-z) := by
    have hsc : c * Real.pi ≤ √(2 * Real.pi * z) := by
      have hsq1 : (c * Real.pi) ^ 2 = Real.pi * z / 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ z / (2 * Real.pi))]
        field_simp
      have hsq2 : (√(2 * Real.pi * z)) ^ 2 = 2 * Real.pi * z := Real.sq_sqrt (by positivity)
      have hsq : (c * Real.pi)^2 ≤ (√(2 * Real.pi * z))^2 := by rw [hsq1, hsq2]; nlinarith
      nlinarith [Real.sqrt_nonneg (2 * Real.pi * z)]
    calc
      _ = (c * Real.pi) * Real.exp (-z) := by ring1
      _ ≤ _ := mul_le_mul_of_nonneg_right hsc (Real.exp_pos _).le
  apply angular_factor hz
  rw [radialAngularFactor, radialAngularIntegral_halves, hsub]
  change c * (2 * _) ≤ _
  rw [← mul_assoc, mul_add]
  apply add_le_add
  · rw [← hcentr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact centralIntegral_le hz'
  · exact (mul_le_mul_of_nonneg_left (radialAngularTail_le hz') (by positivity)).trans htail

/-- On the mesh scale used for the annular comparison, the angular
factor costs at most one exponential correction per time step. -/
theorem radialAngularFactor_le_exp {z : ℝ} (hz : 1 ≤ z) :
    radialAngularFactor z ≤ Real.exp (7 / z) := by
  have hz' : 0 < z := by linarith
  apply radialAngularFactor_le_of_centralIdentity hz
  rw [one_div_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hz').ne', mul_comm]
  exact angular_central_substitution hz'

/-- The one-step likelihood bound on the annulus. -/
theorem radialGaussianPDF_annular_step {a b r s : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : 0 < t) (hmesh : (t : ℝ) ≤ a ^ 2) :
    radialGaussianPDF r t s ≤ gaussianPDFReal r t s *
      (√s / √r * Real.exp (7 * (t : ℝ) / a ^ 2)) := by
  have hr' : 0 < r := ha.trans_le hr.1
  have hs' : 0 < s := ha.trans_le hs.1
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hprod : a ^ 2 ≤ r * s := by
    rw [sq]
    exact mul_le_mul hr.1 hs.1 ha.le hr'.le
  have hz : 1 ≤ r * s / (t : ℝ) := (le_div_iff₀ ht').mpr (by simpa using hmesh.trans hprod)
  rw [radialGaussianPDF_eq_gaussianPDFReal_mul hr' hs' ht, Real.sqrt_div hs'.le]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (radialAngularFactor_le_exp hz).trans (Real.exp_le_exp.mpr ?_)
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod

/-- The one-step weighted comparison on an annulus. The square-root weight
is placed on the final state so that successive factors telescope. -/
theorem radialGaussianPDF_weighted_step {a b r s : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : 0 < t) (hmesh : (t : ℝ) ≤ a ^ 2) :
    radialGaussianPDF r t s * (1 / √s) ≤
      gaussianPDFReal r t s * (1 / √r) * Real.exp (7 * (t : ℝ) / a ^ 2) := by
  have hr' : 0 < r := ha.trans_le hr.1
  have hs' : 0 < s := ha.trans_le hs.1
  calc
    radialGaussianPDF r t s * (1 / √s) ≤
      (gaussianPDFReal r t s * (√s / √r * Real.exp (7 * (t : ℝ) / a ^ 2))) *
        (1 / √s) := mul_le_mul_of_nonneg_right (radialGaussianPDF_annular_step ha hr hs ht hmesh)
          (by positivity)
    _ = _ := by field_simp

private lemma radialGaussianPDF_annular_sup_of_step {a b r s : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (hstep : radialGaussianPDF r t s ≤ gaussianPDFReal r t s *
      (√s / √r * Real.exp (7 * (t : ℝ) / a ^ 2))) :
    radialGaussianPDF r t s ≤ (√(b / a) * Real.exp (7 * (t : ℝ) / a ^ 2)) *
      gaussianPDFReal r t s := by
  have hr' : 0 < r := ha.trans_le hr.1
  have hb' : 0 < b := hr'.trans_le hr.2
  rw [Real.sqrt_div hb'.le, mul_comm _ (gaussianPDFReal r t s)]
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _))
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact div_le_div₀ (Real.sqrt_nonneg b) (Real.sqrt_le_sqrt hs.2)
    (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hr.1)

/-- On a one-step observation, the annular restriction of the true
radial Brownian law is dominated by the scalar Gaussian comparison. -/
theorem euclideanWiener_annularRadialSample_le
    (pole : Harmonic.Ambient 2) {a b : ℝ} {t : Harmonic.Time} (ht : 0 < t) (ha : 0 < a)
    (hr : planarRadius (planarCoordinates pole) ∈ Icc a b)
    (hmesh : (t : ℝ) ≤ a ^ 2) :
    ((Harmonic.euclideanWiener 2 pole).map
      (fun p ↦ planarRadius (planarCoordinates (p t)))).restrict (Icc a b) ≤
      ENNReal.ofReal (√(b / a) * Real.exp (7 * (t : ℝ) / a ^ 2)) •
        (gaussianReal (planarRadius (planarCoordinates pole)) t).restrict (Icc a b) := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [euclideanWiener_radialSample pole ht, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter measurableSet_Icc), gaussianReal_apply _ ht.ne']
  rw [← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Icc)] with s hs
  rw [gaussianPDF_def]
  change _ ≤ ENNReal.ofReal (√(b / a) * Real.exp (7 * (t : ℝ) / a ^ 2)) *
    ENNReal.ofReal (gaussianPDFReal (planarRadius (planarCoordinates pole)) t s)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (radialGaussianPDF_annular_sup_of_step ha hr hs.2 (radialGaussianPDF_annular_step ha hr hs.2 ht hmesh))

/-- Observations from step zero through step `n`. -/
def observations {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (p : Ω) : Fin (n + 1) → ℝ :=
  fun i ↦ X i p

private lemma measurable_observations {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (observations X n) := Measurable.of_eval fun j ↦ hX j

private lemma measurable_fin_snoc (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using measurable_snd
  | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- Integrate the next observation with a scalar transition density. -/
def appendLIntegral {n : ℕ} (q : ℝ × ℝ → ℝ≥0∞) (F : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, q (x (Fin.last n), s) * F (Fin.snoc x s)

private lemma measurable_appendLIntegral {n : ℕ} {q : ℝ × ℝ → ℝ≥0∞} (hq : Measurable q)
    {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (appendLIntegral q F) := by
  have harg : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ (p.1 (Fin.last n), p.2)) :=
    ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
  have h : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
      q (p.1 (Fin.last n), p.2) * F (Fin.snoc p.1 p.2)) :=
    (hq.comp harg).mul (hF.comp (measurable_fin_snoc n))
  exact h.lintegral_prod_right'

def weightLast {n : ℕ} (w : ℝ → ℝ≥0∞) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (x : Fin (n + 1) → ℝ) : ℝ≥0∞ := F x * w (x (Fin.last n))

private lemma measurable_weightLast {n : ℕ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) : Measurable (weightLast w F) :=
  hF.mul (hw.comp (measurable_pi_apply (Fin.last n)))

private lemma appendLIntegral_support {n : ℕ} {K : Set ℝ} {q : ℝ × ℝ → ℝ≥0∞}
    {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : ∀ z, (¬∀ i, z i ∈ K) → F z = 0)
    (x : Fin (n + 1) → ℝ) (hx : ¬∀ i, x i ∈ K) : appendLIntegral q F x = 0 := by
  unfold appendLIntegral
  trans ∫⁻ _s : ℝ, 0
  · refine lintegral_congr fun s ↦ ?_
    rw [hF _ (fun h ↦ hx (fun i ↦ by simpa only [Fin.snoc_castSucc] using h i.castSucc)), mul_zero]
  · exact lintegral_zero

private lemma appendLIntegral_weightLast_le {n : ℕ} {K : Set ℝ}
    {q g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {w : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hstep : ∀ x ∈ K, ∀ s ∈ K, q (x, s) * w s ≤ c * w x * g (x, s))
    {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hSupp : ∀ z, (¬∀ i, z i ∈ K) → F z = 0)
    (x : Fin (n + 1) → ℝ) :
    appendLIntegral q (weightLast w F) x ≤ c * weightLast w (appendLIntegral g F) x := by
  have hMeas : Measurable (fun s ↦ g (x (Fin.last n), s) * F (Fin.snoc x s)) :=
    (hg.comp (measurable_const.prodMk measurable_id)).mul
      ((hF.comp (measurable_fin_snoc n)).comp (measurable_const.prodMk measurable_id))
  let J : ℝ≥0∞ := ∫⁻ s, g (x (Fin.last n), s) * F (Fin.snoc x s)
  change _ ≤ c * (J * w (x (Fin.last n)))
  rw [mul_comm J, ← mul_assoc]
  unfold J
  rw [← lintegral_const_mul _ hMeas]
  unfold appendLIntegral weightLast
  apply lintegral_mono
  intro s
  simp only [Fin.snoc_last]
  by_cases hs : ∀ i, Fin.snoc (α := fun _ ↦ ℝ) x s i ∈ K
  · have hx : x (Fin.last n) ∈ K := by
      simpa only [Fin.snoc_castSucc] using hs (Fin.last n).castSucc
    have hy : s ∈ K := by simpa only [Fin.snoc_last] using hs (Fin.last (n + 1))
    calc
      _ = (q (x (Fin.last n), s) * w s) * F (Fin.snoc x s) := by ac_rfl
      _ ≤ (c * w (x (Fin.last n)) * g (x (Fin.last n), s)) * F (Fin.snoc x s) :=
        mul_le_mul_of_nonneg_right (hstep _ hx _ hy) zero_le
      _ = _ := by ac_rfl
  · simp only [hSupp _ hs, zero_mul, mul_zero, le_refl]

/-- Iterate a weighted comparison along a finite observation chain. The
hypotheses give the observable recurrences under the two actual laws. -/
theorem weighted_finite_observations_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {r : ℝ} (hX₀ : ∀ᵐ p ∂μ, X 0 p = r) (hY₀ : ∀ᵐ p ∂ν, Y 0 p = r)
    {q g : ℕ → ℝ × ℝ → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (hμ : ∀ n {F : (Fin (n + 2) → ℝ) → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F (observations X (n + 1) p) ∂μ) =
        ∫⁻ p, appendLIntegral (q n) F (observations X n p) ∂μ)
    (hν : ∀ n {F : (Fin (n + 2) → ℝ) → ℝ≥0∞}, Measurable F →
      (∫⁻ p, F (observations Y (n + 1) p) ∂ν) =
        ∫⁻ p, appendLIntegral (g n) F (observations Y n p) ∂ν)
    {K : Set ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w) (c : ℕ → ℝ≥0∞)
    (hstep : ∀ n x, x ∈ K → ∀ s ∈ K, q n (x, s) * w s ≤ c n * w x * g n (x, s))
    (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hSupp : ∀ z, (¬∀ i, z i ∈ K) → F z = 0) :
    (∫⁻ p, weightLast w F (observations X n p) ∂μ) ≤
      (∏ j ∈ Finset.range n, c j) * w r * ∫⁻ p, F (observations Y n p) ∂ν := by
  induction n with
  | zero =>
    have hObsX : ∀ᵐ p ∂μ, observations X 0 p = fun _ ↦ r := hX₀.mono fun p hp ↦ by
      funext i
      fin_cases i
      exact hp
    have hObsY : ∀ᵐ p ∂ν, observations Y 0 p = fun _ ↦ r := hY₀.mono fun p hp ↦ by
      funext i
      fin_cases i
      exact hp
    rw [lintegral_congr_ae (hObsX.mono fun p hp ↦ congrArg (weightLast w F) hp),
      lintegral_congr_ae (hObsY.mono fun p hp ↦ congrArg F hp)]
    simp [weightLast, mul_comm]
  | succ n ih =>
    let H := appendLIntegral (g n) F
    have hH : Measurable H := measurable_appendLIntegral (hg n) hF
    have hWH : Measurable (fun p ↦ weightLast w H (observations X n p)) :=
      (measurable_weightLast hw hH).comp (measurable_observations hX n)
    rw [hμ n (measurable_weightLast hw hF), hν n hF]
    calc
      _ ≤ ∫⁻ p, c n * weightLast w H (observations X n p) ∂μ := by
        exact lintegral_mono fun p ↦ appendLIntegral_weightLast_le (hg n)
          (hstep n) hF hSupp (observations X n p)
      _ = c n * ∫⁻ p, weightLast w H (observations X n p) ∂μ :=
        lintegral_const_mul _ hWH
      _ ≤ c n * ((∏ j ∈ Finset.range n, c j) * w r * ∫⁻ p, H (observations Y n p) ∂ν) := by
        exact mul_le_mul_of_nonneg_left (ih H hH (appendLIntegral_support hSupp)) zero_le
      _ = _ := by rw [Finset.prod_range_succ]; ac_rfl

private lemma euclideanWiener_finiteObservation_step
    (pole : Harmonic.Ambient 2) {times : ℕ → Harmonic.Time} (htimes : StrictMono times)
    {observe : Harmonic.Ambient 2 → ℝ} (hObserve : Measurable observe)
    {k : Harmonic.Time → ℝ × ℝ → ℝ≥0∞}
    (hTrans : ∀ (u t : Harmonic.Time), 0 < t →
      ∀ {G : Harmonic.Path (Harmonic.Ambient 2) × ℝ → ℝ≥0∞}, Measurable G →
      (∫⁻ p, G (Harmonic.stoppedPast u p, observe (p (u + t)))
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, (∫⁻ s : ℝ, k t (observe (p u), s) * G (Harmonic.stoppedPast u p, s))
        ∂Harmonic.euclideanWiener 2 pole)
    (n : ℕ) {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (observations (fun j p ↦ observe (p (times j))) (n + 1) p)
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, appendLIntegral (k (times (n + 1) - times n)) F
        (observations (fun j p ↦ observe (p (times j))) n p)
        ∂Harmonic.euclideanWiener 2 pole := by
  let P := Harmonic.Path (Harmonic.Ambient 2)
  let u := times n
  let t := times (n + 1) - u
  let X : ℕ → P → ℝ := fun j p ↦ observe (p (times j))
  let G : P × ℝ → ℝ≥0∞ := fun p ↦ F (Fin.snoc (observations X n p.1) p.2)
  have htime : u < times (n+1) := htimes (Nat.lt_succ_self n)
  have ht : 0 < t := tsub_pos_of_lt htime
  have hsum : u + t = times (n+1) := add_tsub_cancel_of_le htime.le
  have hObs : Measurable (observations X n) :=
    measurable_observations (fun j ↦ hObserve.comp (ContinuousMap.measurable_eval (times j))) n
  have hArg : Measurable (fun p : P × ℝ ↦ (observations X n p.1, p.2)) :=
    (hObs.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable G := hF.comp ((measurable_fin_snoc n).comp hArg)
  have hHistory (p : P) : observations X n (Harmonic.stoppedPast u p) = observations X n p := by
    funext i
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
    change observe ((Harmonic.stoppedPast u p) (times i)) = observe (p (times i))
    rw [Harmonic.stoppedPast_apply, min_eq_left (show times i ≤ u from htimes.monotone hi)]
  have hSnoc (p : P) : observations X (n + 1) p =
      Fin.snoc (observations X n (Harmonic.stoppedPast u p)) (observe (p (u + t))) := by
    rw [hHistory]
    funext i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, hsum]; rfl
    | cast j => simp only [Fin.snoc_castSucc]; rfl
  change (∫⁻ p, F (observations X (n + 1) p) ∂Harmonic.euclideanWiener 2 pole) = _
  simp_rw [hSnoc]
  change (∫⁻ p, G (Harmonic.stoppedPast u p, observe (p (u + t)))
      ∂Harmonic.euclideanWiener 2 pole) = _
  rw [hTrans u t ht hG]
  refine lintegral_congr fun p ↦ ?_
  change (∫⁻ s, k t (observe (p u), s) *
      F (Fin.snoc (observations X n (Harmonic.stoppedPast u p)) s)) =
    appendLIntegral (k t) F (observations X n p)
  rw [hHistory]
  rfl

/-- The true radial Brownian finite-observation law obeys the scalar radial
density recurrence on every strictly increasing deterministic time mesh. -/
theorem euclideanWiener_radialObservations_step
    (pole : Harmonic.Ambient 2) {times : ℕ → Harmonic.Time} (htimes : StrictMono times)
    (n : ℕ) {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (observations (fun j p ↦ planarRadius (planarCoordinates (p (times j)))) (n + 1) p)
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, appendLIntegral (fun x ↦ ENNReal.ofReal
          (radialGaussianPDF x.1 (times (n + 1) - times n) x.2)) F
        (observations (fun j p ↦ planarRadius (planarCoordinates (p (times j)))) n p)
        ∂Harmonic.euclideanWiener 2 pole := by
  exact euclideanWiener_finiteObservation_step pole htimes
    (observe := fun x ↦ planarRadius (planarCoordinates x))
    (continuous_planarRadius.measurable.comp measurable_planarCoordinates)
    (k := fun t x ↦ ENNReal.ofReal (radialGaussianPDF x.1 t x.2))
    (fun u _ ht _ hG ↦ euclideanWiener_radialTransition pole u ht hG)
    n hF

/-- The comparison coordinate has the scalar Gaussian recurrence on the
same finite observations. -/
theorem euclideanWiener_coordinateObservations_step
    (pole : Harmonic.Ambient 2) (i : Fin 2) {times : ℕ → Harmonic.Time}
    (htimes : StrictMono times) (n : ℕ)
    {F : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (observations (fun j p ↦ (p (times j)).ofLp i) (n + 1) p)
        ∂Harmonic.euclideanWiener 2 pole) =
      ∫⁻ p, appendLIntegral (fun x ↦ gaussianPDF x.1 (times (n + 1) - times n) x.2) F
        (observations (fun j p ↦ (p (times j)).ofLp i) n p)
        ∂Harmonic.euclideanWiener 2 pole := by
  exact euclideanWiener_finiteObservation_step pole htimes
    (observe := fun x ↦ x.ofLp i)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
    (k := fun t x ↦ gaussianPDF x.1 t x.2)
    (fun u _ ht _ hG ↦ euclideanWiener_coordinate_transition pole u ht i hG)
    n hF

/-- Reciprocal square-root endpoint weight for the annular comparison. -/
def radialEndpointWeight (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / Real.sqrt s)

private lemma measurable_radialEndpointWeight : Measurable radialEndpointWeight := by
  unfold radialEndpointWeight
  fun_prop

/-- The actual planar radial skeleton and the scalar Brownian comparison
are related by the exponential time cost and a single endpoint weight.
The test is supported on the annulus at every sampled time. -/
theorem euclideanWiener_weighted_radialObservations_le
    (pole compare : Harmonic.Ambient 2) (i : Fin 2)
    (hStart : compare.ofLp i = planarRadius (planarCoordinates pole))
    {times : ℕ → Harmonic.Time} (htimes : StrictMono times) (hzero : times 0 = 0)
    {a b : ℝ} (ha : 0 < a)
    (hmesh : ∀ j, ((times (j + 1) - times j : Harmonic.Time) : ℝ) ≤ a ^ 2)
    (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsupp : ∀ x, (¬∀ j, x j ∈ Icc a b) → F x = 0) :
    (∫⁻ p, weightLast radialEndpointWeight F
      (observations (fun j p ↦ planarRadius (planarCoordinates (p (times j)))) n p)
      ∂Harmonic.euclideanWiener 2 pole) ≤
      ENNReal.ofReal (Real.exp (7 * (times n : ℝ) / a ^ 2)) *
        radialEndpointWeight (planarRadius (planarCoordinates pole)) *
        ∫⁻ p, F (observations (fun j p ↦ (p (times j)).ofLp i) n p)
          ∂Harmonic.euclideanWiener 2 compare := by
  let δ (j : ℕ) := times (j + 1) - times j
  let c (j : ℕ) := ENNReal.ofReal (Real.exp (7 * (δ j : ℝ) / a ^ 2))
  have hc (m : ℕ) : (∏ j ∈ Finset.range m, c j) =
      ENNReal.ofReal (Real.exp (7 * (times m : ℝ) / a ^ 2)) := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      change ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (Real.exp _)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      dsimp only [δ]
      rw [NNReal.coe_sub (htimes.monotone (Nat.le_succ _))]
      ring
  have hq (j : ℕ) : Measurable
      (fun p : Harmonic.Path (Harmonic.Ambient 2) ↦ planarRadius (planarCoordinates (p (times j)))) :=
    continuous_planarRadius.measurable.comp
      (measurable_planarCoordinates.comp (ContinuousMap.measurable_eval _))
  have hX : ∀ᵐ p ∂Harmonic.euclideanWiener 2 pole,
      planarRadius (planarCoordinates (p (times 0))) = planarRadius (planarCoordinates pole) := by
    rw [hzero]
    exact (Harmonic.euclideanWiener_ae_start pole).mono
      (fun p hp ↦ congrArg (fun x ↦ planarRadius (planarCoordinates x)) hp)
  have hY : ∀ᵐ p ∂Harmonic.euclideanWiener 2 compare,
      (p (times 0)).ofLp i = planarRadius (planarCoordinates pole) := by
    rw [hzero, ← hStart]
    exact (Harmonic.euclideanWiener_ae_start compare).mono
      (fun p hp ↦ congrArg (fun x : Harmonic.Ambient 2 ↦ x.ofLp i) hp)
  have hg (j : ℕ) : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF p.1 (δ j) p.2) := by
    simp only [gaussianPDF_def, gaussianPDFReal]
    fun_prop
  have hstep (j : ℕ) (x : ℝ) (hx : x ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b) :
      ENNReal.ofReal (radialGaussianPDF x (δ j) s) * radialEndpointWeight s ≤
      c j * radialEndpointWeight x * gaussianPDF x (δ j) s := by
    have hj : 0 < δ j := tsub_pos_of_lt (htimes (Nat.lt_succ_self j))
    simp only [c, radialEndpointWeight, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (radialGaussianPDF_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ gaussianPDFReal x (δ j) s * (1 / Real.sqrt x) *
          Real.exp (7 * (δ j : ℝ) / a ^ 2) :=
        radialGaussianPDF_weighted_step ha hx hs hj (hmesh j)
      _ = _ := by ring
  have h := weighted_finite_observations_le
    (Harmonic.euclideanWiener 2 pole) (Harmonic.euclideanWiener 2 compare)
    (X := fun j p ↦ planarRadius (planarCoordinates (p (times j))))
    (Y := fun j p ↦ (p (times j)).ofLp i) hq hX hY
    (q := fun j p ↦ ENNReal.ofReal (radialGaussianPDF p.1 (δ j) p.2))
    (g := fun j p ↦ gaussianPDF p.1 (δ j) p.2) hg
    (fun j {_} h ↦ euclideanWiener_radialObservations_step pole htimes j h)
    (fun j {_} h ↦ euclideanWiener_coordinateObservations_step compare i htimes j h)
    measurable_radialEndpointWeight c hstep n F hF hsupp
  rwa [hc n] at h

/-- Finite-mesh domination for the actual radial and Gaussian Brownian
laws. Every observation, including the starting point, is in the annulus
on the support of the test. -/
theorem euclideanWiener_radialObservations_le
    (pole compare : Harmonic.Ambient 2) (i : Fin 2)
    (hStart : compare.ofLp i = planarRadius (planarCoordinates pole))
    {times : ℕ → Harmonic.Time} (htimes : StrictMono times) (hzero : times 0 = 0)
    {a b : ℝ} (ha : 0 < a) (hr : planarRadius (planarCoordinates pole) ∈ Icc a b)
    (hmesh : ∀ j, ((times (j + 1) - times j : Harmonic.Time) : ℝ) ≤ a ^ 2)
    (n : ℕ) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsupp : ∀ x, (¬∀ j, x j ∈ Icc a b) → F x = 0) :
    (∫⁻ p, F (observations (fun j p ↦ planarRadius (planarCoordinates (p (times j)))) n p)
        ∂Harmonic.euclideanWiener 2 pole) ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (times n : ℝ) / a ^ 2)) *
        ∫⁻ p, F (observations (fun j p ↦ (p (times j)).ofLp i) n p)
          ∂Harmonic.euclideanWiener 2 compare := by
  let r := planarRadius (planarCoordinates pole)
  let X : ℕ → Harmonic.Path (Harmonic.Ambient 2) → ℝ :=
    fun j p ↦ planarRadius (planarCoordinates (p (times j)))
  let Y : ℕ → Harmonic.Path (Harmonic.Ambient 2) → ℝ := fun j p ↦ (p (times j)).ofLp i
  let e := Real.exp (7 * (times n : ℝ) / a ^ 2)
  let μ := Harmonic.euclideanWiener 2 pole
  let ν := Harmonic.euclideanWiener 2 compare
  have hr' : 0 < r := ha.trans_le hr.1
  have hb : 0 < b := hr'.trans_le hr.2
  have hObs : Measurable (observations X n) := measurable_observations
    (fun _ ↦ continuous_planarRadius.measurable.comp
      (measurable_planarCoordinates.comp (ContinuousMap.measurable_eval _))) n
  have hWH : Measurable (fun p ↦ weightLast radialEndpointWeight F (observations X n p)) :=
    (measurable_weightLast measurable_radialEndpointWeight hF).comp hObs
  have hFle (x : Fin (n + 1) → ℝ) :
      F x ≤ ENNReal.ofReal (Real.sqrt b) * weightLast radialEndpointWeight F x := by
    by_cases hx : ∀ j, x j ∈ Icc a b
    · have hLast := hx (Fin.last n)
      have hPos : 0 < Real.sqrt (x (Fin.last n)) := Real.sqrt_pos.mpr (ha.trans_le hLast.1)
      have hweight : 1 ≤ ENNReal.ofReal (Real.sqrt b) * radialEndpointWeight (x (Fin.last n)) := by
        rw [radialEndpointWeight, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_one,
          mul_one_div]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hPos).mpr (by
          rw [one_mul]
          exact Real.sqrt_le_sqrt hLast.2))
      calc
        F x = 1 * F x := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (Real.sqrt b) * radialEndpointWeight (x (Fin.last n))) * F x :=
          mul_le_mul_of_nonneg_right hweight zero_le
        _ = _ := by unfold weightLast; ac_rfl
    · simp only [hsupp x hx, zero_le]
  have hFactor : ENNReal.ofReal (Real.sqrt b) * (ENNReal.ofReal e * radialEndpointWeight r) ≤
      ENNReal.ofReal (Real.sqrt (b / a) * e) := by
    rw [radialEndpointWeight, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.sqrt b / Real.sqrt r * e := by ring
      _ ≤ _ := by
        rw [Real.sqrt_div hb.le]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact div_le_div₀ (Real.sqrt_nonneg _) le_rfl (Real.sqrt_pos.mpr ha)
          (Real.sqrt_le_sqrt hr.1)
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.sqrt b) * weightLast radialEndpointWeight F (observations X n p)
        ∂μ := lintegral_mono fun p ↦ hFle (observations X n p)
    _ = ENNReal.ofReal (Real.sqrt b) * (∫⁻ p, weightLast radialEndpointWeight F
        (observations X n p) ∂μ) := lintegral_const_mul _ hWH
    _ ≤ ENNReal.ofReal (Real.sqrt b) *
        (ENNReal.ofReal e * radialEndpointWeight r * ∫⁻ p, F (observations Y n p) ∂ν) := by
      exact mul_le_mul_of_nonneg_left
        (euclideanWiener_weighted_radialObservations_le pole compare i hStart
          htimes hzero ha hmesh n F hF hsupp) zero_le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hFactor zero_le

/-- On a finite deterministic mesh of the required spacing, an arbitrary
Borel cylinder restricted to the annulus satisfies the paper's constant. -/
theorem euclideanWiener_radialCylinder_le
    (pole compare : Harmonic.Ambient 2) (i : Fin 2)
    (hStart : compare.ofLp i = planarRadius (planarCoordinates pole))
    {times : ℕ → Harmonic.Time} (htimes : StrictMono times) (hzero : times 0 = 0)
    {a b : ℝ} (ha : 0 < a) (hr : planarRadius (planarCoordinates pole) ∈ Icc a b)
    (hmesh : ∀ j, ((times (j + 1) - times j : Harmonic.Time) : ℝ) ≤ a ^ 2)
    (n : ℕ) {B : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) :
    Harmonic.euclideanWiener 2 pole
      {p | observations (fun j p ↦ planarRadius (planarCoordinates (p (times j)))) n p ∈ B ∧
        ∀ j : Fin (n + 1), planarRadius (planarCoordinates (p (times j))) ∈ Icc a b} ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (times n : ℝ) / a ^ 2)) *
        Harmonic.euclideanWiener 2 compare
          {p | observations (fun j p ↦ (p (times j)).ofLp i) n p ∈ B} := by
  let P := Harmonic.Path (Harmonic.Ambient 2)
  let X : ℕ → P → ℝ := fun j p ↦ planarRadius (planarCoordinates (p (times j)))
  let Y : ℕ → P → ℝ := fun j p ↦ (p (times j)).ofLp i
  let K : Set (Fin (n + 1) → ℝ) := {x | ∀ j, x j ∈ Icc a b}
  let D := B ∩ K
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := D.indicator 1
  have hK : MeasurableSet K := by
    have heq : K = ⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → ℝ ↦ x j) ⁻¹' Icc a b := by
      ext x
      simp [K]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) measurableSet_Icc
  have hD : MeasurableSet D := hB.inter hK
  have hF : Measurable F := measurable_const.indicator hD
  have hSupp (x : Fin (n + 1) → ℝ) (hx : ¬∀ j, x j ∈ Icc a b) : F x = 0 := by
    have hnot : x ∉ D := fun h ↦ hx h.2
    exact indicator_of_notMem hnot _
  have hInd (μ : Measure P) {read : P → Fin (n + 1) → ℝ} (hRead : Measurable read) :
      (∫⁻ p, F (read p) ∂μ) = μ (read ⁻¹' D) := by
    rw [← lintegral_indicator_one (hRead hD)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : read p ∈ D
    · rw [show F (read p) = 1 by exact indicator_of_mem hp _,
        indicator_of_mem (show p ∈ read ⁻¹' D from hp)]
      rfl
    · rw [show F (read p) = 0 by exact indicator_of_notMem hp _,
        indicator_of_notMem (show p ∉ read ⁻¹' D from hp)]
  have hX : Measurable (observations X n) := measurable_observations
    (fun _ ↦ continuous_planarRadius.measurable.comp
      (measurable_planarCoordinates.comp (ContinuousMap.measurable_eval _))) n
  have hY : Measurable (observations Y n) := measurable_observations (fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval (times j))) n
  have h := euclideanWiener_radialObservations_le pole compare i hStart htimes hzero ha hr hmesh
    n F hF hSupp
  change (∫⁻ p, F (observations X n p) ∂Harmonic.euclideanWiener 2 pole) ≤
    _ * ∫⁻ p, F (observations Y n p) ∂Harmonic.euclideanWiener 2 compare at h
  rw [hInd _ hX, hInd _ hY] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (measure_mono (preimage_mono (inter_subset_left : D ⊆ B))) zero_le)

section PathExtension

open Filter
open scoped Topology

variable {I E : Type*} [TopologicalSpace I] [FirstCountableTopology I]
  [SecondCountableTopology I] [LocallyCompactSpace I] [PseudoMetricSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Simultaneous evaluation at a finite subset of a dense sample sequence. -/
def pathSamples (d : ℕ → I) (J : Finset ℕ) (f : C(I, E)) (j : J) : E := f (d j)

omit [FirstCountableTopology I] [SecondCountableTopology I] [LocallyCompactSpace I] in
private lemma measurable_pathSamples (d : ℕ → I) (J : Finset ℕ) :
    Measurable (pathSamples (E := E) d J) :=
  Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval (d j)

private def sampledCylinders (d : ℕ → I) : Set (Set C(I, E)) :=
  {A | ∃ (J : Finset ℕ) (B : Set (J → E)), MeasurableSet B ∧ A = pathSamples d J ⁻¹' B}

omit [FirstCountableTopology I] [SecondCountableTopology I] [LocallyCompactSpace I]
  [BorelSpace E] in
private lemma lift_sampleCylinder (d : ℕ → I) {J L : Finset ℕ} (hJL : J ⊆ L)
    {B : Set (J → E)} (hB : MeasurableSet B) :
    ∃ D : Set (L → E), MeasurableSet D ∧ pathSamples d J ⁻¹' B = pathSamples d L ⁻¹' D := by
  let restriction : (L → E) → (J → E) := fun g j ↦ g ⟨j, hJL j.2⟩
  refine ⟨restriction ⁻¹' B, ?_, rfl⟩
  have hm : Measurable restriction := Measurable.of_eval
    (fun j : J ↦ measurable_pi_apply (⟨j, hJL j.2⟩ : L))
  exact hm hB

omit [FirstCountableTopology I] [SecondCountableTopology I] [LocallyCompactSpace I]
  [BorelSpace E] in
private lemma sampledCylinders_isSetRing (d : ℕ → I) :
    IsSetRing (sampledCylinders (E := E) d) where
  empty_mem := ⟨∅, ∅, MeasurableSet.empty, preimage_empty.symm⟩
  union_mem := by
    classical
    rintro _ _ ⟨J, B, hB, rfl⟩ ⟨K, D, hD, rfl⟩
    obtain ⟨B', hB', heB⟩ := lift_sampleCylinder d Finset.subset_union_left hB
    obtain ⟨D', hD', heD⟩ := lift_sampleCylinder d Finset.subset_union_right hD
    exact ⟨J ∪ K, B' ∪ D', hB'.union hD', by rw [heB, heD, preimage_union]⟩
  sdiff_mem := by
    classical
    rintro _ _ ⟨J, B, hB, rfl⟩ ⟨K, D, hD, rfl⟩
    obtain ⟨B', hB', heB⟩ := lift_sampleCylinder d Finset.subset_union_left hB
    obtain ⟨D', hD', heD⟩ := lift_sampleCylinder d Finset.subset_union_right hD
    exact ⟨J ∪ K, B' \ D', hB'.diff hD', by rw [heB, heD, preimage_sdiff]⟩

variable [SecondCountableTopology E]

private lemma sampledCylinders_generateFrom (d : ℕ → I) (hd : DenseRange d) :
    (inferInstance : MeasurableSpace C(I, E)) =
      MeasurableSpace.generateFrom (sampledCylinders (E := E) d) := by
  let m := MeasurableSpace.generateFrom (sampledCylinders (E := E) d)
  have hEvalD (j : ℕ) : Measurable[m] (fun f : C(I, E) ↦ f (d j)) := by
    intro B hB
    have hm : Measurable (fun g : ({j} : Finset ℕ) → E ↦ g ⟨j, Finset.mem_singleton_self j⟩) :=
      measurable_pi_apply _
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨{j}, _, hm hB, rfl⟩
  have hEval (t : I) : Measurable[m] (fun f : C(I, E) ↦ f t) := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hd t)
    choose k hk using hs
    refine measurable_of_tendsto_metrizable (fun n ↦ hEvalD (k n)) (tendsto_pi_nhds.mpr ?_)
    intro f
    simpa only [hk, Function.comp_def] using (f.continuous.continuousAt.tendsto.comp hlim)
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    exact iSup_le (fun t ↦ measurable_iff_comap_le.mp (hEval t))
  · apply MeasurableSpace.generateFrom_le
    rintro B ⟨J, D, hD, rfl⟩
    exact measurable_pathSamples d J hD

/-- Comparing the finite laws along a dense sequence suffices to compare the
laws on all Borel events of continuous paths. -/
theorem dominated_of_dense_path_evaluations (d : ℕ → I) (hd : DenseRange d)
    (μ ν : Measure C(I, E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (J : Finset ℕ) (B : Set (J → E)), MeasurableSet B →
      μ (pathSamples d J ⁻¹' B) ≤ ν (pathSamples d J ⁻¹' B)) : μ ≤ ν := by
  apply dominated_of_generating_ring μ ν (sampledCylinders_isSetRing d)
    ⟨∅, univ, MeasurableSet.univ, preimage_univ.symm⟩ (sampledCylinders_generateFrom d hd)
  rintro _ ⟨J, B, hB, rfl⟩
  exact h J B hB

/-- If the same bound holds at every finite group of annulus observations,
it holds when the path is restricted to staying in the closed set at all
times. The dense observations can be chosen to be any prescribed sequence. -/
theorem dominated_paths_staying_closed_of_dense_samples (d : ℕ → I) (hd : DenseRange d)
    (μ ν : Measure C(I, E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set E}
    (h : ∀ (J : Finset ℕ) (B : Set (J → E)), MeasurableSet B →
      μ (pathSamples d J ⁻¹' B ∩ {f | ∀ j : J, f (d j) ∈ K}) ≤
        ν (pathSamples d J ⁻¹' B)) :
    μ.restrict {f | ∀ t, f t ∈ K} ≤ ν := by
  apply dominated_of_dense_path_evaluations d hd
  intro J B hB
  rw [Measure.restrict_apply (measurable_pathSamples d J hB)]
  refine (measure_mono (fun f hf ↦ ?_)).trans (h J B hB)
  exact ⟨hf.1, fun j ↦ hf.2 (d j)⟩

end PathExtension

end

end ABG5
