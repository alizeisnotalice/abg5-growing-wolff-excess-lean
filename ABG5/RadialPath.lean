module

public import ABG5.RadialBrownian
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Radial annular domination on continuous paths

Finite rational observations in the time window embed into a common uniform
mesh. The mesh estimate then extends to all Borel events of continuous paths.
-/

@[expose] public section

namespace ABG5

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The compact observation window from time zero to `T`. -/
abbrev timeWindow (T : Harmonic.Time) := Icc (0 : Harmonic.Time) T

/-- The radius recorded over the compact observation window. -/
def radialWindow (T : Harmonic.Time) (p : Harmonic.Path (Harmonic.Ambient 2)) :
    C(timeWindow T, ℝ) :=
  ⟨fun t ↦ planarRadius (planarCoordinates (p t)),
    continuous_planarRadius.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).comp
        (p.continuous.comp continuous_subtype_val))⟩

/-- A scalar coordinate recorded over the same time window. -/
def coordinateWindow (i : Fin 2) (T : Harmonic.Time) (p : Harmonic.Path (Harmonic.Ambient 2)) :
    C(timeWindow T, ℝ) :=
  ⟨fun t ↦ (p t).ofLp i, (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
    (p.continuous.comp continuous_subtype_val)⟩

@[fun_prop]
theorem measurable_radialWindow (T : Harmonic.Time) : Measurable (radialWindow T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ continuous_planarRadius.measurable.comp
    (measurable_planarCoordinates.comp (ContinuousMap.measurable_eval (t : Harmonic.Time)))

@[fun_prop]
theorem measurable_coordinateWindow (i : Fin 2) (T : Harmonic.Time) :
    Measurable (coordinateWindow i T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval (t : Harmonic.Time))

private def rationalAt (k : ℕ) : ℚ := (Encodable.decode (α := ℚ) k).getD 0

private lemma rationalAt_surjective : Function.Surjective rationalAt := by
  intro q
  exact ⟨Encodable.encode q, by simp [rationalAt]⟩

private def projectTime (T : Harmonic.Time) (x : ℝ) : timeWindow T :=
  ⟨min T (Real.toNNReal (x * (T : ℝ))), zero_le, min_le_left _ _⟩

private lemma continuous_projectTime (T : Harmonic.Time) : Continuous (projectTime T) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.min
    (continuous_real_toNNReal.comp (continuous_id.mul continuous_const))

private lemma projectTime_surjective {T : Harmonic.Time} (hT : 0 < T) :
    Function.Surjective (projectTime T) := by
  intro t
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨((t : Harmonic.Time) : ℝ) / (T : ℝ), Subtype.ext ?_⟩
  change min T (Real.toNNReal (((t : Harmonic.Time) : ℝ) / (T : ℝ) * (T : ℝ))) =
    (t : Harmonic.Time)
  rw [div_mul_cancel₀ _ hT'.ne', Real.toNNReal_coe, min_eq_right t.2.2]

private def rationalTime (T : Harmonic.Time) (k : ℕ) : timeWindow T :=
  projectTime T (rationalAt k : ℝ)

private lemma denseRange_rationalTime {T : Harmonic.Time} (hT : 0 < T) :
    DenseRange (rationalTime T) := by
  have hDense := (projectTime_surjective hT).denseRange.comp Rat.denseRange_cast
    (continuous_projectTime T)
  refine hDense.mono ?_
  rintro t ⟨q, rfl⟩
  obtain ⟨k, hk⟩ := rationalAt_surjective q
  exact ⟨k, by simp [rationalTime, hk]⟩

/-- Observation times of a uniform mesh, extended past the terminal index
so the finite-mesh result can use a single increasing sequence. -/
private def meshTime (T : Harmonic.Time) (N j : ℕ) : Harmonic.Time := (j : ℝ≥0) * (T / N)

private lemma meshTime_strictMono {T : Harmonic.Time} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    StrictMono (meshTime T N) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (div_pos hT (by exact_mod_cast hN))

private lemma meshTime_last (T : Harmonic.Time) {N : ℕ} (hN : 0 < N) :
    meshTime T N N = T := by
  have hN' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  change (N : ℝ≥0) * (T / (N : ℝ≥0)) = T
  rw [mul_comm, div_mul_cancel₀ _ hN']

private lemma meshTime_le_end {T : Harmonic.Time} (hT : 0 < T) {N j : ℕ} (hN : 0 < N)
    (hj : j ≤ N) : meshTime T N j ≤ T := by
  exact ((meshTime_strictMono hT hN).monotone hj).trans_eq (meshTime_last T hN)

private lemma meshTime_gap {T : Harmonic.Time} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ((meshTime T N (j + 1) - meshTime T N j : Harmonic.Time) : ℝ) = (T : ℝ) / (N : ℝ) := by
  rw [NNReal.coe_sub ((meshTime_strictMono hT hN).monotone (Nat.le_succ _))]
  simp only [meshTime, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_succ, NNReal.coe_add, NNReal.coe_one]
  ring

private lemma rational_common_denominator {q : ℚ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {N : ℕ} (hN : 0 < N) (hqN : q.den ∣ N) :
    ∃ m ≤ N, (q : ℝ) = (m : ℝ) / N := by
  obtain ⟨k, hk⟩ := hqN
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun h ↦ hN.ne' (by simpa [h] using hk))
  let m := q.num.toNat * k
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₀)
  have hFrac : (q : ℝ) = (m : ℝ) / N := by
    rw [Rat.cast_def, hk]
    simp only [m, Nat.cast_mul, hnum]
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk₀.ne'
    field_simp
  have hq₁' : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
  rw [hFrac] at hq₁'
  have hmN : (m : ℝ) ≤ (N : ℝ) := by
    have hs := (div_le_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hN)).mp hq₁'
    simpa only [one_mul] using hs
  exact ⟨m, by exact_mod_cast hmN, hFrac⟩

private lemma rationalTime_mem_mesh {T : Harmonic.Time} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hDiv : (rationalAt k).den ∣ N) :
    ∃ j ≤ N, (rationalTime T k : Harmonic.Time) = meshTime T N j := by
  let q := rationalAt k
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  by_cases hq₀ : 0 ≤ q
  · by_cases hq₁ : q ≤ 1
    · obtain ⟨j, hj, heq⟩ := rational_common_denominator hq₀ hq₁ hN hDiv
      refine ⟨j, hj, ?_⟩
      change min T (Real.toNNReal ((q : ℝ) * (T : ℝ))) = meshTime T N j
      have he : Real.toNNReal ((q : ℝ) * (T : ℝ)) = meshTime T N j := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (mul_nonneg (by exact_mod_cast hq₀) hT'.le), heq]
        simp only [meshTime, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        ring
      rw [he, min_eq_right (meshTime_le_end hT hN hj)]
    · refine ⟨N, le_rfl, ?_⟩
      rw [meshTime_last T hN]
      change min T (Real.toNNReal ((q : ℝ) * (T : ℝ))) = T
      apply min_eq_left
      have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hq₁))
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (by positivity)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT'.le
  · refine ⟨0, Nat.zero_le _, ?_⟩
    change min T (Real.toNNReal ((q : ℝ) * (T : ℝ))) = meshTime T N 0
    have hq : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hq₀))
    rw [Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hq hT'.le)]
    simp [meshTime]

private lemma refine_rationalTimes {T : Harmonic.Time} (hT : 0 < T) {a : ℝ}
    (ha : 0 < a) (J : Finset ℕ) :
    ∃ N : ℕ, 0 < N ∧ (T : ℝ) / (N : ℝ) ≤ a ^ 2 ∧
      ∀ k : J, ∃ j ≤ N, (rationalTime T k : Harmonic.Time) = meshTime T N j := by
  let D := ∏ k ∈ J, (rationalAt k).den
  have hD : 0 < D := Finset.prod_pos fun k _ ↦ (rationalAt k).den_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / a^2)
  let N := D * (M + 1)
  have hN : 0 < N := Nat.mul_pos hD (Nat.succ_pos _)
  have hl : M ≤ N := by
    have h := Nat.mul_le_mul_right (M + 1) (show 1 ≤ D from hD)
    exact (Nat.le_succ M).trans (by simpa only [one_mul] using h)
  have hsmall : (T : ℝ) / (N : ℝ) ≤ a ^ 2 := by
    have hupper : (T : ℝ) / a ^ 2 ≤ (N : ℝ) := hM.le.trans (by exact_mod_cast hl)
    apply (div_le_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hN)).mpr
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos ha)).mp hupper
  refine ⟨N, hN, hsmall, fun k ↦ rationalTime_mem_mesh hT hN ?_⟩
  exact (Finset.dvd_prod_of_mem (fun k ↦ (rationalAt k).den) k.2).trans (dvd_mul_right _ _)

private lemma measurableSet_staysAnnular (T : Harmonic.Time) (a b : ℝ) :
    MeasurableSet {f : C(timeWindow T, ℝ) | ∀ t, f t ∈ Icc a b} := by
  have heq : {f : C(timeWindow T, ℝ) | ∀ t, f t ∈ Icc a b} =
      ⋂ t : timeWindow T, (fun f : C(timeWindow T, ℝ) ↦ f t) ⁻¹' Icc a b := by
    ext f
    simp
  rw [heq]
  exact (isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)).measurableSet

/-- The full annular comparison for positive duration. The restriction is
imposed at every time in the window and the estimate holds on all Borel events. -/
theorem euclideanWiener_radialPath_le_of_pos
    (pole compare : Harmonic.Ambient 2) (i : Fin 2)
    (hStart : compare.ofLp i = planarRadius (planarCoordinates pole))
    {T : Harmonic.Time} (hT : 0 < T) {a b : ℝ} (ha : 0 < a)
    (hr : planarRadius (planarCoordinates pole) ∈ Icc a b) :
    ((Harmonic.euclideanWiener 2 pole).map (radialWindow T)).restrict
        {f | ∀ t, f t ∈ Icc a b} ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        (Harmonic.euclideanWiener 2 compare).map (coordinateWindow i T) := by
  let W := timeWindow T
  let μ := (Harmonic.euclideanWiener 2 pole).map (radialWindow T)
  let ν := (Harmonic.euclideanWiener 2 compare).map (coordinateWindow i T)
  let c := ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2))
  let K : Set C(W, ℝ) := {f | ∀ t, f t ∈ Icc a b}
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_radialWindow T).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coordinateWindow i T).aemeasurable).2
      inferInstance
  let _ : IsFiniteMeasure (c • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  change μ.restrict K ≤ c • ν
  apply dominated_of_dense_path_evaluations (rationalTime T) (denseRange_rationalTime hT)
  intro J B hB
  let S := pathSamples (E := ℝ) (rationalTime T) J ⁻¹' B
  have hRead : Measurable (pathSamples (E := ℝ) (rationalTime T) J) :=
    Measurable.of_eval fun k ↦ ContinuousMap.measurable_eval (rationalTime T k)
  have hS : MeasurableSet S := hRead hB
  have hK : MeasurableSet K := measurableSet_staysAnnular T a b
  change μ.restrict K S ≤ (c • ν) S
  rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul]
  change (Harmonic.euclideanWiener 2 pole).map (radialWindow T) (S ∩ K) ≤
    c * (Harmonic.euclideanWiener 2 compare).map (coordinateWindow i T) S
  rw [Measure.map_apply (measurable_radialWindow T) (hS.inter hK),
    Measure.map_apply (measurable_coordinateWindow i T) hS]
  obtain ⟨N, hN, hsmall, hNodes⟩ := refine_rationalTimes hT ha J
  choose j hj hmatch using hNodes
  let select : (Fin (N + 1) → ℝ) → (J → ℝ) :=
    fun x k ↦ x ⟨j k, Nat.lt_succ_of_le (hj k)⟩
  let B' := select ⁻¹' B
  have hSelect : Measurable select :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (⟨j k, Nat.lt_succ_of_le (hj k)⟩ : Fin (N + 1))
  have hB' : MeasurableSet B' := hSelect hB
  have hMesh := euclideanWiener_radialCylinder_le pole compare i hStart
    (times := meshTime T N) (meshTime_strictMono hT hN) (by simp [meshTime]) ha hr
    (fun k ↦ (meshTime_gap hT hN k).trans_le hsmall) N hB'
  rw [meshTime_last T hN] at hMesh
  have hLeft : radialWindow T ⁻¹' (S ∩ K) ⊆
      {p : Harmonic.Path (Harmonic.Ambient 2) |
        observations (fun j p ↦ planarRadius (planarCoordinates (p (meshTime T N j)))) N p ∈ B' ∧
          ∀ j : Fin (N + 1), planarRadius (planarCoordinates (p (meshTime T N j))) ∈ Icc a b} := by
    intro p hp
    have hpS : pathSamples (rationalTime T) J (radialWindow T p) ∈ B := hp.1
    have hpK : ∀ t : W, radialWindow T p t ∈ Icc a b := hp.2
    refine ⟨?_, ?_⟩
    · change select (observations (fun j p ↦
        planarRadius (planarCoordinates (p (meshTime T N j)))) N p) ∈ B
      have hEq : select (observations (fun j p ↦
          planarRadius (planarCoordinates (p (meshTime T N j)))) N p) =
            pathSamples (rationalTime T) J (radialWindow T p) := by
        funext k
        change planarRadius (planarCoordinates (p (meshTime T N (j k)))) =
          planarRadius (planarCoordinates (p (rationalTime T k)))
        rw [hmatch k]
      rwa [hEq]
    · intro l
      exact hpK ⟨meshTime T N l, zero_le, meshTime_le_end hT hN (Nat.le_of_lt_succ l.2)⟩
  have hRight : {p : Harmonic.Path (Harmonic.Ambient 2) |
      observations (fun j p ↦ (p (meshTime T N j)).ofLp i) N p ∈ B'} =
      coordinateWindow i T ⁻¹' S := by
    ext p
    change select (observations (fun j p ↦ (p (meshTime T N j)).ofLp i) N p) ∈ B ↔
      pathSamples (rationalTime T) J (coordinateWindow i T p) ∈ B
    have hEq : select (observations (fun j p ↦ (p (meshTime T N j)).ofLp i) N p) =
        pathSamples (rationalTime T) J (coordinateWindow i T p) := by
      funext k
      change (p (meshTime T N (j k))).ofLp i = (p (rationalTime T k)).ofLp i
      rw [hmatch k]
    rw [hEq]
  rw [hRight] at hMesh
  exact (measure_mono hLeft).trans hMesh

/-- Radial domination on a closed annulus for all Borel events on the
compact window, including the degenerate window of duration zero. -/
theorem euclideanWiener_radialPath_le
    (pole compare : Harmonic.Ambient 2) (i : Fin 2)
    (hStart : compare.ofLp i = planarRadius (planarCoordinates pole))
    (T : Harmonic.Time) {a b : ℝ} (ha : 0 < a)
    (hr : planarRadius (planarCoordinates pole) ∈ Icc a b) :
    ((Harmonic.euclideanWiener 2 pole).map (radialWindow T)).restrict
        {f | ∀ t, f t ∈ Icc a b} ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        (Harmonic.euclideanWiener 2 compare).map (coordinateWindow i T) := by
  rcases eq_zero_or_pos T with rfl | hT
  · let r := planarRadius (planarCoordinates pole)
    let f : C(timeWindow 0, ℝ) := ContinuousMap.const _ r
    have ht₀ (t : timeWindow 0) : (t : Harmonic.Time) = 0 :=
      le_antisymm t.2.2 zero_le
    have hRad : radialWindow 0 =ᵐ[Harmonic.euclideanWiener 2 pole] fun _ ↦ f := by
      filter_upwards [Harmonic.euclideanWiener_ae_start pole] with p hp
      ext t
      change planarRadius (planarCoordinates (p (t : Harmonic.Time))) = r
      rw [ht₀ t, hp]
    have hCoord : coordinateWindow i 0 =ᵐ[Harmonic.euclideanWiener 2 compare] fun _ ↦ f := by
      filter_upwards [Harmonic.euclideanWiener_ae_start compare] with p hp
      ext t
      change (p (t : Harmonic.Time)).ofLp i = r
      rw [ht₀ t, hp]
      exact hStart
    rw [Measure.map_congr hRad, Measure.map_congr hCoord]
    simp only [Measure.map_const, measure_univ, one_smul, NNReal.coe_zero, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    refine Measure.restrict_le_self.trans ?_
    have hRatio : 1 ≤ Real.sqrt (b / a) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ ha).mpr (by simpa using hr.1.trans hr.2))
    have hFactor : 1 ≤ ENNReal.ofReal (Real.sqrt (b / a)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hRatio
    apply Measure.le_iff.mpr
    intro A _
    rw [smul_apply, smul_eq_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hFactor (zero_le : 0 ≤ Measure.dirac f A)
  · exact euclideanWiener_radialPath_le_of_pos pole compare i hStart hT ha hr

/-- A scalar Wiener path translated by its starting value and observed in
the compact window. -/
def scalarWindow (r : ℝ) (T : Harmonic.Time) (p : Harmonic.Path ℝ) : C(timeWindow T, ℝ) :=
  ⟨fun t ↦ r + p t, continuous_const.add (p.continuous.comp continuous_subtype_val)⟩

@[fun_prop]
theorem measurable_scalarWindow (r : ℝ) (T : Harmonic.Time) : Measurable (scalarWindow r T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ measurable_const.add
    (ContinuousMap.measurable_eval (t : Harmonic.Time))

/-- The scalar comparison coordinate is exactly the translated real
Wiener law over the observed time window. -/
theorem euclideanWiener_coordinateWindow_eq_scalar
    (pole : Harmonic.Ambient 2) (i : Fin 2) (T : Harmonic.Time) :
    (Harmonic.euclideanWiener 2 pole).map (coordinateWindow i T) =
      Harmonic.wienerMeasure.map (scalarWindow (pole.ofLp i) T) := by
  rw [Harmonic.euclideanWiener_eq_map, Measure.map_map (measurable_coordinateWindow i T)
    (Harmonic.measurable_assemblePaths pole)]
  have hCompose : coordinateWindow i T ∘ Harmonic.assemblePaths pole =
      scalarWindow (pole.ofLp i) T ∘ (fun p : Harmonic.ScalarPaths 2 ↦ p i) := by
    funext p
    ext t
    rfl
  rw [hCompose, ← Measure.map_map (measurable_scalarWindow (pole.ofLp i) T) (measurable_pi_apply i),
    Harmonic.coordinateWiener_eq_pi, (measurePreserving_eval (fun _ : Fin 2 ↦ Harmonic.wienerMeasure) i).map_eq]

/-- The scalar translated Wiener law is the comparison law for the
radial planar motion over the compact window. -/
theorem euclideanWiener_radialPath_le_scalar (pole : Harmonic.Ambient 2) (T : Harmonic.Time)
    {a b : ℝ} (ha : 0 < a) (hr : planarRadius (planarCoordinates pole) ∈ Icc a b) :
    ((Harmonic.euclideanWiener 2 pole).map (radialWindow T)).restrict
        {f | ∀ t, f t ∈ Icc a b} ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        Harmonic.wienerMeasure.map (scalarWindow (planarRadius (planarCoordinates pole)) T) := by
  let r := planarRadius (planarCoordinates pole)
  let compare : Harmonic.Ambient 2 := WithLp.toLp 2 (fun _ ↦ r)
  have h := euclideanWiener_radialPath_le pole compare 0 rfl T ha hr
  rw [euclideanWiener_coordinateWindow_eq_scalar] at h
  exact h

end

end ABG5
