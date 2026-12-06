module

public import ABG5.InformationRate
public import ABG5.StationaryAddress
public import Harmonic.EuclideanWiener
public import Harmonic.MeasureDimension
import ABG5.Transverse
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Exact dimension of a coded harmonic aperture

A stationary address law gives the information and contraction rates.
Cylinder masses and two ball containments transfer those rates to the metric
measure. A summable wall-width estimate suffices for the required sublinear
logarithmic error.
-/

@[expose] public section

noncomputable section
namespace ABG5
open MeasureTheory Filter Function Set
open scoped Topology ENNReal BigOperators

private theorem index_cofinal {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => ⌊k*t⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hk)

private theorem rescale {v : ℕ → ℝ} {a k : ℝ} (hk : 0 < k)
    (hv : Tendsto (fun n : ℕ => v n/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ => v ⌊k*t⌋₊ / t) atTop (𝓝 (a*k)) := by
  have H := (hv.comp (index_cofinal hk)).mul (tendsto_nat_floor_mul_div_atTop hk.le)
  refine H.congr' ?_
  filter_upwards [(index_cofinal hk).eventually (eventually_ge_atTop 1)] with t h
  change v ⌊k*t⌋₊ / (⌊k*t⌋₊ : ℝ) * ((⌊k*t⌋₊ : ℝ)/t) = _
  have hn : (⌊k*t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊k*t⌋₊ ≠ 0)
  field_simp

/-- Outer and inner logarithmic radii may have unbounded additive discrepancy.
The only requirement on their growth is a common positive linear rate. -/
private theorem log_radius_interpolation {F : ℝ → ℝ} (mono : Monotone F)
    {I U L : ℕ → ℝ} {h χ : ℝ} (hp : 0 ≤ h) (cp : 0 < χ)
    (hi : Tendsto (fun n : ℕ => I n/n) atTop (𝓝 h))
    (hu : Tendsto (fun n : ℕ => U n/n) atTop (𝓝 χ))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ))
    (lo : ∀ᶠ n in atTop, I n ≤ F (U n))
    (up : ∀ᶠ n in atTop, F (L n) ≤ I n) :
    Tendsto (fun t : ℝ => F t/t) atTop (𝓝 (h/χ)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨k, hk, hky, hc⟩ : ∃ k : ℝ, 0 < k ∧ y < h*k ∧ χ*k < 1 := by
      rcases eq_or_lt_of_le hp with hh | hp
      · subst h
        refine ⟨(1/χ)/2, by positivity, by simpa using hy, ?_⟩
        calc
          χ * ((1/χ)/2) = 1/2 := by field_simp
          _ < 1 := by norm_num
      · have hy' : y/h < 1/χ := (div_lt_div_iff₀ hp cp).2 (by
          have := (lt_div_iff₀ cp).1 hy
          linarith)
        obtain ⟨k, hk₁, hk₂⟩ := exists_between (max_lt hy' (one_div_pos.mpr cp))
        refine ⟨k, (le_max_right _ _).trans_lt hk₁, ?_, ?_⟩
        · have := (div_lt_iff₀ hp).1 ((le_max_left _ _).trans_lt hk₁)
          linarith [mul_comm h k]
        · simpa [mul_comm] using (lt_div_iff₀ cp).1 hk₂
    filter_upwards [((rescale hk hi).eventually_const_lt hky),
      ((rescale hk hu).eventually_lt_const hc), (index_cofinal hk).eventually lo,
      eventually_gt_atTop (0:ℝ)] with t hi' hu' hl' ht
    have ht' : U ⌊k*t⌋₊ < t := by simpa using (div_lt_iff₀ ht).1 hu'
    exact hi'.trans_le (div_le_div_of_nonneg_right (hl'.trans (mono ht'.le)) ht.le)
  · intro y hy
    obtain ⟨k, hk, hky, hc⟩ : ∃ k : ℝ, 0 < k ∧ h*k < y ∧ 1 < χ*k := by
      rcases eq_or_lt_of_le hp with hh | hp
      · subst h
        refine ⟨2/χ, by positivity, by simpa using hy, ?_⟩
        calc
          1 < 2 := by norm_num
          _ = χ * (2/χ) := by field_simp
      · have hy' : 1/χ < y/h := (div_lt_div_iff₀ cp hp).2 (by
          have := (div_lt_iff₀ cp).1 hy
          linarith)
        obtain ⟨k, hk₁, hk₂⟩ := exists_between hy'
        refine ⟨k, (one_div_pos.mpr cp).trans hk₁, ?_, ?_⟩
        · simpa [mul_comm] using (lt_div_iff₀ hp).1 hk₂
        · simpa [mul_comm] using (div_lt_iff₀ cp).1 hk₁
    filter_upwards [((rescale hk hi).eventually_lt_const hky),
      ((rescale hk hl).eventually_const_lt hc), (index_cofinal hk).eventually up,
      eventually_gt_atTop (0:ℝ)] with t hi' hl' hu' ht
    have ht' : t < L ⌊k*t⌋₊ := by simpa using (lt_div_iff₀ ht).1 hl'
    exact (div_le_div_of_nonneg_right ((mono ht'.le).trans hu') ht.le).trans_lt hi'

/-- Cylinder-to-ball transfer for an actual finite measure on a metric space.
Both containments are taken up to sets of measure zero. -/
theorem cylinder_to_ball {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (K : ℕ → Set X) (U L : ℕ → ℝ)
    (support : ∀ r > 0, 0 < μ.real (Metric.ball z r)) (mass : ∀ n, 0 < μ.real (K n))
    (inner : ∀ᶠ n in atTop, Metric.ball z (Real.exp (-(U n))) ≤ᵐ[μ] K n)
    (outer : ∀ᶠ n in atTop, K n ≤ᵐ[μ] Metric.ball z (Real.exp (-(L n))))
    {h χ : ℝ} (hp : 0 ≤ h) (cp : 0 < χ)
    (hi : Tendsto (fun n : ℕ => -Real.log (μ.real (K n))/n) atTop (𝓝 h))
    (hu : Tendsto (fun n : ℕ => U n/n) atTop (𝓝 χ))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ)) :
    Tendsto (Harmonic.localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 (h/χ)) := by
  let F := fun t : ℝ => -Real.log (μ.real (Metric.ball z (Real.exp (-t))))
  have hm : Monotone F := by
    intro u v huv
    apply neg_le_neg
    apply Real.log_le_log (support _ (Real.exp_pos _))
    exact measureReal_mono (Metric.ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg huv)))
  have l := log_radius_interpolation (F := F) hm hp cp hi hu hl
  have hb : Tendsto (fun t : ℝ => F t/t) atTop (𝓝 (h/χ)) := by
    apply l
    · filter_upwards [inner] with n hn
      exact neg_le_neg (Real.log_le_log (support _ (Real.exp_pos _)) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
    · filter_upwards [outer] with n hn
      exact neg_le_neg (Real.log_le_log (mass n) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
  have ht := hb.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Harmonic.localDimensionQuotient, measureReal_def, F, Function.comp_def,
    Real.exp_log (show 0 < r from hr)]

/-- Borel coding of a metric measure that preserves the mass of every
finite cylinder. The cells need only agree with the coding up to null sets
for the measure identities and ball containments used here. -/
structure AddressMetricCoding {ι X : Type*} [MeasurableSpace ι] [MeasurableSpace X]
    (root : Measure (ℕ → ι)) (μ : Measure X) where
  point : (ℕ → ι) → X
  measurable_point : Measurable point
  map_point : root.map point = μ
  cell : (n : ℕ) → (Fin n → ι) → Set X
  cell_mass : ∀ n w, μ (cell n w) = root (addressCylinder w)

section Coding

variable {ι X : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MeasurableSingletonClass ι] in
private theorem ae_cylinder_positive (root : Measure (ℕ → ι)) [IsFiniteMeasure root] :
    ∀ᵐ x ∂root, ∀ n, 0 < root.real (addressCylinder (addressPrefix n x)) := by
  refine ae_all_iff.mpr fun n => ?_
  have h (w : {w : Fin n → ι // root (addressCylinder w) = 0}) :
      ∀ᵐ x ∂root, x ∉ addressCylinder w.val := ae_iff.mpr (by simpa using w.property)
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hzero
  exact hx ⟨addressPrefix n x, hzero⟩ rfl

omit [MeasurableSingletonClass ι] in
private theorem ae_localDimension_of_coded_rates (root : Measure (ℕ → ι))
    [IsFiniteMeasure root] (μ : Measure X) [IsFiniteMeasure μ] (K : AddressMetricCoding root μ)
    (U L : ℕ → (ℕ → ι) → ℝ) {h χ : ℝ} (hh : 0 ≤ h) (hc : 0 < χ)
    (hI : ∀ᵐ x ∂root, Tendsto (fun n => addressInformation root n x / (n : ℝ))
      atTop (𝓝 h))
    (hU : ∀ᵐ x ∂root, Tendsto (fun n => U n x / (n : ℝ)) atTop (𝓝 χ))
    (hL : ∀ᵐ x ∂root, Tendsto (fun n => L n x / (n : ℝ)) atTop (𝓝 χ))
    (inner : ∀ᵐ x ∂root, ∀ᶠ n in atTop, Metric.ball (K.point x) (Real.exp (-(U n x)))
      ≤ᵐ[μ] K.cell n (addressPrefix n x))
    (outer : ∀ᵐ x ∂root, ∀ᶠ n in atTop, K.cell n (addressPrefix n x)
      ≤ᵐ[μ] Metric.ball (K.point x) (Real.exp (-(L n x)))) :
    ∀ᵐ y ∂μ, Tendsto (Harmonic.localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (h/χ)) := by
  have hs : ∀ᵐ y ∂μ, y ∈ μ.support := Measure.support_mem_ae
  have hs' : ∀ᵐ x ∂root, K.point x ∈ μ.support := by
    apply ae_of_ae_map K.measurable_point.aemeasurable
    rwa [K.map_point]
  have hpos {y : X} (hy : y ∈ μ.support) (r : ℝ) (hr : 0 < r) :
      0 < μ.real (Metric.ball y r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall y).mp hy
      _ (Metric.ball_mem_nhds y hr)).ne' (measure_ne_top _ _)
  have hpoint : ∀ᵐ x ∂root, Tendsto (Harmonic.localDimensionQuotient μ (K.point x))
      (𝓝[>] 0) (𝓝 (h/χ)) := by
    filter_upwards [hs', ae_cylinder_positive root, hI, hU, hL, inner, outer]
      with x hxs hxmass hxI hxU hxL hxin hxout
    have hmass (n : ℕ) : μ.real (K.cell n (addressPrefix n x)) =
        root.real (addressCylinder (addressPrefix n x)) := by
      simp only [measureReal_def, K.cell_mass]
    refine cylinder_to_ball μ (K.point x) (fun n => K.cell n (addressPrefix n x))
      (fun n => U n x) (fun n => L n x) (hpos hxs) (fun n => hmass n ▸ hxmass n)
      hxin hxout hh hc ?_ hxU hxL
    simpa only [hmass, addressInformation] using hxI
  let F (n : ℕ) (y : X) := -Real.log (μ.real (Metric.ball y (Real.exp (-(n : ℝ)))))
  have hF (n : ℕ) : Measurable (F n) := by
    have hM : Measurable fun y : X => μ (Metric.ball y (Real.exp (-(n : ℝ)))) := by
      let S := {p : X × X | dist p.2 p.1 < Real.exp (-(n : ℝ))}
      have hS : MeasurableSet S := measurableSet_lt
        (measurable_snd.dist measurable_fst) measurable_const
      exact measurable_measure_prodMk_left hS
    exact ((Real.measurable_log.comp hM.ennreal_toReal).neg)
  have hdiscrete : ∀ᵐ y ∂μ, Tendsto (fun n : ℕ => F n y / (n : ℝ)) atTop (𝓝 (h/χ)) := by
    rw [← K.map_point, ae_map_iff K.measurable_point.aemeasurable]
    · have hrad : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝[>] 0) :=
        Real.tendsto_exp_atBot_nhdsGT.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      filter_upwards [hpoint] with x hx
      refine (hx.comp hrad).congr fun n => ?_
      simp [F, Harmonic.localDimensionQuotient, measureReal_def, div_neg, neg_div]
    · exact measurableSet_tendsto _ (fun n => (hF n).div_const (n : ℝ))
  filter_upwards [hs, hdiscrete] with y hy hdy
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ne_atTop (0 : ℕ)).mono fun n hn =>
      (div_self (Nat.cast_ne_zero.mpr hn)).symm
  have ht := cylinder_to_ball μ y (fun n => Metric.ball y (Real.exp (-(n : ℝ))))
    (fun n => (n : ℝ)) (fun n => (n : ℝ)) (hpos hy)
    (fun _ => hpos hy _ (Real.exp_pos _)) (.of_forall fun _ => ae_of_all μ (fun _ hz => hz))
    (.of_forall fun _ => ae_of_all μ (fun _ hz => hz)) (div_nonneg hh hc.le) zero_lt_one hdy hn hn
  rwa [div_one] at ht

end Coding

section AddressScales

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- The logarithmic contraction at the first letter. -/
def addressLogContraction (side : ι → ℝ) (x : ℕ → ι) : ℝ :=
  -Real.log (side (x 0))

/-- The negative logarithm of the product of the first `n` side ratios. -/
def addressLogScale (side : ι → ℝ) (n : ℕ) (x : ℕ → ι) : ℝ :=
  birkhoffSum (addressShift 1) (addressLogContraction side) n x

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem addressLogScale_eq_neg_log_prod (side : ι → ℝ)
    (hside : ∀ b, 0 < side b) (n : ℕ) (x : ℕ → ι) :
    addressLogScale side n x = -Real.log (∏ j ∈ Finset.range n, side (x j)) := by
  rw [Real.log_prod (fun j _ => (hside (x j)).ne'), ← Finset.sum_neg_distrib]
  simp only [addressLogScale, birkhoffSum, addressLogContraction, ← addressShift_eq_iterate,
    addressShift, Nat.add_zero]

/-- The upper comparison envelope for the stationary first-letter marginal. -/
noncomputable def addressMarginalEnvelope (root : Measure (ℕ → ι)) (C a : ℝ)
    (b : ι) : ENNReal :=
  ENNReal.ofReal C * (root {x | x 0 = b}) ^ a

/-- The two root-law moment bounds used for the countable alphabet. -/
structure AddressMarginalMoments (root : Measure (ℕ → ι)) (C a : ℝ) (side : ι → ℝ) : Prop where
  information : (∑' j : ℕ, ∑' b : ι, min (addressMarginalEnvelope root C a b)
    (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞
  contraction : (∑' b : ι, ENNReal.ofReal (-Real.log (side b)) *
    addressMarginalEnvelope root C a b) < ∞

omit [Countable ι] in
private theorem stationary_marginal_le_envelope (root ν : Measure (ℕ → ι))
    [IsProbabilityMeasure ν] [IsFiniteMeasure root] {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : AddressPowerComparison ν root C a) (b : ι) :
    ν {x | x 0 = b} ≤ addressMarginalEnvelope root C a b := by
  let w : Fin 0 → ι := Fin.elim0
  have hw : addressCylinder w = univ := by
    ext x
    simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    funext j
    exact Fin.elim0 j
  have hA : MeasurableSet {x : ℕ → ι | x 0 = b} := by
    change MeasurableSet ((fun x : ℕ → ι => x 0) ⁻¹' {b})
    exact (measurable_pi_apply 0) (measurableSet_singleton b)
  have h := ((addressPowerComparison_iff_jointBounds ν root hC ha).mp hpow 0 w _ hA).2
  have hshift : (addressShift 0 : (ℕ → ι) → _) = id := by
    rw [addressShift_eq_iterate]
    rfl
  simpa [addressMarginalEnvelope, hw, hshift] using h

private theorem integrable_addressLogContraction (root ν : Measure (ℕ → ι))
    {C a q : ℝ} {side : ι → ℝ} (hq : q < 1)
    (hside : ∀ b, 0 < side b ∧ side b ≤ q)
    (hbound : ∀ b : ι, ν {x | x 0 = b} ≤ addressMarginalEnvelope root C a b)
    (hm : AddressMarginalMoments root C a side) :
    Integrable (addressLogContraction side) ν := by
  let f (b : ι) := ENNReal.ofReal (-Real.log (side b))
  let eval₀ (x : ℕ → ι) := x 0
  have heval : Measurable eval₀ := measurable_pi_apply 0
  have hf : Measurable f := measurable_of_countable f
  have hfin : (∫⁻ x, f (eval₀ x) ∂ν) < ∞ := by
    rw [← lintegral_map hf heval, lintegral_countable']
    refine (tsum_le_tsum fun b => ?_).trans_lt hm.contraction
    rw [Measure.map_apply heval (measurableSet_singleton b)]
    exact mul_le_mul_right (hbound b) _
  refine (integrable_toReal_of_lintegral_ne_top (hf.comp heval).aemeasurable hfin.ne).congr
    (ae_of_all ν fun x => ?_)
  exact ENNReal.toReal_ofReal (neg_nonneg.mpr
    (Real.log_nonpos (hside (x 0)).1.le ((hside (x 0)).2.trans hq.le)))


/-- The earlier root-envelope bound implies integrability for the actual
stationary law. -/
theorem integrable_stationary_addressLogContraction_of_marginalMoments
    (root ν : Measure (ℕ → ι)) [IsFiniteMeasure root] [IsProbabilityMeasure ν]
    {C a q : ℝ} {side : ι → ℝ} (hC : 0 < C) (ha : 0 < a) (hq : q < 1)
    (hside : ∀ b, 0 < side b ∧ side b ≤ q)
    (hpow : AddressPowerComparison ν root C a)
    (hm : AddressMarginalMoments root C a side) :
    Integrable (addressLogContraction side) ν :=
  integrable_addressLogContraction root ν hq hside
    (stationary_marginal_le_envelope root ν hC ha hpow) hm

end AddressScales

section WallWidth

variable {ι X : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]

/-- Two containments at the physical cylinder scale, with a shared logarithmic
width error whose linear excursions have summable probabilities. -/
structure AddressBallTrap {root : Measure (ℕ → ι)} {μ : Measure X}
    (K : AddressMetricCoding root μ) (side : ι → ℝ) where
  width : ℕ → (ℕ → ι) → ℝ
  width_nonneg : ∀ n x, 0 ≤ width n x
  width_tail : ∀ ε : ℝ, 0 < ε →
    (∑' n : ℕ, root {x | ε * (n : ℝ) < width n x}) < ∞
  inner : ∀ᵐ x ∂root, ∀ᶠ n in atTop,
    Metric.ball (K.point x) (Real.exp (-(addressLogScale side n x + width n x)))
      ≤ᵐ[μ] K.cell n (addressPrefix n x)
  outer : ∀ᵐ x ∂root, ∀ᶠ n in atTop,
    K.cell n (addressPrefix n x) ≤ᵐ[μ]
      Metric.ball (K.point x) (Real.exp (-(addressLogScale side n x - width n x)))

theorem AddressBallTrap.ae_tendsto_width_div {root : Measure (ℕ → ι)} {μ : Measure X}
    {K : AddressMetricCoding root μ} {side : ι → ℝ} (B : AddressBallTrap K side) :
    ∀ᵐ x ∂root, Tendsto (fun n : ℕ => B.width n x / (n : ℝ)) atTop (𝓝 0) := by
  have h (j : ℕ) : ∀ᵐ x ∂root, ∀ᶠ n : ℕ in atTop,
      B.width n x ≤ (1 / ((j : ℝ) + 1)) * (n : ℝ) := by
    have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
    simpa only [mem_ofPred_eq, not_lt] using
      ae_eventually_notMem (B.width_tail _ hpos).ne
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact Eventually.of_forall fun n =>
      hy.trans_le (div_nonneg (B.width_nonneg n x) (Nat.cast_nonneg n))
  · intro y hy
    have ht : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_mono (fun j => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
      exact tendsto_const_nhds.div_atTop hnat
    obtain ⟨j, hj⟩ := (ht.eventually_lt_const hy).exists
    filter_upwards [hx j, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact ((div_le_iff₀ (Nat.cast_pos.mpr hn0)).mpr hn).trans_lt hj

end WallWidth

section ExactDimension

variable {ι X : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A stationary ergodic law equivalent to the root law gives the dimension
from moments of its own marginal. Zero-sized labels may have zero
stationary mass. -/
theorem ae_localDimension_of_stationary_addressLaw
    (root ν : Measure (ℕ → ι)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν]
    (μ : Measure X) [IsFiniteMeasure μ] (K : AddressMetricCoding root μ)
    (hνErg : Ergodic (addressShift 1) ν) (hνroot : ν ≪ root) (hrootν : root ≪ ν)
    {side : ι → ℝ} {q : ℝ} (hq₀ : 0 < q) (hq : q < 1)
    (hside : ∀ᵐ x ∂ν, side (x 0) ∈ Ioc 0 q)
    (htail : (∑' j : ℕ, ∑' b : ι, min (ν {x | x 0 = b})
      (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞)
    (hG : Integrable (addressLogContraction side) ν) (B : AddressBallTrap K side) :
    let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
    let χ := ∫ x, addressLogContraction side x ∂ν
    0 ≤ h ∧ 0 < χ ∧
      ∀ᵐ y ∂μ, Tendsto (Harmonic.localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (h/χ)) := by
  let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
  let χ := ∫ x, addressLogContraction side x ∂ν
  have hinfo := tendsto_addressInformation_of_marginal_tail ν hνErg htail
  have hh : 0 ≤ h := by
    obtain ⟨x, hx⟩ := hinfo.exists
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun n => ?_)
    have hmass : ν.real (addressCylinder (addressPrefix n x)) ≤ 1 := by
      simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top
          (show ν (addressCylinder (addressPrefix n x)) ≤ 1 from prob_le_one)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hmass))
      (Nat.cast_nonneg n)
  have hRootInfo : ∀ᵐ x ∂root, Tendsto (fun n => addressInformation root n x / (n : ℝ))
      atTop (𝓝 h) := by
    filter_upwards [tendsto_addressCylinder_information_sub root ν hrootν hνroot,
      hrootν.ae_le hinfo] with x hdiff hx
    change Tendsto (fun n => addressInformation root n x / (n : ℝ) -
      addressInformation ν n x / (n : ℝ)) atTop (𝓝 0) at hdiff
    simpa only [sub_add_cancel, zero_add] using hdiff.add hx
  have hχ : 0 < χ := by
    refine (neg_pos.mpr (Real.log_neg hq₀ hq)).trans_le ?_
    have hi := integral_mono_ae (integrable_const (-Real.log q)) hG
      (hside.mono fun x hx => neg_le_neg (Real.log_le_log hx.1 hx.2))
    simpa [χ] using hi
  have hscale : ∀ᵐ x ∂root, Tendsto (fun n => addressLogScale side n x / (n : ℝ))
      atTop (𝓝 χ) := by
    apply hrootν.ae_le
    filter_upwards [Harmonic.ae_tendsto_birkhoffAverage_integral hνErg hG] with x hx
    simpa only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, addressLogScale, χ] using hx
  let U n x := addressLogScale side n x + B.width n x
  let L n x := addressLogScale side n x - B.width n x
  have hU : ∀ᵐ x ∂root, Tendsto (fun n => U n x / (n : ℝ)) atTop (𝓝 χ) := by
    filter_upwards [hscale, B.ae_tendsto_width_div] with x hx hw
    simpa only [U, add_div, add_zero] using hx.add hw
  have hL : ∀ᵐ x ∂root, Tendsto (fun n => L n x / (n : ℝ)) atTop (𝓝 χ) := by
    filter_upwards [hscale, B.ae_tendsto_width_div] with x hx hw
    simpa only [L, sub_div, sub_zero] using hx.sub hw
  exact ⟨hh, hχ,
    ae_localDimension_of_coded_rates root μ K U L hh hχ hRootInfo hU hL B.inner B.outer⟩

/-- Two-sided power comparison makes the given stationary law ergodic
and equivalent to the root. Its own entropy and contraction moments then
give the exact local dimension. -/
theorem ae_localDimension_of_stationary_addressPowerComparison
    (root ν : Measure (ℕ → ι)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν]
    (μ : Measure X) [IsFiniteMeasure μ] (K : AddressMetricCoding root μ)
    (hStat : MeasurePreserving (addressShift 1) ν ν)
    {C a q : ℝ} {side : ι → ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : AddressPowerComparison ν root C a)
    (hq₀ : 0 < q) (hq : q < 1) (hside : ∀ᵐ x ∂ν, side (x 0) ∈ Ioc 0 q)
    (hEntropy : Summable fun i : ι => Real.negMulLog (ν.real {x | x 0 = i}))
    (hLog : Integrable (addressLogContraction side) ν) (B : AddressBallTrap K side) :
    let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
    let χ := ∫ x, addressLogContraction side x ∂ν
    0 ≤ h ∧ 0 < χ ∧
      ∀ᵐ y ∂μ, Tendsto (Harmonic.localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (h/χ)) := by
  obtain ⟨hνroot, hrootν⟩ := absolutelyContinuous_of_addressPowerComparison ν root ha hpow
  exact ae_localDimension_of_stationary_addressLaw root ν μ K
    (ergodic_addressShift_of_powerComparison ν root hStat hC ha hpow) hνroot hrootν
    hq₀ hq hside (finite_addressInformation_marginal_tail_of_entropy ν hEntropy) hLog B

/-- A root law satisfying the two-sided future comparison gives an
exact-dimensional metric measure when its cylinders have the stated ball
containments and summable logarithmic width tails. The two marginal moments
control the stationary information and logarithmic length. -/
theorem ae_localDimension_of_addressPowerComparison
    (root : Measure (ℕ → ι)) [IsProbabilityMeasure root] (μ : Measure X) [IsFiniteMeasure μ]
    (K : AddressMetricCoding root μ) {C a q : ℝ} {side : ι → ℝ}
    (hC : 0 < C) (ha : 0 < a) (hq : q < 1)
    (hside : ∀ b, 0 < side b ∧ side b ≤ q)
    (hpow : AddressPowerComparison root root C a)
    (moments : AddressMarginalMoments root C a side) (B : AddressBallTrap K side) :
    ∃ ν : Measure (ℕ → ι), IsProbabilityMeasure ν ∧ Ergodic (addressShift 1) ν ∧
      AddressPowerComparison ν root C a ∧ ν ≪ root ∧ root ≪ ν ∧
      let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
      let χ := ∫ x, addressLogContraction side x ∂ν
      0 ≤ h ∧ 0 < χ ∧
        ∀ᵐ y ∂μ, Tendsto (Harmonic.localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (h/χ)) := by
  obtain ⟨ν, hν, hνErg, hνPow, hνroot, hrootν⟩ :=
    exists_ergodic_addressLaw_of_powerComparison root hC ha hpow
  let := hν
  have hbound := stationary_marginal_le_envelope root ν hC ha hνPow
  have htail : (∑' j : ℕ, ∑' b : ι, min (ν {x | x 0 = b})
      (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞ :=
    (tsum_le_tsum fun j => tsum_le_tsum fun b => min_le_min (hbound b) le_rfl)
      |>.trans_lt moments.information
  have hq₀ : 0 < q := by
    obtain ⟨x, _⟩ := (ae_of_all ν fun x : ℕ → ι => hside (x 0)).exists
    exact ((hside (x 0)).1).trans_le (hside (x 0)).2
  exact ⟨ν, hν, hνErg, hνPow, hνroot, hrootν,
    ae_localDimension_of_stationary_addressLaw root ν μ K hνErg hνroot hrootν hq₀ hq
      (ae_of_all ν fun x => hside (x 0)) htail
      (integrable_addressLogContraction root ν hq hside hbound moments) B⟩

end ExactDimension

/-- The actual finite-pole Brownian exit law restricted to a positive-mass
aperture and normalized by its mass. -/
noncomputable def harmonicApertureMeasure {d : ℕ} (D : Set (Harmonic.Ambient d))
    (p : Harmonic.Ambient d) (A : Set (Harmonic.Ambient d)) : Measure (Harmonic.Ambient d) :=
  (Harmonic.harmonicMeasure D p A)⁻¹ • (Harmonic.harmonicMeasure D p).restrict A

/-- Local dimension of the normalized Brownian aperture law obtained from a
metric coding, uniform future comparison, and a cylinder ball trap. -/
theorem ae_harmonicAperture_localDimension {ι : Type*}
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {d : ℕ} (D : Set (Harmonic.Ambient d)) (p : Harmonic.Ambient d)
    (A : Set (Harmonic.Ambient d)) (hA : Harmonic.harmonicMeasure D p A ≠ 0)
    (root : Measure (ℕ → ι)) [IsProbabilityMeasure root]
    (K : AddressMetricCoding root (harmonicApertureMeasure D p A))
    {C a q : ℝ} {side : ι → ℝ}
    (hC : 0 < C) (ha : 0 < a) (hq : q < 1)
    (hside : ∀ b, 0 < side b ∧ side b ≤ q)
    (hpow : AddressPowerComparison root root C a)
    (moments : AddressMarginalMoments root C a side) (B : AddressBallTrap K side) :
    ∃ ν : Measure (ℕ → ι), IsProbabilityMeasure ν ∧ Ergodic (addressShift 1) ν ∧
      AddressPowerComparison ν root C a ∧ ν ≪ root ∧ root ≪ ν ∧
      let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
      let χ := ∫ x, addressLogContraction side x ∂ν
      0 ≤ h ∧ 0 < χ ∧
        ∀ᵐ y ∂harmonicApertureMeasure D p A,
          Tendsto (Harmonic.localDimensionQuotient (harmonicApertureMeasure D p A) y)
            (𝓝[>] 0) (𝓝 (h/χ)) := by
  let : IsFiniteMeasure (Harmonic.harmonicMeasure D p) := harmonicMeasure_finite D p
  let : IsProbabilityMeasure (harmonicApertureMeasure D p A) := by
    rw [isProbabilityMeasure_iff, harmonicApertureMeasure, smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hA (measure_ne_top _ _)
  exact ae_localDimension_of_addressPowerComparison root _ K hC ha hq hside hpow moments B

end ABG5
