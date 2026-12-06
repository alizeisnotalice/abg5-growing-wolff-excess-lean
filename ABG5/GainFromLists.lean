module

public import ABG5.ScoreContinuity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace ABG5

open Filter Function MeasureTheory Set
open scoped ENNReal BigOperators Topology

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

omit [Countable ι] in
private theorem measurable_firstLetter (i : ι) : MeasurableSet {x : ℕ → ι | x 0 = i} :=
  (measurable_pi_apply (X := fun _ : ℕ => ι) 0) (measurableSet_singleton i)

private theorem hasSum_real_atoms {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Z] [MeasurableSingletonClass Z] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Y → Z} (hf : Measurable f) : HasSum (fun i => ν.real (f ⁻¹' {i})) 1 := by
  let μ := ν.map f
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hint : Integrable (fun _ : Z => (1 : ℝ))
      (Measure.sum fun i => μ {i} • Measure.dirac i) := by
    rw [Measure.sum_smul_dirac]
    exact integrable_const 1
  have hs := hasSum_integral_measure hint
  rw [Measure.sum_smul_dirac] at hs
  have hs' : HasSum (fun i => μ.real {i}) 1 := by
    simpa [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul] using hs
  simpa only [μ, map_measureReal_apply hf (measurableSet_singleton _)] using hs'

omit [Countable ι] in
private theorem firstLetter_finset_mass (ν : Measure (ℕ → ι)) [IsFiniteMeasure ν]
    (S : Finset ι) : ν.real {x | x 0 ∈ S} = ∑ i ∈ S, ν.real {x | x 0 = i} := by
  have hEq : {x : ℕ → ι | x 0 ∈ S} = ⋃ i ∈ S, {x | x 0 = i} := by
    ext x
    simp
  rw [hEq]
  exact measureReal_biUnion_finset (fun i _ j _ hij => disjoint_left.mpr
    (fun _ hi hj => hij (hi.symm.trans hj))) (fun i _ => measurable_firstLetter i)

omit [Countable ι] in
/-- Every positive stationary history inherits the root's small-list bound for
its next letter with the same comparison exponent and constant. -/
theorem conditional_nextLetter_list_bound (root μ : Measure (ℕ → ι)) [IsFiniteMeasure root]
    [IsProbabilityMeasure μ] {C a ε : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hpow : AddressPowerComparison μ root C a) {k : ℕ}
    (hlist : ∀ S : Finset ι, S.card ≤ k → root.real {x | x 0 ∈ S} ≤ ε)
    {n : ℕ} (w : Fin n → ι) (hw : μ (addressCylinder w) ≠ 0)
    (S : Finset ι) (hS : S.card ≤ k) :
    (addressFutureLaw μ w).real {x | x 0 ∈ S} ≤ C * ε ^ a := by
  have hE : MeasurableSet {x : ℕ → ι | x 0 ∈ S} :=
    (measurable_pi_apply (X := fun _ : ℕ => ι) 0) S.finite_toSet.measurableSet
  exact ((hpow n w hw _ hE).1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg (hlist S hS) ha) hC)

/-- Finite entropy of the first letter entails summability of the actual
entropy series of every finite block. -/
theorem summable_addressBlockEntropy_of_firstLetterEntropy (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ)
    (hent : Summable fun i : ι => Real.negMulLog (μ.real {x | x 0 = i})) (n : ℕ) :
    Summable fun w : Fin n → ι => Real.negMulLog (μ.real (addressCylinder w)) := by
  obtain ⟨hg, G, hG, hdom⟩ := addressInformation_integrable_envelope_of_marginal_tail μ hstat
    (finite_addressInformation_marginal_tail_of_entropy μ hent)
  have hint (j : ℕ) : Integrable (addressConditionalInformation μ j) μ := by
    have hi := hG.mono' (((measurable_addressConditionalInformation μ j).sub
      (measurable_addressInfiniteConditionalInformation μ)).aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hdom j)
    exact (hi.add hg).congr (.of_forall fun x => sub_add_cancel _ _)
  have hsum : Integrable (addressInformation μ n) μ := by
    refine (integrable_finsetSum (Finset.range n) (fun j _ =>
      (hstat.iterate j).integrable_comp_of_integrable (hint (n-1-j)))).congr ?_
    exact .of_forall fun x => (addressInformation_eq_reverse_sum μ n x).symm
  let ν := μ.map (addressPrefix n)
  let f (w : Fin n → ι) := -Real.log (μ.real (addressCylinder w))
  have hf : Measurable f := measurable_of_countable f
  have hfint : Integrable f ν := (integrable_map_measure hf.aestronglyMeasurable
    (measurable_addressPrefix n).aemeasurable).mpr hsum
  have hν (w : Fin n → ι) : ν.real {w} = μ.real (addressCylinder w) :=
    map_measureReal_apply (measurable_addressPrefix n) (measurableSet_singleton w)
  have hfn (w : Fin n → ι) : 0 ≤ f w :=
    neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg measureReal_le_one)
  rw [← Measure.sum_smul_dirac (μ := ν), integrable_sum_dirac_iff (fun w => measure_ne_top ν {w})] at hfint
  simpa only [← measureReal_def, hν, Real.norm_of_nonneg (hfn _), f,
    mul_neg, Real.negMulLog_eq_neg] using hfint

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private theorem addressCylinder_snoc {n : ℕ} (w : Fin n → ι) (i : ι) :
    addressCylinder (Fin.snoc w i) = addressShift n ⁻¹' {x | x 0 = i} ∩ addressCylinder w := by
  ext x
  change (addressPrefix (n+1) x = Fin.snoc w i) ↔ (x (n+0) = i ∧ addressPrefix n x = w)
  simp only [Nat.add_zero]
  constructor
  · intro h
    refine ⟨?_, funext fun j => ?_⟩
    · simpa [addressPrefix] using congrFun h (Fin.last n)
    · simpa [addressPrefix] using congrFun h j.castSucc
  · rintro ⟨hi, h⟩
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [addressPrefix] using hi
    · simpa [addressPrefix] using congrFun h j

/-- An entropy lower bound for each positive prefix gives an increment bound
for the unnormalized block entropies. -/
theorem addressBlockEntropy_increment_of_conditional_list_bound (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (ε : ℝ) (n : ℕ)
    (hprev : Summable fun w : Fin n → ι => Real.negMulLog (μ.real (addressCylinder w)))
    (hnext : Summable fun w : Fin (n+1) → ι => Real.negMulLog (μ.real (addressCylinder w)))
    (hlist : ∀ w : Fin n → ι, μ (addressCylinder w) ≠ 0 → ∀ S : Finset ι, S.card ≤ k →
      (addressFutureLaw μ w).real {x | x 0 ∈ S} ≤ ε) :
    addressBlockEntropy μ n + (1-ε) * Real.log k ≤ addressBlockEntropy μ (n+1) := by
  classical
  let p (w : Fin n → ι) := μ.real (addressCylinder w)
  let q (w : Fin n → ι) (i : ι) := (addressFutureLaw μ w).real {x | x 0 = i}
  let r (w : Fin n → ι) (i : ι) := μ.real (addressCylinder (Fin.snoc w i))
  let L := (1-ε) * Real.log k
  let e : ((Fin n → ι) × ι) ≃ (Fin (n+1) → ι) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ι))
  have he (w : (Fin n → ι) × ι) : e w = Fin.snoc w.1 w.2 := rfl
  have hpn (w) : 0 ≤ p w := ENNReal.toReal_nonneg
  have hpn' (w) : p w ≤ 1 := measureReal_le_one
  have hpsum : HasSum p 1 := hasSum_real_atoms μ (measurable_addressPrefix n)
  have hrn (w : (Fin n → ι) × ι) : 0 ≤ Real.negMulLog (r w.1 w.2) :=
    Real.negMulLog_nonneg ENNReal.toReal_nonneg measureReal_le_one
  have hrsum : Summable (fun w : (Fin n → ι) × ι => Real.negMulLog (r w.1 w.2)) := by
    exact e.summable_iff.mpr hnext
  obtain ⟨hsrows, hstot⟩ := (summable_prod_of_nonneg hrn).mp hrsum
  have hfact (w) (i) : r w i = p w * q w i := by
    change μ.real (addressCylinder (Fin.snoc w i)) = p w * (addressFutureLaw μ w).real {x | x 0 = i}
    rw [addressCylinder_snoc, addressFutureLaw_real_apply μ w (measurable_firstLetter i)]
    change μ.real (addressShift n ⁻¹' {x | x 0 = i} ∩ addressCylinder w) =
      p w * (μ.real (addressShift n ⁻¹' {x | x 0 = i} ∩ addressCylinder w) / p w)
    by_cases hw : p w = 0
    · have hz : μ.real (addressShift n ⁻¹' {x | x 0 = i} ∩ addressCylinder w) ≤ p w :=
        measureReal_mono inter_subset_right
      rw [hw] at hz
      rw [hw, zero_mul]
      exact le_antisymm hz ENNReal.toReal_nonneg
    · field_simp
  have hrow (w) : Real.negMulLog (p w) + p w * L ≤ ∑' i, Real.negMulLog (r w i) := by
    by_cases hw : μ (addressCylinder w) = 0
    · have hp0 : p w = 0 := by simp [p, measureReal_def, hw]
      simpa only [hp0, Real.negMulLog_zero, zero_mul, add_zero] using
        tsum_nonneg (fun i => hrn (w,i))
    let := isProbabilityMeasure_addressFutureLaw μ w hw
    have hp : 0 < p w := ENNReal.toReal_pos hw (measure_ne_top _ _)
    have hqn (i) : 0 ≤ q w i := ENNReal.toReal_nonneg
    have hq1 (i) : q w i ≤ 1 := measureReal_le_one
    have hqsum : HasSum (q w) 1 := hasSum_real_atoms (addressFutureLaw μ w) (measurable_pi_apply 0)
    have hnq (i) : 0 ≤ Real.negMulLog (q w i) := Real.negMulLog_nonneg (hqn i) (hq1 i)
    have hsplit (i) : Real.negMulLog (r w i) =
        q w i * Real.negMulLog (p w) + p w * Real.negMulLog (q w i) :=
      (congrArg Real.negMulLog (hfact w i)).trans (Real.negMulLog_mul _ _)
    have hqent : Summable fun i => Real.negMulLog (q w i) := by
      refine Summable.of_nonneg_of_le hnq (fun i => ?_) ((hsrows w).div_const (p w))
      rw [le_div_iff₀ hp]
      rw [hsplit, mul_comm (Real.negMulLog (q w i))]
      linarith [mul_nonneg (hqn i) (Real.negMulLog_nonneg (hpn w) (hpn' w))]
    have hlow : L ≤ ∑' i, Real.negMulLog (q w i) := by
      apply entropy_of_list_bound (q w) hqn hqsum hqent hk
      intro S hS
      exact (firstLetter_finset_mass (addressFutureLaw μ w) S).symm ▸ hlist w hw S hS
    simp_rw [hsplit]
    rw [((hqsum.summable.mul_right _).tsum_add (hqent.mul_left _)), tsum_mul_right, tsum_mul_left,
      hqsum.tsum_eq, one_mul]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlow hp.le)
  have hsum := (hprev.add (hpsum.summable.mul_right L)).tsum_le_tsum hrow hstot
  rw [(hprev.tsum_add (hpsum.summable.mul_right L)), tsum_mul_right, hpsum.tsum_eq, one_mul] at hsum
  have heq : (∑' w : (Fin n → ι) × ι, Real.negMulLog (r w.1 w.2)) = addressBlockEntropy μ (n+1) :=
    by simpa only [he, r, addressBlockEntropy] using
      e.tsum_eq (fun w : Fin (n+1) → ι => Real.negMulLog (μ.real (addressCylinder w)))
  rw [← hrsum.tsum_prod, heq] at hsum
  exact hsum

/-- After the first-letter list bound is transferred to all past histories,
the statewise entropy increments sum to a lower bound for the true rate. -/
theorem addressEntropyRate_ge_of_root_list_bound (root μ : Measure (ℕ → ι)) [IsFiniteMeasure root]
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ)
    (hent : Summable fun i : ι => Real.negMulLog (μ.real {x | x 0 = i}))
    {C a ε : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hpow : AddressPowerComparison μ root C a)
    {k : ℕ} (hk : 0 < k)
    (hlist : ∀ S : Finset ι, S.card ≤ k → root.real {x | x 0 ∈ S} ≤ ε) :
    (1-C * ε ^ a) * Real.log k ≤ ∫ x, addressInfiniteConditionalInformation μ x ∂μ := by
  let L := (1-C * ε ^ a) * Real.log k
  have hb := summable_addressBlockEntropy_of_firstLetterEntropy μ hstat hent
  have hbound (n : ℕ) : (n : ℝ) * L ≤ addressBlockEntropy μ n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact tsum_nonneg fun _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg measureReal_le_one
    | succ n ih =>
      have hincr := addressBlockEntropy_increment_of_conditional_list_bound μ hk (C * ε ^ a) n
        (hb n) (hb (n+1)) (fun w hw S hS => conditional_nextLetter_list_bound root μ hC ha hpow hlist w hw S hS)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih (le_refl L)).trans hincr
  apply ge_of_tendsto (tendsto_addressBlockEntropy_of_finite_entropy μ hstat hent)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using hbound n)

section LogContraction

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem octadic_terminal_side_bounds (age : ι → ℕ) (side : ι → ℝ) (m : ℕ) {L : ℝ}
    (hL : 0 < L) (hside : ∀ i, side i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age i : ℝ)))
    (i : ι) : 0 < side i ∧ side i ≤ L⁻¹ := by
  rw [hside]
  refine ⟨by positivity, ?_⟩
  have hpw : (8 : ℝ) ^ (-(m : ℝ) - (age i : ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (8 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) (age i)])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpw (inv_nonneg.mpr hL.le)

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- A uniform root age bound gives a stationary age bound with geometric
ratio raised to the address comparison exponent. -/
theorem firstLetter_age_tail_of_powerComparison (root μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (age : ι → ℕ) (hage : Measurable age) {C a B ρ : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hpow : AddressPowerComparison μ root C a)
    (htail : ∀ j : ℕ, root.real {x | j < age (x 0)} ≤ B * ρ ^ j) (j : ℕ) :
    μ.real {x | j < age (x 0)} ≤ (C * B ^ a) * (ρ ^ a) ^ j := by
  let w : Fin 0 → ι := Fin.elim0
  have hw : addressCylinder w = univ := by
    ext x
    simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    funext i
    exact Fin.elim0 i
  have hmass : μ (addressCylinder w) ≠ 0 := by simp [hw]
  have hfuture : addressFutureLaw μ w = μ := by
    rw [addressFutureLaw, hw, addressShift_eq_iterate]
    simp
  let E : Set (ℕ → ι) := {x | j < age (x 0)}
  have hE : MeasurableSet E :=
    (hage.comp (measurable_pi_apply 0)) (measurableSet_Ioi (a := j))
  have hbound := (hpow 0 w hmass E hE).1
  rw [hfuture] at hbound
  calc
    μ.real E ≤ C * (root.real E) ^ a := hbound
    _ ≤ C * (B * ρ ^ j) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg (htail j) ha.le) hC
    _ = (C * B ^ a) * (ρ ^ a) ^ j := by
      rw [Real.mul_rpow hB (pow_nonneg hρ j), Real.rpow_pow_comm hρ, mul_assoc]

/-- The mean of the discrete first-letter scale overshoot is bounded by the
sum of the geometric tail, with no finiteness restriction on the alphabet. -/
theorem firstLetter_age_mean_le_of_geometric_tail (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (age : ι → ℕ) {B ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (htail : ∀ j : ℕ, μ.real {x | j < age (x 0)} ≤ B * ρ ^ j) :
    Integrable (fun x => (age (x 0) : ℝ)) μ ∧
      (∫ x, (age (x 0) : ℝ) ∂μ) ≤ B * (1-ρ)⁻¹ := by
  classical
  let A (x : ℕ → ι) := age (x 0)
  let E (j : ℕ) : Set (ℕ → ι) := {x | j < A x}
  have hA : Measurable A := (measurable_of_countable age).comp (measurable_pi_apply 0)
  have hE (j) : MeasurableSet (E j) := hA (measurableSet_Ioi (a := j))
  have haq : Measurable (fun x => (A x : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hA
  have hexpand (x : ℕ → ι) : (A x : ℝ≥0∞) = ∑' j : ℕ, (E j).indicator (fun _ => 1) x := by
    rw [tsum_eq_sum (s := Finset.range (A x)) (fun j hj => by
      simp [E, Finset.mem_range] at hj ⊢
      exact hj)]
    calc
      _ = ∑ _j ∈ Finset.range (A x), (1 : ℝ≥0∞) := by simp
      _ = _ := Finset.sum_congr rfl (fun j hj =>
        (indicator_of_mem (show x ∈ E j from Finset.mem_range.mp hj) (fun _ => (1 : ℝ≥0∞))).symm)
  have hlin : (∫⁻ x, (A x : ℝ≥0∞) ∂μ) = ∑' j : ℕ, μ (E j) := by
    simp_rw [hexpand]
    rw [lintegral_tsum (fun j => (measurable_const.indicator (hE j)).aemeasurable)]
    exact tsum_congr fun j => by rw [lintegral_indicator_const (hE j), one_mul]
  obtain ⟨hsum, hmean⟩ := overshoot_tail_sum (fun j => μ.real (E j)) hρ₀ hρ₁
    (fun _ => ENNReal.toReal_nonneg) htail
  have hc : (∑' j, μ (E j)) = ENNReal.ofReal (∑' j, μ.real (E j)) := by
    change _ = ENNReal.ofReal (∑' j, (μ (E j)).toReal)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
    exact tsum_congr fun j => (ENNReal.ofReal_toReal (measure_ne_top μ (E j))).symm
  have hfin : (∫⁻ x, (A x : ℝ≥0∞) ∂μ) ≠ ∞ := by rw [hlin, hc]; exact ENNReal.ofReal_ne_top
  refine ⟨by simpa using integrable_toReal_of_lintegral_ne_top haq.aemeasurable hfin, ?_⟩
  have hi := integral_toReal (μ := μ) haq.aemeasurable (Filter.Eventually.of_forall fun x => (ENNReal.natCast_lt_top (A x)))
  have hsum₀ : 0 ≤ ∑' j, μ.real (E j) := tsum_nonneg fun _ => ENNReal.toReal_nonneg
  rw [hlin, hc, ENNReal.toReal_ofReal hsum₀] at hi
  rw [← hi] at hmean
  simpa only [ENNReal.toReal_natCast, A] using hmean

/-- For an octadic terminal side `L⁻¹ * 8^(-(m+age))`, the expected logarithmic
contraction is finite, positive and at most `m log 8 + log L` plus the
geometric mean overshoot times `log 8`. -/
theorem addressLogContraction_le_of_octadic_age (μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ]
    (age : ι → ℕ) (side : ι → ℝ) (m : ℕ) {L B ρ : ℝ} (hL : 1 < L)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hside : ∀ i, side i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age i : ℝ)))
    (htail : ∀ j : ℕ, μ.real {x | j < age (x 0)} ≤ B * ρ ^ j) :
    Integrable (addressLogContraction side) μ ∧
      0 < (∫ x, addressLogContraction side x ∂μ) ∧
      (∫ x, addressLogContraction side x ∂μ) ≤
        (m : ℝ) * Real.log 8 + Real.log L + Real.log 8 * B * (1-ρ)⁻¹ := by
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  obtain ⟨ha, hmean⟩ := firstLetter_age_mean_le_of_geometric_tail μ age hρ₀ hρ₁ htail
  have hf (x : ℕ → ι) : addressLogContraction side x =
      (m : ℝ) * Real.log 8 + Real.log L + Real.log 8 * (age (x 0) : ℝ) := by
    rw [addressLogContraction, hside, Real.log_mul (inv_ne_zero hL₀.ne') (Real.rpow_pos_of_pos h8 _).ne',
      Real.log_inv, Real.log_rpow h8]
    ring
  have hi : (∫ x, addressLogContraction side x ∂μ) =
      (m : ℝ) * Real.log 8 + Real.log L + Real.log 8 * (∫ x, (age (x 0) : ℝ) ∂μ) := by
    simp_rw [hf]
    rw [integral_add (integrable_const _) (ha.const_mul _), integral_const_mul, integral_const]
    simp
  refine ⟨((integrable_const _).add (ha.const_mul _)).congr (.of_forall fun x => (hf x).symm), ?_, ?_⟩
  · rw [hi]
    have hn : 0 ≤ ∫ x, (age (x 0) : ℝ) ∂μ := integral_nonneg fun _ => Nat.cast_nonneg _
    have hm := mul_nonneg (Nat.cast_nonneg m) hlog8.le
    have ha := mul_nonneg hlog8.le hn
    linarith [Real.log_pos hL]
  · rw [hi, mul_assoc (Real.log 8) B]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmean hlog8.le)


/-- The root age event is transferred as a whole to the stationary law,
giving integrability and the logarithmic mean bound for that law. -/
theorem stationary_addressLogContraction_le_of_octadic_root_tail
    (root ν : Measure (ℕ → ι)) [IsProbabilityMeasure ν]
    (age : ι → ℕ) (side : ι → ℝ) (m : ℕ) {L C a B ρ : ℝ}
    (hL : 1 < L) (hC : 0 ≤ C) (ha : 0 < a) (hB : 0 ≤ B) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hpow : AddressPowerComparison ν root C a)
    (hside : ∀ i, side i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age i : ℝ)))
    (htail : ∀ j : ℕ, root.real {x | j < age (x 0)} ≤ B * ρ ^ j) :
    Integrable (addressLogContraction side) ν ∧
      0 < (∫ x, addressLogContraction side x ∂ν) ∧
      (∫ x, addressLogContraction side x ∂ν) ≤
        (m : ℝ) * Real.log 8 + Real.log L + Real.log 8 * (C * B ^ a) * (1-ρ ^ a)⁻¹ := by
  have hρa : ρ ^ a < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hρ₀ hρ₁ ha
  exact addressLogContraction_le_of_octadic_age ν age side m hL (Real.rpow_nonneg hρ₀ _) hρa
    hside (firstLetter_age_tail_of_powerComparison root ν age (measurable_of_countable _)
      hC ha hB hρ₀ hpow htail)

end LogContraction

section OctadicScale

/-- The coarse width is the depth-`m` octadic side, enlarged by
`8^⌊√m⌋` for the shell coupling. -/
noncomputable def octadicCoarseSide (L : ℝ) (m : ℕ) : ℝ :=
  L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) + (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ))

/-- The intended size of a terminal-site list at the coarse width. -/
noncomputable def octadicListLength (L d : ℝ) (m : ℕ) : ℕ :=
  ⌊(octadicCoarseSide L m) ^ (-d)⌋₊

private theorem floor_sqrt_div_nat_tendsto_zero :
    Tendsto (fun m : ℕ => (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have ht : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    rw [pow_two] at he
    calc
      _ = Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        field_simp
      _ = _ := by rw [he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun m => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun m => div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))

private theorem tendsto_log_floor_div_nat {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop atTop) (hc : Tendsto (fun m => Real.log (u m) / (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m => Real.log (⌊u m⌋₊ : ℝ) / (m : ℝ)) atTop (𝓝 c) := by
  have hr : Tendsto (fun m => (⌊u m⌋₊ : ℝ) / u m) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hu
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at hlog
  have he := hlog.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hc.add he
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop.mp hu 1)] with m hm
  have hp : 0 < u m := zero_lt_one.trans_le hm
  have hfloor : (0 : ℝ) < ⌊u m⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hm)
  rw [Function.comp_apply, Real.log_div hfloor.ne' hp.ne', ← add_div]
  ring

private theorem octadic_inverse_power_limits {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Tendsto (fun m => (octadicCoarseSide L m) ^ (-d)) atTop atTop ∧
      Tendsto (fun m => Real.log ((octadicCoarseSide L m) ^ (-d)) / (m : ℝ)) atTop
        (𝓝 (d * Real.log 8)) := by
  let u (m : ℕ) := (octadicCoarseSide L m) ^ (-d)
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hs (m : ℕ) : 0 < octadicCoarseSide L m :=
    mul_pos (inv_pos.mpr hL) (Real.rpow_pos_of_pos h8 _)
  have hp (m : ℕ) : 0 < u m := Real.rpow_pos_of_pos (hs m) _
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m => Real.log (u m) / (m : ℝ)) atTop (𝓝 (d * Real.log 8)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub floor_sqrt_div_nat_tendsto_zero).const_mul
      (d * Real.log 8) |>.add ((tendsto_const_nhds (x := d * Real.log L)).div_atTop hcast)
    rw [sub_zero, mul_one, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    change _ = Real.log ((octadicCoarseSide L m) ^ (-d)) / (m : ℝ)
    rw [Real.log_rpow (hs m), octadicCoarseSide, Real.log_mul (inv_ne_zero hL.ne')
      (Real.rpow_pos_of_pos h8 _).ne', Real.log_inv, Real.log_rpow h8]
    field_simp
    ring
  have hc : 0 < d * Real.log 8 / 2 := by positivity
  have ht : Tendsto (fun m : ℕ => (d * Real.log 8 / 2) * (m : ℝ)) atTop atTop :=
    hcast.const_mul_atTop hc
  have hl : Tendsto (fun m => Real.log (u m)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    have hlt : d * Real.log 8 / 2 < d * Real.log 8 := by linarith [mul_pos hd hlog8]
    filter_upwards [(tendsto_order.mp hlog).1 _ hlt, eventually_gt_atTop (0 : ℕ)] with m hm hm₀
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm₀)).mp hm.le
  exact ⟨(Real.tendsto_exp_atTop.comp hl).congr (fun m => Real.exp_log (hp m)), hlog⟩

/-- The octadic floor has no asymptotic cost. The shell enlargement contributes
only `O(√m)` to the logarithm, and a fixed overshoot bound contributes `O(1)`
to the denominator. -/
theorem tendsto_octadic_log_listLength_div_contraction {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (K : ℝ) : Tendsto (fun m : ℕ => Real.log (octadicListLength L d m : ℝ) /
      ((m : ℝ) * Real.log 8 + Real.log L + K)) atTop (𝓝 d) := by
  obtain ⟨hu, hc⟩ := octadic_inverse_power_limits hL hd
  have hn := tendsto_log_floor_div_nat hu hc
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun m : ℕ => ((m : ℝ) * Real.log 8 + Real.log L + K) / (m : ℝ))
      atTop (𝓝 (Real.log 8)) := by
    have h := (tendsto_const_nhds (x := Real.log 8)).add
      ((tendsto_const_nhds (x := Real.log L + K)).div_atTop hcast)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp
    ring
  have h := hn.div hden hlog8.ne'
  rw [mul_div_cancel_right₀ _ hlog8.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  change (Real.log (octadicListLength L d m : ℝ) / (m : ℝ)) /
    (((m : ℝ) * Real.log 8 + Real.log L + K) / (m : ℝ)) = _
  rw [div_div_div_cancel_right₀ hm']

end OctadicScale

/-- The statistical input to excess transfer gives the desired rate ratio at
all sufficiently large octadic depths. The input list bound and age tail are
for the repeated root, so they can be established by a physical coupling. -/
theorem eventually_address_rate_ratio_gt_of_indexed_octadic_inputs
    {I : ℕ → Type*} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
    [∀ m, MeasurableSingletonClass (I m)]
    (root μ : ∀ m, ProbabilityMeasure (ℕ → I m))
    (age : ∀ m, I m → ℕ) (side : ∀ m, I m → ℝ)
    (hstat : ∀ m, MeasurePreserving (addressShift 1) (μ m : Measure (ℕ → I m)) (μ m : Measure (ℕ → I m)))
    (hent : ∀ m, Summable fun i : I m => Real.negMulLog ((μ m : Measure (ℕ → I m)).real {x | x 0 = i}))
    {L d C a B ρ ε target : ℝ} (hL : 1 < L) (hd : 0 < d) (hC : 0 ≤ C) (ha : 0 < a)
    (hB : 0 ≤ B) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hpow : ∀ m, AddressPowerComparison (μ m : Measure (ℕ → I m)) (root m : Measure (ℕ → I m)) C a)
    (hside : ∀ m i, side m i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age m i : ℝ)))
    (htail : ∀ m j : ℕ, (root m : Measure (ℕ → I m)).real {x | j < age m (x 0)} ≤ B * ρ ^ j)
    (hlist : ∀ᶠ m in atTop, ∀ S : Finset (I m), S.card ≤ octadicListLength L d m →
      (root m : Measure (ℕ → I m)).real {x | x 0 ∈ S} ≤ ε)
    (hfactor : 0 ≤ 1-C * ε ^ a) (htarget : target < (1-C * ε ^ a) * d) :
    ∀ᶠ m in atTop, target <
      (∫ x, addressInfiniteConditionalInformation (μ m : Measure (ℕ → I m)) x ∂(μ m : Measure (ℕ → I m))) /
      (∫ x, addressLogContraction (side m) x ∂(μ m : Measure (ℕ → I m))) := by
  let K := Real.log 8 * (C * B ^ a) * (1-ρ ^ a)⁻¹
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hlim := (tendsto_octadic_log_listLength_div_contraction hL₀ hd K).const_mul (1-C * ε ^ a)
  have hsmall := (tendsto_order.mp hlim).1 _ htarget
  obtain ⟨hsize, _⟩ := octadic_inverse_power_limits hL₀ hd
  filter_upwards [hlist, hsmall, tendsto_atTop.mp hsize 1] with m hlistm hsmallm hm
  let U : Measure (ℕ → I m) := μ m
  let V : Measure (ℕ → I m) := root m
  let : IsProbabilityMeasure U := (μ m).property
  let : IsProbabilityMeasure V := (root m).property
  have hk : 0 < octadicListLength L d m := Nat.floor_pos.mpr hm
  have hχ := stationary_addressLogContraction_le_of_octadic_root_tail V U (age m) (side m) m
    hL hC ha hB hρ₀ hρ₁ (hpow m) (hside m) (htail m)
  have hrate := addressEntropyRate_ge_of_root_list_bound V U (hstat m) (hent m) hC ha.le (hpow m) hk hlistm
  have hnum : 0 ≤ (1-C * ε ^ a) * Real.log (octadicListLength L d m : ℝ) :=
    mul_nonneg hfactor (Real.log_nonneg (by exact_mod_cast hk))
  change target < (∫ x, addressInfiniteConditionalInformation U x ∂U) /
    (∫ x, addressLogContraction (side m) x ∂U)
  calc
    target < (1-C * ε ^ a) * (Real.log (octadicListLength L d m : ℝ) /
        ((m : ℝ) * Real.log 8 + Real.log L + K)) := hsmallm
    _ = ((1-C * ε ^ a) * Real.log (octadicListLength L d m : ℝ)) /
        ((m : ℝ) * Real.log 8 + Real.log L + K) := (mul_div_assoc _ _ _).symm
    _ ≤ ((1-C * ε ^ a) * Real.log (octadicListLength L d m : ℝ)) /
        (∫ x, addressLogContraction (side m) x ∂U) :=
      div_le_div_of_nonneg_left hnum hχ.2.1 hχ.2.2
    _ ≤ _ := div_le_div_of_nonneg_right hrate hχ.2.1.le

/-- Fixed-alphabet specialization of the octadic rate comparison. -/
theorem eventually_address_rate_ratio_gt_of_octadic_inputs
    (root μ : ℕ → ProbabilityMeasure (ℕ → ι)) (age : ℕ → ι → ℕ) (side : ℕ → ι → ℝ)
    (hstat : ∀ m, MeasurePreserving (addressShift 1) (μ m : Measure (ℕ → ι)) (μ m : Measure (ℕ → ι)))
    (hent : ∀ m, Summable fun i : ι => Real.negMulLog ((μ m : Measure (ℕ → ι)).real {x | x 0 = i}))
    {L d C a B ρ ε target : ℝ} (hL : 1 < L) (hd : 0 < d) (hC : 0 ≤ C) (ha : 0 < a)
    (hB : 0 ≤ B) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hpow : ∀ m, AddressPowerComparison (μ m : Measure (ℕ → ι)) (root m : Measure (ℕ → ι)) C a)
    (hside : ∀ m i, side m i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age m i : ℝ)))
    (htail : ∀ m j : ℕ, (root m : Measure (ℕ → ι)).real {x | j < age m (x 0)} ≤ B * ρ ^ j)
    (hlist : ∀ᶠ m in atTop, ∀ S : Finset ι, S.card ≤ octadicListLength L d m →
      (root m : Measure (ℕ → ι)).real {x | x 0 ∈ S} ≤ ε)
    (hfactor : 0 ≤ 1-C * ε ^ a) (htarget : target < (1-C * ε ^ a) * d) :
    ∀ᶠ m in atTop, target <
      (∫ x, addressInfiniteConditionalInformation (μ m : Measure (ℕ → ι)) x ∂(μ m : Measure (ℕ → ι))) /
      (∫ x, addressLogContraction (side m) x ∂(μ m : Measure (ℕ → ι))) :=
  eventually_address_rate_ratio_gt_of_indexed_octadic_inputs (I := fun _ ↦ ι)
    root μ age side hstat hent hL hd hC ha hB hρ₀ hρ₁ hpow hside htail hlist hfactor htarget

/-- The target `D - η` can be reached by choosing the lost exponent and
the root list tolerance small enough. -/
theorem exists_octadic_list_loss_parameters {D e η C a : ℝ}
    (hD : 0 < D) (he : 0 < e) (hη : 0 < η) (ha : 0 < a) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < e ∧ 0 < D - δ ∧ 0 < ε ∧ ε < 1 ∧
      0 ≤ 1-C * ε ^ a ∧ D-η < (1-C * ε ^ a) * (D-δ) := by
  let δ := min e (min D η) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδe : δ < e := by
    have hh := min_le_left e (min D η)
    dsimp [δ]
    linarith
  have hδD : δ < D := by
    have hh := (min_le_right e (min D η)).trans (min_le_left D η)
    dsimp [δ]
    linarith
  have hδη : δ < η := by
    have hh := (min_le_right e (min D η)).trans (min_le_right D η)
    dsimp [δ]
    linarith
  have hpow0 : Tendsto (fun t : ℝ => t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_rpow_const ha.le).continuousAt (x := 0) |>.tendsto
    simpa only [Real.zero_rpow ha.ne'] using h.mono_left nhdsWithin_le_nhds
  have hfac := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow0.const_mul C)
  rw [mul_zero, sub_zero] at hfac
  have hlim := hfac.mul_const (D-δ)
  rw [one_mul] at hlim
  have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have htarget : D-η < D-δ := by linarith
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 < t ∧ t < 1 ∧ 0 ≤ 1-C*t^a ∧ D-η < (1-C*t^a)*(D-δ) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)), hlt1,
      (tendsto_order.mp hfac).1 _ zero_lt_one, (tendsto_order.mp hlim).1 _ htarget]
      with t ht ht1 hf hl
    exact ⟨ht, ht1, hf.le, hl⟩
  obtain ⟨ε, hε, hε1, hfac', hgood'⟩ := hgood.exists
  exact ⟨δ, ε, hδ, hδe, sub_pos.mpr hδD, hε, hε1, hfac', hgood'⟩

end ABG5
