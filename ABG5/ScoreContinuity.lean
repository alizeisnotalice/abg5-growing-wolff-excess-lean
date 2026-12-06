module

public import ABG5.AddressDimension
public import ABG5.EntropyDefect
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ABG5

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

private theorem summable_of_bin_budgets {ι : Type*} {f : ι → ℝ} (bin : ι → ℕ)
    {u : ℕ → ℝ} (hu : Summable u) (hf : ∀ i, 0 ≤ f i)
    (hbin : ∀ j, Summable (fun i : {i // bin i = j} => f i) ∧
      (∑' i : {i // bin i = j}, f i) ≤ u j) :
    Summable f ∧ (∑' i, f i) ≤ ∑' j, u j := by
  let e := Equiv.sigmaFiberEquiv bin
  have hnonneg (j : ℕ) : 0 ≤ ∑' i : {i // bin i = j}, f i := tsum_nonneg fun i => hf i
  have houter := Summable.of_nonneg_of_le hnonneg (fun j => (hbin j).2) hu
  have hes : Summable (fun a => f (e a)) :=
    (summable_sigma_of_nonneg (fun a => hf (e a))).mpr ⟨fun j => (hbin j).1, houter⟩
  refine ⟨e.summable_iff.mp hes, ?_⟩
  rw [← e.tsum_eq f, hes.tsum_sigma]
  exact houter.tsum_le_tsum (fun j => (hbin j).2) hu

/-- Nonnegative continuous terms with summable bin budgets give a continuous
sum. The bins may move with the parameter, provided a common finite set
contains every nonzero term from the first `n` bins. -/
theorem continuous_tsum_of_moving_bins {X ι : Type*} [TopologicalSpace X]
    (f : X → ι → ℝ) (bin : X → ι → ℕ) (sites : ℕ → Finset ι)
    (u : ℕ → ℝ) (hu : Summable u) (hf : ∀ x i, 0 ≤ f x i)
    (hcont : ∀ i, Continuous fun x => f x i)
    (hsmall : ∀ x n i, bin x i < n → i ∉ sites n → f x i = 0)
    (hbin : ∀ x j, Summable (fun i : {i // bin x i = j} => f x i) ∧
      (∑' i : {i // bin x i = j}, f x i) ≤ u j) :
    (∀ x, Summable (f x)) ∧ Continuous (fun x => ∑' i, f x i) := by
  classical
  have hs (x) := (summable_of_bin_budgets (bin x) hu (hf x) (hbin x)).1
  refine ⟨hs, TendstoUniformly.continuous (F := fun n x => ∑ i ∈ sites n, f x i) (p := atTop) ?_
    (Eventually.of_forall (fun n => continuous_finsetSum _ fun i _ => hcont i)).frequently⟩
  rw [Metric.tendstoUniformly_iff]
  have htail : Tendsto (fun n : ℕ => ∑' j : {j // j ∉ Finset.range n}, u j) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := ∑' j, u j) |>.sub hu.hasSum.tendsto_sum_nat
    rw [sub_self] at h
    exact h.congr fun n => by linarith [hu.sum_add_tsum_subtype_compl (Finset.range n)]
  intro ε hε
  filter_upwards [htail.eventually_lt_const hε] with n hn x
  let g := {i | i ∉ sites n}.indicator (f x)
  have hg (i) : 0 ≤ g i := indicator_nonneg (fun i _ => hf x i) _
  have hgf (i) : g i ≤ f x i := indicator_le_self' (fun i _ => hf x i) _
  let v := {j | j ∉ Finset.range n}.indicator u
  have hv : Summable v := hu.indicator _
  have hgv (j : ℕ) : Summable (fun i : {i // bin x i = j} => g i) ∧
      (∑' i : {i // bin x i = j}, g i) ≤ v j := by
    have hsg := Summable.of_nonneg_of_le (fun i : {i // bin x i = j} => hg i)
      (fun i => hgf i) (hbin x j).1
    refine ⟨hsg, ?_⟩
    by_cases hj : j ∈ Finset.range n
    · have hg0 (i : {i // bin x i = j}) : g i = 0 := by
        by_cases hi : i.val ∈ sites n
        · exact indicator_of_notMem (show i.val ∉ {a | a ∉ sites n} from not_not.mpr hi) _
        · exact (indicator_of_mem hi _).trans
            (hsmall x n i (i.2.trans_lt (Finset.mem_range.mp hj)) hi)
      rw [show v j = 0 from indicator_of_notMem (show j ∉ {a | a ∉ Finset.range n} from not_not.mpr hj) _]
      simp [hg0]
    · rw [show v j = u j from indicator_of_mem hj _]
      exact (hsg.tsum_le_tsum (fun (i : {i // bin x i = j}) => hgf i) (hbin x j).1).trans (hbin x j).2
  have hbound := (summable_of_bin_budgets (bin x) hv hg hgv).2
  have hg_eq : (∑' i, g i) = ∑' i : {i // i ∉ sites n}, f x i :=
    (tsum_subtype {i | i ∉ sites n} (f x)).symm
  have hv_eq : (∑' j, v j) = ∑' j : {j // j ∉ Finset.range n}, u j :=
    (tsum_subtype {j | j ∉ Finset.range n} u).symm
  have hsplit := (hs x).sum_add_tsum_subtype_compl (sites n)
  rw [Real.dist_eq, show (∑' i, f x i) - ∑ i ∈ sites n, f x i = ∑' i, g i by linarith]
  rw [abs_of_nonneg (tsum_nonneg hg)]
  exact hbound.trans_lt (hv_eq.symm ▸ hn)

private theorem negMulLog_le_weight_add_exp {p k : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ k * p + Real.exp (-k) := by
  rcases hp.eq_or_lt with hp0 | hp0
  · simp [← hp0, (Real.exp_pos _).le]
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-k)) hp0)
  rw [Real.log_div (Real.exp_ne_zero _) hp0.ne', Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_right h hp
  simp only [sub_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hm
  unfold Real.negMulLog
  linarith

/-- A log-size bin of a probability mass function can be bounded using only
its mass and its number of terms. Summable bounds on these bin contributions
give continuity of the entire discrete entropy, including vanishing atoms. -/
theorem continuous_entropy_of_moving_bins {X ι : Type*} [TopologicalSpace X]
    (p : X → ι → ℝ) (bin : X → ι → ℕ) (sites : ℕ → Finset ι)
    (cells : ∀ x j, Finset {i : ι // bin x i = j}) (mass card weight : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ weight j)
    (hu : Summable fun j => weight j * mass j + card j * Real.exp (-weight j))
    (hp : ∀ x i, p x i ∈ Icc (0 : ℝ) 1) (hcont : ∀ i, Continuous fun x => p x i)
    (hsmall : ∀ x n i, bin x i < n → i ∉ sites n → p x i = 0)
    (hzero : ∀ x j (i : {i // bin x i = j}), i ∉ cells x j → p x i = 0)
    (hmass : ∀ x j, (∑ i ∈ cells x j, p x i) ≤ mass j)
    (hcard : ∀ x j, ((cells x j).card : ℝ) ≤ card j) :
    (∀ x, Summable fun i => Real.negMulLog (p x i)) ∧
      Continuous (fun x => ∑' i, Real.negMulLog (p x i)) := by
  refine continuous_tsum_of_moving_bins (fun x i => Real.negMulLog (p x i)) bin sites _ hu
    (fun x i => Real.negMulLog_nonneg (hp x i).1 (hp x i).2)
    (fun i => Real.continuous_negMulLog.comp (hcont i)) ?_ ?_
  · intro x n i hj hi
    simp [hsmall x n i hj hi]
  · intro x j
    have hz (i : {i // bin x i = j}) (hi : i ∉ cells x j) : Real.negMulLog (p x i) = 0 := by
      simp [hzero x j i hi]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    calc
      _ ≤ ∑ i ∈ cells x j, (weight j * p x i + Real.exp (-weight j)) :=
        Finset.sum_le_sum fun i _ => negMulLog_le_weight_add_exp (hp x i).1
      _ = weight j * (∑ i ∈ cells x j, p x i) + (cells x j).card * Real.exp (-weight j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hmass x j) (hw j))
        (mul_le_mul_of_nonneg_right (hcard x j) (Real.exp_pos _).le)

private theorem summable_linear_geometric {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 1) * ρ ^ j := by
  have h := summable_norm_pow_mul_geometric_of_norm_lt_one 1
    (r := ρ) (by simpa [Real.norm_of_nonneg hρ₀] using hρ₁)
  have h' : Summable (fun j : ℕ => (j : ℝ) * ρ ^ j) := by
    simpa only [pow_one, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ₀ _))]
      using h
  simpa only [add_mul, one_mul] using h'.add (summable_geometric_of_lt_one hρ₀ hρ₁)

/-- A geometric mass bound and an exponential cardinality bound are
sufficient for the moving-bin entropy estimate. -/
theorem continuous_entropy_of_exponential_bins {X ι : Type*} [TopologicalSpace X]
    (p : X → ι → ℝ) (bin : X → ι → ℕ) (sites : ℕ → Finset ι)
    (cells : ∀ x j, Finset {i : ι // bin x i = j}) {B ρ A R : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hR : 0 ≤ R)
    (hp : ∀ x i, p x i ∈ Icc (0 : ℝ) 1) (hcont : ∀ i, Continuous fun x => p x i)
    (hsmall : ∀ x n i, bin x i < n → i ∉ sites n → p x i = 0)
    (hzero : ∀ x j (i : {i // bin x i = j}), i ∉ cells x j → p x i = 0)
    (hmass : ∀ x j, (∑ i ∈ cells x j, p x i) ≤ B * ρ ^ j)
    (hcard : ∀ x j, ((cells x j).card : ℝ) ≤ A * R ^ j) :
    (∀ x, Summable fun i => Real.negMulLog (p x i)) ∧
      Continuous (fun x => ∑' i, Real.negMulLog (p x i)) := by
  have hratio : R * Real.exp (-R) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos R)]
    linarith [Real.add_one_le_exp R]
  have hlinear : Summable (fun j : ℕ => (R * ((j : ℝ) + 1)) * (B * ρ ^ j)) := by
    convert (summable_linear_geometric hρ₀ hρ₁).mul_left (R * B) using 1
    funext j
    ring
  have hcardexp : Summable (fun j : ℕ => (A * R ^ j) * Real.exp (-(R * ((j : ℝ) + 1)))) := by
    convert (summable_geometric_of_lt_one (mul_nonneg hR (Real.exp_pos _).le) hratio).mul_left
      (A * Real.exp (-R)) using 1
    funext j
    rw [show -(R * ((j : ℝ) + 1)) = (j : ℝ) * (-R) + (-R) by ring,
      Real.exp_add, Real.exp_nat_mul, mul_pow]
    ring
  exact continuous_entropy_of_moving_bins p bin sites cells _ _ (fun j => R * ((j : ℝ) + 1))
    (fun j => by positivity) (hlinear.add hcardexp) hp hcont hsmall hzero hmass hcard

/-- The product of an atom's probability and its logarithmic contraction is
continuous even when the side vanishes, if the mass is bounded by a positive
power of that side. -/
theorem continuous_weighted_log_side {X : Type*} [TopologicalSpace X] {p side : X → ℝ}
    (hp : Continuous p) (hs : Continuous side) (hp₀ : ∀ x, 0 ≤ p x)
    (hside : ∀ x, side x ∈ Icc (0 : ℝ) 1) {C a : ℝ} (ha : 0 < a)
    (hpow : ∀ x, p x ≤ C * side x ^ a) :
    Continuous fun x => p x * -Real.log (side x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : side x = 0
  · have hlim := (tendsto_log_mul_rpow_nhdsGT_zero ha).const_mul (-C)
    rw [mul_zero] at hlim
    have hlim' : Tendsto (fun t : ℝ => C * t ^ a * -Real.log t) (𝓝[>] 0) (𝓝 0) :=
      hlim.congr (fun t => by ring)
    have hC : Tendsto (fun t : ℝ => C * t ^ a * -Real.log t) (𝓝[≥] 0) (𝓝 0) := by
      have he : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
        ext t
        simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff, le_iff_lt_or_eq, eq_comm]
      rw [he, nhdsWithin_union, tendsto_sup]
      refine ⟨hlim', ?_⟩
      rw [nhdsWithin_singleton]
      simpa only [Real.log_zero, neg_zero, mul_zero] using
        tendsto_pure_nhds (fun t : ℝ => C * t ^ a * -Real.log t) 0
    have hside_lim : Tendsto side (𝓝 x) (𝓝[≥] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · rw [← hx]
        exact hs.continuousAt
      · exact Eventually.of_forall (fun y => (hside y).1)
    change Tendsto (fun y => p y * -Real.log (side y)) (𝓝 x)
      (𝓝 (p x * -Real.log (side x)))
    rw [hx, Real.log_zero, neg_zero, mul_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hC.comp hside_lim)
        (fun y => mul_nonneg (hp₀ y) (neg_nonneg.mpr (Real.log_nonpos (hside y).1 (hside y).2)))
        (fun y => mul_le_mul_of_nonneg_right (hpow y)
          (neg_nonneg.mpr (Real.log_nonpos (hside y).1 (hside y).2)))
  · exact hp.continuousAt.mul ((Real.continuousAt_log hx).comp hs.continuousAt).neg

/-- The expected logarithmic contraction for a moving family of sides is
continuous under a uniform geometric log-size-bin mass bound. -/
theorem continuous_log_side_sum_of_exponential_bins {X ι : Type*} [TopologicalSpace X]
    (p side : X → ι → ℝ) (bin : X → ι → ℕ) (sites : ℕ → Finset ι)
    (cells : ∀ x j, Finset {i : ι // bin x i = j}) {B ρ C a : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (ha : 0 < a)
    (hp₀ : ∀ x i, 0 ≤ p x i) (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, Continuous fun x => p x i) (hs : ∀ i, Continuous fun x => side x i)
    (hpow : ∀ x i, p x i ≤ C * side x i ^ a)
    (hsmall : ∀ x n i, bin x i < n → i ∉ sites n → p x i = 0)
    (hzero : ∀ x j (i : {i // bin x i = j}), i ∉ cells x j → p x i = 0)
    (hlog : ∀ x i, 0 < p x i → -Real.log (side x i) ≤ (bin x i : ℝ) + 1)
    (hmass : ∀ x j, (∑ i ∈ cells x j, p x i) ≤ B * ρ ^ j) :
    (∀ x, Summable (fun i => p x i * -Real.log (side x i))) ∧
      Continuous (fun x => ∑' i, p x i * -Real.log (side x i)) := by
  have hbudget : Summable (fun j : ℕ => ((j : ℝ) + 1) * (B * ρ ^ j)) := by
    convert (summable_linear_geometric hρ₀ hρ₁).mul_left B using 1
    funext j
    ring
  refine continuous_tsum_of_moving_bins (fun x i => p x i * -Real.log (side x i)) bin sites
    _ hbudget (fun x i => mul_nonneg (hp₀ x i)
      (neg_nonneg.mpr (Real.log_nonpos (hside x i).1 (hside x i).2)))
    (fun i => continuous_weighted_log_side (hp i) (hs i) (fun x => hp₀ x i)
      (fun x => hside x i) ha (fun x => hpow x i)) ?_ ?_
  · intro x n i hi his
    simp [hsmall x n i hi his]
  · intro x j
    have hz (i : {i // bin x i = j}) (hi : i ∉ cells x j) :
        p x i * -Real.log (side x i) = 0 := by simp [hzero x j i hi]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    calc
      _ ≤ ∑ i ∈ cells x j, (((j : ℝ) + 1) * p x i) := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hp₀ x i).eq_or_lt with hi | hi
        · simp [← hi]
        · have hl := hlog x i hi
          rw [i.2] at hl
          exact (mul_le_mul_of_nonneg_left hl hi.le).trans_eq (mul_comm _ _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hmass x j) (by positivity)

private theorem normalized_block_bounds {H : ℕ → ℝ} {h C : ℝ}
    (hzero : H 0 = 0) (hlim : Tendsto (fun n => H n / (n : ℝ)) atTop (𝓝 h))
    (hdefect : ∀ m n, 0 ≤ H m + H n - H (m + n) ∧ H m + H n - H (m + n) ≤ C)
    {m : ℕ} (hm : 0 < m) : H m / (m : ℝ) - C / (m : ℝ) ≤ h ∧ h ≤ H m / (m : ℝ) := by
  have hmul (k : ℕ) : (k : ℝ) * (H m - C) ≤ H (k * m) ∧ H (k * m) ≤ (k : ℝ) * H m := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      have hd := hdefect (k * m) m
      constructor <;> nlinarith [ih.1, ih.2, hd.1, hd.2]
  have hsubseq : Tendsto (fun k : ℕ => k * m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  have ht := hlim.comp hsubseq
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb : ∀ᶠ k : ℕ in atTop, (H m - C) / (m : ℝ) ≤ H (k * m) / ((k * m : ℕ) : ℝ) ∧
      H (k * m) / ((k * m : ℕ) : ℝ) ≤ H m / (m : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Nat.cast_mul]
    constructor
    · rw [le_div_iff₀ (mul_pos hk' hpos)]
      convert (hmul k).1 using 1
      field_simp
    · rw [div_le_iff₀ (mul_pos hk' hpos)]
      convert (hmul k).2 using 1
      field_simp
  rw [← sub_div]
  exact ⟨ge_of_tendsto ht (hb.mono fun _ hk => hk.1),
    le_of_tendsto ht (hb.mono fun _ hk => hk.2)⟩

section WeakLimits

variable {Ω : Type*} [MetricSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private theorem weak_limit_absolutelyContinuous_of_powerBound {ι : Type*}
    {P Q : ι → ProbabilityMeasure Ω} {p q : ProbabilityMeasure Ω} {L : Filter ι} [L.NeBot]
    (hP : Tendsto P L (𝓝 p)) (hQ : Tendsto Q L (𝓝 q))
    [Measure.OuterRegular (q : Measure Ω)] {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hpow : ∀ i, MeasurePowerBound (P i : Measure Ω) (Q i : Measure Ω) C a)
    (hbasis : ∀ U : Set Ω, IsOpen U → ∀ x ∈ U, ∃ V, IsClopen V ∧ V ∈ 𝓝 x ∧ V ⊆ U) :
    (p : Measure Ω) ≪ (q : Measure Ω) := by
  have hcl (U : Set Ω) (hU : IsClopen U) :
      (p : Measure Ω).real U ≤ C * ((q : Measure Ω).real U) ^ a := by
    have hp := NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hP hU)
    have hq := NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hQ hU)
    have hr := ((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp hq).const_mul C
    exact le_of_tendsto_of_tendsto' hp hr fun i => hpow i U hU.2.measurableSet
  have hopen (U : Set Ω) (hU : IsOpen U) :
      (p : Measure Ω).real U ≤ C * ((q : Measure Ω).real U) ^ a := by
    by_contra! hlt
    let r : ℝ≥0 := ⟨C * ((q : Measure Ω).real U) ^ a,
      mul_nonneg hC (Real.rpow_nonneg ENNReal.toReal_nonneg _)⟩
    have hr : r < p U := hlt
    obtain ⟨T, hT, hpT, hTU⟩ := p.exists_lt_measure_biUnion_of_isOpen
      (S := {V | IsClopen V}) hbasis hU hr
    exact (show C * ((q : Measure Ω).real U) ^ a < (p : Measure Ω).real (⋃ t ∈ T, t) from hpT).not_ge
      ((hcl _ (isClopen_biUnion_finset hT)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono hTU) ha.le) hC))
  refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
  have ht : Tendsto (fun t : ℝ => C * t ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousWithinAt (fun t : ℝ => t ^ a) (Ioi 0) 0 :=
      (Real.continuous_rpow_const ha.le).continuousAt.continuousWithinAt
    simpa only [Real.zero_rpow ha.ne', mul_zero] using h.tendsto.const_mul C
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (p : Measure Ω).real A ≤ C * t ^ a := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    have hlt : (q : Measure Ω) A < ENNReal.ofReal t := by rw [hA]; exact ENNReal.ofReal_pos.mpr ht'
    obtain ⟨U, hAU, hU, hqU⟩ := A.exists_isOpen_lt_of_lt _ hlt
    have hqRt : (q : Measure Ω).real U ≤ t := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal ht'.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hqU.le
    exact (measureReal_mono hAU).trans ((hopen U hU).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hqRt ha.le) hC))
  have hmass := ge_of_tendsto ht hle
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hmass ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

/-- A weakly continuous rooted law determines the weak limit of its stationary
power-comparable laws. Uniform tightness supplies the stationary cluster laws. -/
theorem tendsto_stationary_probabilityMeasure_of_powerBound {ι : Type*}
    {P Q : ι → ProbabilityMeasure Ω} {p q : ProbabilityMeasure Ω} {L : Filter ι}
    {T : Ω → Ω} (hT : Continuous T) (hQ : Tendsto Q L (𝓝 q))
    (hcompact : IsTightMeasureSet (Set.range fun i => (P i : Measure Ω)))
    (hstat : ∀ i, MeasurePreserving T (P i : Measure Ω) (P i : Measure Ω))
    (herg : Ergodic T (p : Measure Ω)) [Measure.OuterRegular (q : Measure Ω)]
    (hqp : (q : Measure Ω) ≪ (p : Measure Ω))
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hpow : ∀ i, MeasurePowerBound (P i : Measure Ω) (Q i : Measure Ω) C a)
    (hbasis : ∀ U : Set Ω, IsOpen U → ∀ x ∈ U, ∃ V, IsClopen V ∧ V ∈ 𝓝 x ∧ V ⊆ U) :
    Tendsto P L (𝓝 p) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro F hF
  have hc : IsCompact (closure (Set.range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hcompact using 1
    ext μ
    simp
  obtain ⟨r, -, hr⟩ := hc.ultrafilter_le_nhds (F.map P) (by
    rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
    exact Eventually.of_forall fun i => subset_closure (mem_range_self i))
  have hr' : Tendsto P (F : Filter ι) (𝓝 r) := hr
  let : IsProbabilityMeasure (r : Measure Ω) := r.property
  have hreq : r.map T = r := by
    refine tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P r hr' hT) ?_
    refine hr'.congr fun i => ?_
    exact Subtype.ext (hstat i).map_eq.symm
  have hinv : MeasurePreserving T (r : Measure Ω) (r : Measure Ω) :=
    ⟨hT.measurable, congrArg ProbabilityMeasure.toMeasure hreq⟩
  have hac : (r : Measure Ω) ≪ (q : Measure Ω) :=
    weak_limit_absolutelyContinuous_of_powerBound hr' (hQ.mono_left hF) hC ha hpow hbasis
  have heq : r = p := Subtype.ext
    (@Ergodic.eq_of_absolutelyContinuous Ω _ (p : Measure Ω) (r : Measure Ω) T p.property r.property
      herg hinv (hac.trans hqp))
  exact heq ▸ hr'

end WeakLimits

section AddressScore

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace ι] [Countable ι]
  [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
private theorem addressCylinder_one_eq (i : ι) :
    addressCylinder (fun _ : Fin 1 => i) = {y | y 0 = i} := by
  ext y
  change (addressPrefix 1 y = fun _ : Fin 1 => i) ↔ y 0 = i
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext a
    rw [Subsingleton.elim a 0]
    exact h

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- A block of length one has the entropy of the first-letter marginal. -/
theorem summable_addressMarginalEntropy_of_block_one (μ : Measure (ℕ → ι))
    (h : Summable fun w : Fin 1 → ι => Real.negMulLog (μ.real (addressCylinder w))) :
    Summable fun i => Real.negMulLog (μ.real {y | y 0 = i}) := by
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  apply e.summable_iff.mp
  convert h using 1
  funext w
  have hw : addressCylinder w = {y | y 0 = e w} := by
    convert addressCylinder_one_eq (e w) using 2
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [hw]
  rfl

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- Finite entropy and continuity of one address block from continuous cylinder
masses and common exponential bin estimates. -/
theorem continuous_addressBlockEntropy_of_exponential_bins (π : X → Measure (ℕ → ι))
    (hπ : ∀ x, IsProbabilityMeasure (π x)) (n : ℕ)
    (bin : X → (Fin n → ι) → ℕ) (sites : ℕ → Finset (Fin n → ι))
    (cells : ∀ x j, Finset {w : Fin n → ι // bin x w = j}) {B ρ A R : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hR : 0 ≤ R)
    (hcont : ∀ w : Fin n → ι, Continuous fun x => (π x).real (addressCylinder w))
    (hsmall : ∀ x k w, bin x w < k → w ∉ sites k → (π x).real (addressCylinder w) = 0)
    (hzero : ∀ x j (w : {w : Fin n → ι // bin x w = j}),
      w ∉ cells x j → (π x).real (addressCylinder w.val) = 0)
    (hmass : ∀ x j, (∑ w ∈ cells x j, (π x).real (addressCylinder w.val)) ≤ B * ρ ^ j)
    (hcard : ∀ x j, ((cells x j).card : ℝ) ≤ A * R ^ j) :
    (∀ x, Summable fun w : Fin n → ι => Real.negMulLog ((π x).real (addressCylinder w))) ∧
      Continuous (fun x => addressBlockEntropy (π x) n) := by
  exact continuous_entropy_of_exponential_bins _ bin sites cells hρ₀ hρ₁ hR
    (fun x w => by let := hπ x; exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩)
    hcont hsmall hzero hmass hcard

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem addressBlockEntropy_zero (μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ] :
    addressBlockEntropy μ 0 = 0 := by
  have hu (w : Fin 0 → ι) : addressCylinder w = univ := by
    ext y
    simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    funext i
    exact Fin.elim0 i
  simp [addressBlockEntropy, hu, measureReal_def]

/-- The Shannon–McMillan rate is continuous for a stationary family with
continuous block entropies and a uniform two-block entropy defect. -/
theorem continuous_addressEntropyRate_of_block_defect (π : X → Measure (ℕ → ι))
    (hπ : ∀ x, IsProbabilityMeasure (π x))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x) (π x))
    (hblock : ∀ n, (∀ x, Summable fun w : Fin n → ι =>
      Real.negMulLog ((π x).real (addressCylinder w))) ∧ Continuous (fun x => addressBlockEntropy (π x) n))
    (C : ℝ) (hdefect : ∀ x m n,
      let D := addressBlockEntropy (π x) m + addressBlockEntropy (π x) n - addressBlockEntropy (π x) (m + n)
      0 ≤ D ∧ D ≤ C) :
    Continuous (fun x => ∫ y, addressInfiniteConditionalInformation (π x) y ∂(π x)) := by
  let HH (n : ℕ) (x : X) := addressBlockEntropy (π x) (n + 1)
  have hnorm (x : X) (n : ℕ) :
      HH n x / ((n : ℝ) + 1) - C / ((n : ℝ) + 1) ≤ ∫ y, addressInfiniteConditionalInformation (π x) y ∂(π x) ∧
      (∫ y, addressInfiniteConditionalInformation (π x) y ∂(π x)) ≤ HH n x / ((n : ℝ) + 1) := by
    let := hπ x
    have hfirst := summable_addressMarginalEntropy_of_block_one (π x) ((hblock 1).1 x)
    have hlim := tendsto_addressBlockEntropy_of_finite_entropy (π x) (hstat x) hfirst
    simpa only [HH, Nat.cast_succ] using
      normalized_block_bounds (addressBlockEntropy_zero (π x)) hlim (hdefect x) (Nat.succ_pos n)
  exact entropy_rate_continuous HH _ C (fun n => (hblock (n + 1)).2)
    (fun n x => (hnorm x n).2) (fun n x => (hnorm x n).1)

/-- A summable log-side series is the actual expected contraction of the
stationary address measure, also when some sites have zero side. -/
theorem addressLogContraction_integral_eq_tsum (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    (side : ι → ℝ) (hside : ∀ i, side i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable fun i => μ.real {y | y 0 = i} * -Real.log (side i)) :
    Integrable (addressLogContraction side) μ ∧
      (∫ y, addressLogContraction side y ∂μ) = ∑' i, μ.real {y | y 0 = i} * -Real.log (side i) := by
  let e (y : ℕ → ι) := y 0
  let f (i : ι) := -Real.log (side i)
  let μ₀ := μ.map e
  have he : Measurable e := measurable_pi_apply 0
  have hf : Measurable f := measurable_of_countable f
  have hmass (i : ι) : μ₀.real {i} = μ.real {y | y 0 = i} :=
    map_measureReal_apply he (measurableSet_singleton i)
  have hfn (i : ι) : 0 ≤ f i := neg_nonneg.mpr (Real.log_nonpos (hside i).1 (hside i).2)
  have hint : Integrable f μ₀ := by
    rw [← Measure.sum_smul_dirac (μ := μ₀)]
    apply integrable_sum_dirac fun i => measure_ne_top μ₀ {i}
    simpa only [← measureReal_def, hmass, Real.norm_of_nonneg (hfn _)] using hsum
  refine ⟨hint.comp_aemeasurable he.aemeasurable, ?_⟩
  change (∫ y, f (e y) ∂μ) = _
  rw [← integral_map he.aemeasurable hf.aestronglyMeasurable, integral_countable hint]
  exact tsum_congr (fun i => by rw [smul_eq_mul, hmass])

omit [MeasurableSingletonClass ι] in
/-- A common strict contraction bound gives the same positive lower bound for
the Lyapunov denominator even at parameters with disappearing letters. -/
theorem neg_log_le_integral_addressLogContraction (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (side : ι → ℝ) {q : ℝ}
    (hside : ∀ i, side i ∈ Icc (0 : ℝ) q)
    (hzero : ∀ i, side i = 0 → μ.real {y | y 0 = i} = 0)
    (hint : Integrable (addressLogContraction side) μ) :
    -Real.log q ≤ ∫ y, addressLogContraction side y ∂μ := by
  have he : {y : ℕ → ι | side (y 0) = 0} =
      ⋃ i : {i // side i = 0}, {y | y 0 = i.val} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · exact fun h => ⟨⟨y 0, h⟩, rfl⟩
    · rintro ⟨i, hi⟩
      rw [hi]
      exact i.2
  have hnull (i : {i // side i = 0}) : μ {y | y 0 = i.val} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (hzero i i.2)).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ y ∂μ, side (y 0) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, he] using measure_iUnion_null hnull
  have hmono := integral_mono_ae (integrable_const (μ := μ) (-Real.log q)) hint (by
    filter_upwards [hae] with y hy
    exact neg_le_neg (Real.log_le_log (lt_of_le_of_ne (hside (y 0)).1 (Ne.symm hy)) (hside (y 0)).2))
  simpa using hmono

/-- Two stationary probability laws satisfying root power comparison agree. -/
theorem stationary_addressLaw_unique (root μ ν : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure root]
    (hμ : MeasurePreserving (addressShift 1) μ μ) (hν : MeasurePreserving (addressShift 1) ν ν)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hμpow : AddressPowerComparison μ root C a) (hνpow : AddressPowerComparison ν root C a) :
    μ = ν := by
  symm
  apply (ergodic_addressShift_of_powerComparison μ root hμ hC ha hμpow).eq_of_absolutelyContinuous hν
  exact (absolutelyContinuous_of_addressPowerComparison ν root ha hνpow).1.trans
    (absolutelyContinuous_of_addressPowerComparison μ root ha hμpow).2

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem addressLaw_powerBounds (root μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ]
    {C a : ℝ} (hpow : AddressPowerComparison μ root C a) :
    MeasurePowerBound root μ C a ∧ MeasurePowerBound μ root C a := by
  let e : Fin 0 → ι := Fin.elim0
  have he : addressCylinder e = univ := by
    ext y
    simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    funext i
    exact Fin.elim0 i
  have hmass : μ (addressCylinder e) ≠ 0 := by simp [he]
  have hef : addressFutureLaw μ e = μ := by
    rw [addressFutureLaw, he, addressShift_eq_iterate]
    simp
  constructor <;> intro A hA
  · simpa only [hef] using (hpow 0 e hmass A hA).2
  · simpa only [hef] using (hpow 0 e hmass A hA).1

section PrefixTopology

variable [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι] in
private theorem cylinder_eq_addressCylinder (z : ℕ → ι) (n : ℕ) :
    PiNat.cylinder z n = addressCylinder (addressPrefix n z) := by
  ext y
  rw [PiNat.mem_cylinder_iff]
  change (∀ i < n, y i = z i) ↔ addressPrefix n y = addressPrefix n z
  exact ⟨fun h => funext fun i => h i i.2, fun h i hi => congrFun h ⟨i, hi⟩⟩

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] [BorelSpace ι] in
private theorem addressCylinder_isClopen {n : ℕ} (w : Fin n → ι) :
    IsClopen (addressCylinder w) :=
  (isClopen_discrete {w}).preimage (continuous_pi fun i => continuous_apply (i : ℕ))

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι] in
private theorem isPiSystem_prefixCylinders :
    IsPiSystem {s : Set (ℕ → ι) | ∃ z : ℕ → ι, ∃ n : ℕ, s = PiNat.cylinder z n} := by
  rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ ⟨z, hx, hy⟩
  have hx' := PiNat.mem_cylinder_iff_eq.mp hx
  have hy' := PiNat.mem_cylinder_iff_eq.mp hy
  rw [← hx', ← hy']
  rcases le_total m n with h | h
  · exact ⟨z, n, inter_eq_right.mpr (PiNat.cylinder_anti z h)⟩
  · exact ⟨z, m, inter_eq_left.mpr (PiNat.cylinder_anti z h)⟩

omit [Countable ι] [DiscreteTopology ι] [BorelSpace ι] in
/-- Stationarity transfers one-letter tightness to every coordinate. Summable
coordinate error allowances then give compact product sets of uniformly large mass. -/
theorem stationary_addressLaw_isTight_of_firstLetter {Y : Type*}
    (π : Y → ProbabilityMeasure (ℕ → ι))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    (hfirst : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Finset ι,
      ∀ x, (π x : Measure (ℕ → ι)) {y | y 0 ∉ S} ≤ ε) :
    IsTightMeasureSet (Set.range fun x => (π x : Measure (ℕ → ι))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose S hS using fun n => hfirst (δ n) (hδ n)
  let K : Set (ℕ → ι) := univ.pi fun n => (S n : Set ι)
  refine ⟨K, isCompact_univ_pi (fun n => (S n).finite_toSet.isCompact), ?_⟩
  rintro μ ⟨x, rfl⟩
  have hK : Kᶜ = ⋃ n : ℕ, {y : ℕ → ι | y n ∉ S n} := by
    ext y
    simp [K]
  rw [hK]
  calc
    (π x : Measure (ℕ → ι)) (⋃ n : ℕ, {y | y n ∉ S n}) ≤
        ∑' n : ℕ, (π x : Measure (ℕ → ι)) {y | y n ∉ S n} := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, δ n := tsum_le_tsum fun n => by
      let A : Set (ℕ → ι) := {y | y 0 ∉ S n}
      have hA : MeasurableSet A :=
        (measurable_pi_apply (X := fun _ : ℕ => ι) 0) (S n).finite_toSet.measurableSet.compl
      have hs : MeasurePreserving (addressShift n) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)) := by
        rw [addressShift_eq_iterate]
        exact (hstat x).iterate n
      have hpre : addressShift n ⁻¹' A = {y : ℕ → ι | y n ∉ S n} := by
        ext y
        simp [A, addressShift]
      rw [← hpre, ← Measure.map_apply hs.measurable hA, hs.map_eq]
      exact hS n x
    _ ≤ ε := hδε.le

omit [Countable ι] [DiscreteTopology ι] [BorelSpace ι] in
/-- A common finite first-letter truncation for the root laws transfers to
their stationary laws by the same power comparison used for entropy. -/
theorem stationary_addressLaw_isTight_of_root_firstLetter {Y : Type*}
    (root π : Y → ProbabilityMeasure (ℕ → ι))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (hfirst : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Finset ι,
      ∀ x, (root x : Measure (ℕ → ι)) {y | y 0 ∉ S} ≤ ε) :
    IsTightMeasureSet (Set.range fun x => (π x : Measure (ℕ → ι))) := by
  apply stationary_addressLaw_isTight_of_firstLetter π hstat
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, fun _ => htop ▸ le_top⟩
  let δ := (ε.toReal / C) ^ a⁻¹
  have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hp hC) _
  obtain ⟨S, hS⟩ := hfirst (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨S, fun x => ?_⟩
  let A : Set (ℕ → ι) := {y | y 0 ∉ S}
  have hA : MeasurableSet A :=
    (measurable_pi_apply (X := fun _ : ℕ => ι) 0) S.finite_toSet.measurableSet.compl
  have hbound := (addressLaw_powerBounds _ _ (hpow x)).2 A hA
  have hsmall : (root x : Measure (ℕ → ι)).real A ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS x)
  have hconst : C * δ ^ a = ε.toReal := by
    dsimp [δ]
    rw [← Real.rpow_mul (div_nonneg hp.le hC.le), inv_mul_cancel₀ ha.ne', Real.rpow_one]
    field_simp
  refine (ENNReal.toReal_le_toReal (measure_ne_top (π x : Measure (ℕ → ι)) A) htop).mp ?_
  exact hbound.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hsmall ha.le) hC.le).trans_eq hconst)

/-- Continuous root-cylinder masses and tightness of the selected stationary
laws imply continuity of every stationary cylinder mass. No choice of a
stationary law at a parameter can change the result. -/
theorem continuous_stationary_addressCylinder_of_root_cylinders [FirstCountableTopology X]
    (root π : X → ProbabilityMeasure (ℕ → ι))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (htight : IsTightMeasureSet (Set.range fun x => (π x : Measure (ℕ → ι))))
    (hroot : ∀ n (w : Fin n → ι), Continuous fun x => (root x : Measure (ℕ → ι)).real (addressCylinder w))
    (n : ℕ) (w : Fin n → ι) :
    Continuous fun x => (π x : Measure (ℕ → ι)).real (addressCylinder w) := by
  let : MetricSpace (ℕ → ι) := PiNat.metricSpace
  let S : Set (Set (ℕ → ι)) := {s | ∃ z : ℕ → ι, ∃ n : ℕ, s = PiNat.cylinder z n}
  have hcl (U) (hU : U ∈ S) : IsClopen U := by
    rcases hU with ⟨z, n, rfl⟩
    rw [cylinder_eq_addressCylinder]
    exact addressCylinder_isClopen _
  have hbasis (U : Set (ℕ → ι)) (hU : IsOpen U) (x) (hx : x ∈ U) :
      ∃ V ∈ S, V ∈ 𝓝 x ∧ V ⊆ U := by
    obtain ⟨V, hV, hxV, hVU⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ι)).exists_subset_of_mem_open hx hU
    exact ⟨V, hV, (hcl V hV).2.mem_nhds hxV, hVU⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  have hroot' : Tendsto root (𝓝 x) (𝓝 (root x)) := by
    refine isPiSystem_prefixCylinders.tendsto_probabilityMeasure_of_tendsto_of_mem
      (fun U hU => (hcl U hU).2.measurableSet) hbasis ?_
    rintro _ ⟨z, n, rfl⟩
    rw [cylinder_eq_addressCylinder]
    exact NNReal.tendsto_coe.mp (hroot n (addressPrefix n z)).continuousAt.tendsto
  have hshift : Continuous (addressShift (ι := ι) 1) := continuous_pi fun i => continuous_apply _
  have hπ : Tendsto π (𝓝 x) (𝓝 (π x)) := by
    have hE := ergodic_addressShift_of_powerComparison (π x : Measure (ℕ → ι)) _ (hstat x) hC ha (hpow x)
    have hAC := (absolutelyContinuous_of_addressPowerComparison
      (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) ha (hpow x)).2
    refine tendsto_stationary_probabilityMeasure_of_powerBound hshift hroot' htight hstat hE hAC
      hC.le ha (fun y => (addressLaw_powerBounds _ _ (hpow y)).2) ?_
    intro U hU y hy
    obtain ⟨V, hV, hVy, hVU⟩ := hbasis U hU y hy
    exact ⟨V, hcl V hV, hVy, hVU⟩
  exact NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hπ (addressCylinder_isClopen w))

end PrefixTopology

/-- The stationary finite-block entropy defect inherits a single constant
from the all-entry forward and reverse power comparisons with the root law. -/
theorem addressBlockEntropy_defect_of_powerComparison (root μ : Measure (ℕ → ι))
    [IsProbabilityMeasure root] [IsProbabilityMeasure μ]
    (hstat : MeasurePreserving (addressShift 1) μ μ) {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (ha' : a < 1) (hpow : AddressPowerComparison μ root C a)
    (hfin : ∀ n, Summable fun w : Fin n → ι => Real.negMulLog (μ.real (addressCylinder w)))
    (m n : ℕ) :
    let D := addressBlockEntropy μ m + addressBlockEntropy μ n - addressBlockEntropy μ (m + n)
    0 ≤ D ∧ D ≤ (C * C ^ a) ^ (1 / (1-a*a)) / ((a*a) / (1-a*a)) + 1 := by
  classical
  let F := addressPrefix (ι := ι) m
  let G := addressPrefix (ι := ι) n
  let S := addressShift (ι := ι) m
  let P (y : ℕ → ι) := (F y, G (S y))
  let J := μ.map P
  have hF : Measurable F := measurable_addressPrefix m
  have hG : Measurable G := measurable_addressPrefix n
  have hS : Measurable S := measurable_addressShift m
  have hP : Measurable P := hF.prodMk (hG.comp hS)
  let : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  let ν := root.map G
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  let : Nonempty (Fin n → ι) := nonempty_of_isProbabilityMeasure ν
  have hfst : J.fst = μ.map F := by
    rw [Measure.fst, Measure.map_map measurable_fst hP]
    rfl
  have hsnd : J.snd = μ.map G := by
    have hS_eq : μ.map S = μ := by
      rw [show S = (addressShift 1)^[m] from addressShift_eq_iterate m]
      exact (hstat.iterate m).map_eq
    calc
      J.snd = μ.map (G ∘ S) := by rw [Measure.snd, Measure.map_map measurable_snd hP]; rfl
      _ = μ.map G := by rw [← Measure.map_map hG hS, hS_eq]
  have hroot : MeasurePowerBound ν J.snd C a := by
    rw [hsnd]
    exact (addressLaw_powerBounds root μ hpow).1.map hG
  have hpos : ∀ᵐ w ∂J.fst, J.fst {w} ≠ 0 := by
    rw [ae_iff]
    let Z := {w : Fin m → ι // J.fst {w} = 0}
    have he : {w | ¬ J.fst {w} ≠ 0} = ⋃ v : Z, {v.val} := by
      ext w
      simp [Z]
    rw [he]
    exact measure_iUnion_null fun v : Z => v.2
  have hrows : ∀ᵐ w ∂J.fst, MeasurePowerBound (J.condKernel w) ν C a := by
    filter_upwards [hpos] with w hw
    intro A hA
    have hfstw : J.fst {w} = μ (addressCylinder w) := by
      rw [hfst, Measure.map_apply hF (measurableSet_singleton _)]
      rfl
    have hwμ : μ (addressCylinder w) ≠ 0 := hfstw ▸ hw
    have hcond : (J.condKernel w).real A = (addressFutureLaw μ w).real (G ⁻¹' A) := by
      rw [measureReal_def, Measure.condKernel_apply_of_ne_zero hw, ENNReal.toReal_mul,
        hfstw, ENNReal.toReal_inv,
        addressFutureLaw_real_apply μ w (hG hA), Measure.map_apply hP ((measurableSet_singleton _).prod hA),
        div_eq_mul_inv, mul_comm]
      have he : P ⁻¹' ({w} ×ˢ A) = addressShift m ⁻¹' (G ⁻¹' A) ∩ addressCylinder w := by
        ext y
        exact and_comm
      rw [he]
      rfl
    rw [hcond, map_measureReal_apply hG hA]
    exact (hpow m w hwμ _ (hG hA)).1
  have hf (w : Fin m → ι) : J.fst.real {w} = μ.real (addressCylinder w) := by
    rw [hfst, map_measureReal_apply hF (measurableSet_singleton _)]
    rfl
  have hg (w : Fin n → ι) : J.snd.real {w} = μ.real (addressCylinder w) := by
    rw [hsnd, map_measureReal_apply hG (measurableSet_singleton _)]
    rfl
  let E : (Fin (m+n) → ι) ≃ (Fin m → ι) × (Fin n → ι) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hEP (y : ℕ → ι) : E (addressPrefix (m+n) y) = P y := by
    apply Prod.ext <;> funext i <;> rfl
  have hJ (w : Fin (m+n) → ι) : J.real {E w} = μ.real (addressCylinder w) := by
    rw [map_measureReal_apply hP (measurableSet_singleton _)]
    congr 1
    ext y
    exact (show P y = E w ↔ addressPrefix (m+n) y = w by rw [← hEP y, E.injective.eq_iff])
  have hfinf : Summable (fun w => Real.negMulLog (J.fst.real {w})) := by simpa only [hf] using hfin m
  have hfing : Summable (fun w => Real.negMulLog (J.snd.real {w})) := by simpa only [hg] using hfin n
  have hfinJ : Summable (fun w => Real.negMulLog (J.real {w})) := by
    apply E.summable_iff.mp
    change Summable (fun w => Real.negMulLog (J.real {E w}))
    simpa only [hJ] using hfin (m+n)
  have hfEq : discreteMeasureEntropy J.fst = addressBlockEntropy μ m := by
    simp only [discreteMeasureEntropy, addressBlockEntropy, hf]
  have hgEq : discreteMeasureEntropy J.snd = addressBlockEntropy μ n := by
    simp only [discreteMeasureEntropy, addressBlockEntropy, hg]
  have hJEq : discreteMeasureEntropy J = addressBlockEntropy μ (m+n) := by
    unfold discreteMeasureEntropy addressBlockEntropy
    rw [← E.tsum_eq (fun w => Real.negMulLog (J.real {w}))]
    simp only [hJ]
  rw [← hfEq, ← hgEq, ← hJEq]
  have haa : 0 < a*a := mul_pos ha ha
  have haa' : a*a < 1 := (mul_le_of_le_one_right ha.le ha'.le).trans_lt ha'
  have hCa : 0 ≤ C * C ^ a := mul_nonneg hC.le (Real.rpow_nonneg hC.le _)
  have hrows' : ∀ᵐ w ∂J.fst, MeasurePowerBound (J.condKernel w) J.snd (C * C ^ a) (a*a) := by
    filter_upwards [hrows] with w hw
    exact hw.trans hroot hC.le hC.le ha.le
  have hpair := MeasurePowerBound.compProd_prod hrows' hCa haa.le haa'.le
  rw [J.disintegrate J.condKernel] at hpair
  exact (hpair.entropy_defect hCa haa haa' hfinf hfing hfinJ).2

/-- The attenuation score of the stationary address law is continuous when the
finite-block entropies and logarithmic contraction series have the stated
uniform control. Its numerator is the Shannon–McMillan rate itself. -/
theorem continuous_stationary_address_attenuation_score (π : X → Measure (ℕ → ι))
    (side : X → ι → ℝ) (hπ : ∀ x, IsProbabilityMeasure (π x))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x) (π x))
    (hblock : ∀ n, (∀ x, Summable fun w : Fin n → ι =>
      Real.negMulLog ((π x).real (addressCylinder w))) ∧ Continuous (fun x => addressBlockEntropy (π x) n))
    (C : ℝ) (hdefect : ∀ x m n,
      let D := addressBlockEntropy (π x) m + addressBlockEntropy (π x) n - addressBlockEntropy (π x) (m + n)
      0 ≤ D ∧ D ≤ C)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) q)
    (hzero : ∀ x i, side x i = 0 → (π x).real {y | y 0 = i} = 0)
    (hcontraction : (∀ x, Summable fun i => (π x).real {y | y 0 = i} * -Real.log (side x i)) ∧
      Continuous (fun x => ∑' i, (π x).real {y | y 0 = i} * -Real.log (side x i))) (d : ℝ) :
    Continuous fun x => max 0
      ((∫ y, addressInfiniteConditionalInformation (π x) y ∂(π x)) /
        (∫ y, addressLogContraction (side x) y ∂(π x)) - d) := by
  have hχ (x) := by
    let := hπ x
    exact addressLogContraction_integral_eq_tsum (π x) (side x)
      (fun i => ⟨(hside x i).1, (hside x i).2.trans hq₁.le⟩) (hcontraction.1 x)
  have hχcont : Continuous (fun x => ∫ y, addressLogContraction (side x) y ∂(π x)) :=
    hcontraction.2.congr (fun x => (hχ x).2.symm)
  have hχpos (x) : 0 < ∫ y, addressLogContraction (side x) y ∂(π x) := by
    let := hπ x
    exact (neg_pos.mpr (Real.log_neg hq₀ hq₁)).trans_le
      (neg_log_le_integral_addressLogContraction (π x) (side x) (hside x) (hzero x) (hχ x).1)
  exact continuous_const.max (((continuous_addressEntropyRate_of_block_defect π hπ hstat hblock C hdefect).div
    hχcont (fun x => (hχpos x).ne')).sub continuous_const)

/-- The score continuity theorem with the uniform entropy defect deduced
from the rooted power comparisons of the stationary laws. -/
theorem continuous_stationary_address_attenuation_score_of_powerComparison
    (root π : X → Measure (ℕ → ι)) (side : X → ι → ℝ)
    (hroot : ∀ x, IsProbabilityMeasure (root x)) (hπ : ∀ x, IsProbabilityMeasure (π x))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x) (π x))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (ha' : a < 1)
    (hpow : ∀ x, AddressPowerComparison (π x) (root x) C a)
    (hblock : ∀ n, (∀ x, Summable fun w : Fin n → ι =>
      Real.negMulLog ((π x).real (addressCylinder w))) ∧ Continuous (fun x => addressBlockEntropy (π x) n))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) q)
    (hzero : ∀ x i, side x i = 0 → (π x).real {y | y 0 = i} = 0)
    (hcontraction : (∀ x, Summable fun i => (π x).real {y | y 0 = i} * -Real.log (side x i)) ∧
      Continuous (fun x => ∑' i, (π x).real {y | y 0 = i} * -Real.log (side x i))) (d : ℝ) :
    Continuous fun x => max 0
      ((∫ y, addressInfiniteConditionalInformation (π x) y ∂(π x)) /
        (∫ y, addressLogContraction (side x) y ∂(π x)) - d) := by
  refine continuous_stationary_address_attenuation_score π side hπ hstat hblock
    ((C * C ^ a) ^ (1 / (1-a*a)) / ((a*a) / (1-a*a)) + 1) ?_ hq₀ hq₁ hside hzero hcontraction d
  intro x m n
  let := hroot x
  let := hπ x
  exact addressBlockEntropy_defect_of_powerComparison (root x) (π x)
    (hstat x) hC ha ha' (hpow x) (fun n => (hblock n).1 x) m n

private theorem stationary_coordinate_mass (μ : Measure (ℕ → ι))
    (hstat : MeasurePreserving (addressShift 1) μ μ) (k : ℕ) (T : Set ι) :
    μ.real {y | y k ∈ T} = μ.real {y | y 0 ∈ T} := by
  have hshift : MeasurePreserving (addressShift k) μ μ := by
    rw [addressShift_eq_iterate]
    exact hstat.iterate k
  have hA : MeasurableSet {y : ℕ → ι | y 0 ∈ T} := (measurable_pi_apply 0) T.to_countable.measurableSet
  calc
    _ = (μ.map (addressShift k)).real {y | y 0 ∈ T} := by
      rw [map_measureReal_apply hshift.measurable hA]
      rfl
    _ = _ := by rw [hshift.map_eq]

/-- Uniform one-letter mass tails and growth of the active labels give the
finite-block entropy bounds by binning a word according to its largest bin. -/
theorem continuous_addressBlockEntropy_of_firstLetter_bins
    (π : X → Measure (ℕ → ι)) (hπ : ∀ x, IsProbabilityMeasure (π x))
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x) (π x))
    (bin : X → ι → ℕ) (smallSites : ℕ → Finset ι) (largeSites : X → ℕ → Finset ι)
    {B ρ A R : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hR : 0 ≤ R)
    (hsmall : ∀ x k i, bin x i < k → i ∉ smallSites k → (π x).real {y | y 0 = i} = 0)
    (hlarge : ∀ x j i, bin x i ≤ j → i ∉ largeSites x j → (π x).real {y | y 0 = i} = 0)
    (htail : ∀ x j, (π x).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j)
    (hcard : ∀ x j, ((largeSites x j).card : ℝ) ≤ A * R ^ j)
    (n : ℕ) (hcont : ∀ w : Fin n → ι, Continuous fun x => (π x).real (addressCylinder w)) :
    (∀ x, Summable fun w : Fin n → ι => Real.negMulLog ((π x).real (addressCylinder w))) ∧
      Continuous (fun x => addressBlockEntropy (π x) n) := by
  classical
  by_cases hn : 0 < n
  swap
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    have hzero (x) (w : Fin 0 → ι) : Real.negMulLog ((π x).real (addressCylinder w)) = 0 := by
      let := hπ x
      have hu : addressCylinder w = univ := by
        ext y
        simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
        funext i
        exact Fin.elim0 i
      simp [hu, measureReal_def]
    refine ⟨fun x => by simp only [hzero, summable_zero], ?_⟩
    simp only [addressBlockEntropy, hzero, tsum_zero]
    exact continuous_const
  let supBin (x : X) (w : Fin n → ι) := Finset.univ.sup (fun i => bin x (w i))
  let sites (k : ℕ) : Finset (Fin n → ι) := Fintype.piFinset (fun _ : Fin n => smallSites k)
  let wide (x : X) (j : ℕ) : Finset (Fin n → ι) := Fintype.piFinset (fun _ : Fin n => largeSites x j)
  let cells (x : X) (j : ℕ) := (wide x j).subtype (fun w => supBin x w = j)
  have hzero (x) (w : Fin n → ι) (i : Fin n) (hi : (π x).real {y | y 0 = w i} = 0) :
      (π x).real (addressCylinder w) = 0 := by
    let := hπ x
    have hle : (π x).real (addressCylinder w) ≤ (π x).real {y | y (i : ℕ) = w i} :=
      measureReal_mono (fun y hy => congrFun hy i)
    rw [show (π x).real {y | y (i : ℕ) = w i} = (π x).real {y | y 0 = w i} from
      stationary_coordinate_mass (π x) (hstat x) i {w i}, hi] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hlarge' (x) (j) (w : Fin n → ι) (hw : supBin x w = j)
      (hc : w ∉ wide x j) : (π x).real (addressCylinder w) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, w i ∉ largeSites x j := by
      simpa only [wide, Fintype.mem_piFinset, not_forall] using hc
    exact hzero x w i (hlarge x j (w i) ((Finset.le_sup (Finset.mem_univ i)).trans_eq hw) hi)
  refine continuous_addressBlockEntropy_of_exponential_bins π hπ n supBin sites cells
    (B := (n : ℝ) * B) (ρ := ρ) (A := A ^ n) (R := R ^ n) hρ₀ hρ₁ (pow_nonneg hR _) hcont ?_ ?_ ?_ ?_
  · intro x k w hw hs
    obtain ⟨i, hi⟩ : ∃ i, w i ∉ smallSites k := by
      simpa only [sites, Fintype.mem_piFinset, not_forall] using hs
    exact hzero x w i (hsmall x k (w i) ((Finset.le_sup (Finset.mem_univ i)).trans_lt hw) hi)
  · intro x j w hw
    exact hlarge' x j w w.2 (by simpa [cells] using hw)
  · intro x j
    let := hπ x
    let E (w : {w : Fin n → ι // supBin x w = j}) := addressCylinder w.val
    let F (i : Fin n) : Set (ℕ → ι) := {y | j ≤ bin x (y i)}
    have hsub : (⋃ w ∈ cells x j, E w) ⊆ ⋃ i, F i := by
      intro y hy
      obtain ⟨w, _, hw⟩ := mem_iUnion₂.mp hy
      have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hn'
        (fun i => bin x (w.val i))
      apply mem_iUnion.mpr ⟨i, ?_⟩
      change j ≤ bin x (y (i : ℕ))
      have hwi : y i = w.val i := congrFun hw i
      rw [hwi, ← hi]
      exact w.2.ge
    have heDisj : Pairwise (Disjoint on E) := by
      intro u v huv
      refine disjoint_left.mpr fun y hyu hyv => huv (Subtype.ext ?_)
      exact hyu.symm.trans hyv
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h => heDisj h)
      (fun _ _ => (addressFiltration.le _ _ (measurableSet_addressCylinder _)))]
    calc
      _ ≤ (π x).real (⋃ i, F i) := measureReal_mono hsub
      _ ≤ ∑ i, (π x).real (F i) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ _i : Fin n, B * ρ ^ j := by
        apply Finset.sum_le_sum
        intro i _
        have hcoord := stationary_coordinate_mass (π x) (hstat x) i {b : ι | j ≤ bin x b}
        exact hcoord.le.trans (htail x j)
      _ = (n : ℝ) * B * ρ ^ j := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro x j
    calc
      _ ≤ ((wide x j).card : ℝ) := by
        have h : (cells x j).card ≤ (wide x j).card := by
          rw [show cells x j = (wide x j).subtype (fun w => supBin x w = j) from rfl, Finset.card_subtype]
          exact Finset.card_filter_le _ _
        exact_mod_cast h
      _ = ((largeSites x j).card : ℝ) ^ n := by
        simp [wide]
      _ ≤ (A * R ^ j) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard x j) _
      _ = A ^ n * (R ^ n) ^ j := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]

omit [MeasurableSingletonClass ι] in
/-- One-letter geometric mass bounds over common finite initial bins
imply the required finite truncation of the stationary first-letter laws. -/
theorem uniform_firstLetter_tight_of_bin_tail {Y : Type*}
    (π : Y → ProbabilityMeasure (ℕ → ι)) (bin : Y → ι → ℕ) (sites : ℕ → Finset ι)
    {B ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hsmall : ∀ x k i, bin x i < k → i ∉ sites k → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0)
    (htail : ∀ x j, (π x : Measure (ℕ → ι)).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ S : Finset ι, ∀ x, (π x : Measure (ℕ → ι)) {y | y 0 ∉ S} ≤ ε := by
  by_cases htop : ε = ∞
  · exact ⟨∅, fun _ => htop ▸ le_top⟩
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul B
  rw [mul_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (ENNReal.toReal_pos hε.ne' htop)).exists
  refine ⟨sites k, fun x => ?_⟩
  let μ : Measure (ℕ → ι) := π x
  let N := {i : ι // bin x i < k ∧ i ∉ sites k}
  have hnull (i : N) : μ {y | y 0 = i.val} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (hsmall x k i i.2.1 i.2.2)).resolve_right (measure_ne_top _ _)
  have hrest : {y : ℕ → ι | y 0 ∉ sites k} ⊆ {y | k ≤ bin x (y 0)} ∪ ⋃ i : N, {y | y 0 = i.val} := by
    intro y hy
    by_cases h : k ≤ bin x (y 0)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨⟨y 0, lt_of_not_ge h, hy⟩, rfl⟩)
  have hbd : μ {y | k ≤ bin x (y 0)} ≤ ε :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp ((htail x k).trans hk.le)
  refine (measure_mono hrest).trans ((measure_union_le _ _).trans ?_)
  rw [measure_iUnion_null hnull, add_zero]
  exact hbd

omit [Countable ι] in
/-- The weighted log-side sum uses the same single-letter mass bounds
as the finite-block entropy argument. -/
theorem continuous_log_side_sum_of_firstLetter_bins (π : X → Measure (ℕ → ι))
    (hπ : ∀ x, IsProbabilityMeasure (π x)) (side : X → ι → ℝ)
    (bin : X → ι → ℕ) (smallSites : ℕ → Finset ι) (largeSites : X → ℕ → Finset ι)
    {B ρ K β : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hβ : 0 < β)
    (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) 1)
    (hπcont : ∀ i, Continuous fun x => (π x).real {y | y 0 = i})
    (hs : ∀ i, Continuous fun x => side x i)
    (hpow : ∀ x i, (π x).real {y | y 0 = i} ≤ K * side x i ^ β)
    (hsmall : ∀ x k i, bin x i < k → i ∉ smallSites k → (π x).real {y | y 0 = i} = 0)
    (hlarge : ∀ x j i, bin x i ≤ j → i ∉ largeSites x j → (π x).real {y | y 0 = i} = 0)
    (hlog : ∀ x i, 0 < (π x).real {y | y 0 = i} → -Real.log (side x i) ≤ (bin x i : ℝ) + 1)
    (htail : ∀ x j, (π x).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j) :
    (∀ x, Summable fun i => (π x).real {y | y 0 = i} * -Real.log (side x i)) ∧
      Continuous (fun x => ∑' i, (π x).real {y | y 0 = i} * -Real.log (side x i)) := by
  classical
  let cells x j := (largeSites x j).subtype (fun i => bin x i = j)
  refine continuous_log_side_sum_of_exponential_bins _ side bin smallSites cells (B := B) hρ₀ hρ₁ hβ
    (fun _ _ => ENNReal.toReal_nonneg) hside hπcont hs hpow hsmall ?_ hlog ?_
  · intro x j i hi
    exact hlarge x j i i.2.le (by simpa [cells] using hi)
  · intro x j
    let := hπ x
    let E (i : {i : ι // bin x i = j}) : Set (ℕ → ι) := {y | y 0 = i.val}
    have hdisj : Pairwise (Disjoint on E) := by
      intro u v huv
      exact disjoint_left.mpr fun y hyu hyv => huv (Subtype.ext (hyu.symm.trans hyv))
    have hmeas (i : {i : ι // bin x i = j}) : MeasurableSet (E i) :=
      (measurable_pi_apply 0) (measurableSet_singleton _)
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h => hdisj h) (fun i _ => hmeas i)]
    apply (measureReal_mono ?_).trans (htail x j)
    intro y hy
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hy
    change j ≤ bin x (y 0)
    rw [show y 0 = i.val from hi, i.2]

/-- The attenuation score is continuous from root-cylinder continuity,
rooted power comparison, and common one-letter geometric side estimates.
The same estimates control tightness, every finite-block entropy and the
expected logarithmic side. The theorem permits zero-sized letters. -/
theorem continuous_stationary_address_attenuation_score_of_firstLetter_bins
    [FirstCountableTopology X] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    (root π : X → ProbabilityMeasure (ℕ → ι)) (side : X → ι → ℝ)
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (ha' : a < 1)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (hroot : ∀ n (w : Fin n → ι), Continuous fun x => (root x : Measure (ℕ → ι)).real (addressCylinder w))
    (bin : X → ι → ℕ) (smallSites : ℕ → Finset ι) (largeSites : X → ℕ → Finset ι)
    {B ρ A R : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hR : 0 ≤ R)
    (hsmall : ∀ x k i, bin x i < k → i ∉ smallSites k → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0)
    (hlarge : ∀ x j i, bin x i ≤ j → i ∉ largeSites x j → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0)
    (htail : ∀ x j, (π x : Measure (ℕ → ι)).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j)
    (hcard : ∀ x j, ((largeSites x j).card : ℝ) ≤ A * R ^ j)
    {q K β : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hβ : 0 < β)
    (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) q) (hs : ∀ i, Continuous fun x => side x i)
    (hpowSide : ∀ x i, (π x : Measure (ℕ → ι)).real {y | y 0 = i} ≤ K * side x i ^ β)
    (hlog : ∀ x i, 0 < (π x : Measure (ℕ → ι)).real {y | y 0 = i} →
      -Real.log (side x i) ≤ (bin x i : ℝ) + 1) (d : ℝ) :
    Continuous fun x => max 0
      ((∫ y, addressInfiniteConditionalInformation (π x : Measure (ℕ → ι)) y ∂(π x : Measure (ℕ → ι))) /
        (∫ y, addressLogContraction (side x) y ∂(π x : Measure (ℕ → ι))) - d) := by
  have htight := stationary_addressLaw_isTight_of_firstLetter π hstat
    (uniform_firstLetter_tight_of_bin_tail π bin smallSites hρ₀ hρ₁ hsmall htail)
  have hc := continuous_stationary_addressCylinder_of_root_cylinders root π hstat hC ha hpow htight hroot
  have hletter (i : ι) : Continuous fun x => (π x : Measure (ℕ → ι)).real {y | y 0 = i} := by
    simpa only [addressCylinder_one_eq] using hc 1 (fun _ => i)
  have hblock (n) := continuous_addressBlockEntropy_of_firstLetter_bins
    (fun x => (π x : Measure (ℕ → ι))) (fun x => (π x).property) hstat bin smallSites largeSites
      hρ₀ hρ₁ hR hsmall hlarge htail hcard n (hc n)
  have hcontraction := continuous_log_side_sum_of_firstLetter_bins
    (fun x => (π x : Measure (ℕ → ι))) (fun x => (π x).property) side bin smallSites largeSites
      hρ₀ hρ₁ hβ (fun x i => ⟨(hside x i).1, (hside x i).2.trans hq₁.le⟩)
      hletter hs hpowSide hsmall hlarge hlog htail
  refine continuous_stationary_address_attenuation_score_of_powerComparison
    (fun x => (root x : Measure (ℕ → ι))) (fun x => (π x : Measure (ℕ → ι))) side
      (fun x => (root x).property) (fun x => (π x).property) hstat hC ha ha' hpow hblock
      hq₀ hq₁ hside ?_ hcontraction d
  intro x i hz
  have hb := hpowSide x i
  rw [hz, Real.zero_rpow hβ.ne', mul_zero] at hb
  exact le_antisymm hb ENNReal.toReal_nonneg

end AddressScore

end ABG5
