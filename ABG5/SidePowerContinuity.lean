module

public import ABG5.ScoreContinuity
public import Mathlib.Data.Set.Card

@[expose] public section

namespace ABG5

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {ι X : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

private def sideLogBin (s : ℝ) : ℕ :=
  if 0 < s then ⌊-Real.log s⌋₊ else 0

private theorem side_le_of_le_sideLogBin {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    {j : ℕ} (hj : j ≤ sideLogBin s) : s ≤ Real.exp (-(j:ℝ)) := by
  rcases eq_or_lt_of_le h₀ with rfl | hs
  · exact (Real.exp_pos _).le
  rw [sideLogBin, ite_eq_left hs] at hj
  have h := (Nat.le_floor_iff (neg_nonneg.mpr (Real.log_nonpos hs.le h₁))).mp hj
  rw [← Real.exp_log hs]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem exp_neg_succ_lt_of_sideLogBin_le {s : ℝ} (hs : 0 < s) {j : ℕ}
    (hj : sideLogBin s ≤ j) : Real.exp (-(j:ℝ)-1) < s := by
  rw [sideLogBin, ite_eq_left hs] at hj
  have h := Nat.lt_floor_add_one (-Real.log s)
  have hj' : (⌊-Real.log s⌋₊ : ℝ) ≤ j := by exact_mod_cast hj
  rw [← Real.exp_log hs]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem measurableSet_firstSide (side : ι → ℝ) (u : ℝ) :
    MeasurableSet {y : ℕ → ι | side (y 0) ≤ u} := by
  change MeasurableSet ((fun y : ℕ → ι ↦ y 0) ⁻¹' {i | side i ≤ u})
  exact (measurable_pi_apply (X := fun _ : ℕ => ι) 0) (Set.to_countable _).measurableSet

private theorem exp_neg_rpow_nat (a : ℝ) (j : ℕ) :
    (Real.exp (-(j:ℝ)))^a = (Real.exp (-a))^j := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp, ← Real.exp_nat_mul]
  congr 1
  ring

private structure RootSideBins (π : X → ProbabilityMeasure (ℕ → ι)) (side : X → ι → ℝ)
    (B ρ A R β : ℝ) where
  bin : X → ι → ℕ
  small : ℕ → Finset ι
  large : X → ℕ → Finset ι
  atom_le : ∀ x i, (π x : Measure (ℕ → ι)).real {y | y 0 = i} ≤ B * side x i ^ β
  ae_pos : ∀ x, ∀ᵐ y ∂(π x : Measure (ℕ → ι)), 0 < side x (y 0)
  small_zero : ∀ x k i, bin x i < k → i ∉ small k → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0
  large_zero : ∀ x j i, bin x i ≤ j → i ∉ large x j → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0
  tail_le : ∀ x j, (π x : Measure (ℕ → ι)).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j
  card_le : ∀ x j, ((large x j).card : ℝ) ≤ A * R ^ j
  log_le : ∀ x i, 0 < (π x : Measure (ℕ → ι)).real {y | y 0 = i} →
    -Real.log (side x i) ≤ (bin x i : ℝ) + 1

private def rootSideBins
    (root π : X → ProbabilityMeasure (ℕ → ι)) (side : X → ι → ℝ)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) 1)
    (hFinite : ∀ u > 0, {i : ι | ∃ x, u ≤ side x i}.Finite)
    {A d B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hCount : ∀ x u, 0 < u → (({i : ι | u ≤ side x i}).ncard : ℝ) ≤ A * u ^ (-d))
    (hRootTail : ∀ x u, 0 < u → u ≤ 1 →
      (root x : Measure (ℕ → ι)).real {y | side x (y 0) ≤ u} ≤ B * u ^ β) :
    RootSideBins π side (C * B ^ a) (Real.exp (-(β * a))) (A * Real.exp d) (Real.exp d) (β * a) := by
  classical
  let β' := β*a
  let B' := C*B^a
  have hβ' : 0 < β' := mul_pos hβ ha
  have hTail (x : X) (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) :
      (π x : Measure (ℕ → ι)).real {y | side x (y 0) ≤ u} ≤ B'*u^β' := by
    have hComp := (addressLaw_powerBounds _ _ (hpow x)).2
    calc
      _ ≤ C*((root x : Measure (ℕ → ι)).real {y | side x (y 0) ≤ u})^a :=
        hComp _ (measurableSet_firstSide (side x) u)
      _ ≤ C*(B*u^β)^a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (hRootTail x u hu hu₁) ha.le) hC.le
      _ = B'*u^β' := by
        dsimp [B',β']
        rw [Real.mul_rpow hB (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le, mul_assoc]
  have hlim : Tendsto (fun u : ℝ => B' * u ^ β') (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => B' * u ^ β') :=
      continuous_const.mul (Real.continuous_rpow_const hβ'.le)
    have hp := hc.continuousWithinAt (s := Ioi 0) (x := 0)
    change Tendsto (fun u : ℝ => B' * u ^ β') (𝓝[>] 0) (𝓝 (B' * (0 : ℝ) ^ β')) at hp
    simpa only [Real.zero_rpow hβ'.ne', mul_zero] using hp
  have hzero (x : X) : (π x : Measure (ℕ → ι)).real {y | side x (y 0) ≤ 0} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with u hu hu₁
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hTail x u hu hu₁.le)
    intro y hy
    exact (show side x (y 0) ≤ 0 from hy).trans hu.le
  have hPosAE (x : X) : ∀ᵐ y ∂(π x : Measure (ℕ → ι)), 0 < side x (y 0) := by
    rw [ae_iff]
    simpa only [not_lt] using ((ENNReal.toReal_eq_zero_iff _).mp (hzero x)).resolve_right (measure_ne_top _ _)
  have hAtom (x : X) (i : ι) :
      (π x : Measure (ℕ → ι)).real {y | y 0 = i} ≤ B' * (side x i) ^ β' := by
    rcases eq_or_lt_of_le (hside x i).1 with hi | hi
    · rw [← hi, Real.zero_rpow hβ'.ne', mul_zero, ← hzero x]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro y hy
      change y 0 = i at hy
      change side x (y 0) ≤ 0
      rw [hy, ← hi]
    · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hTail x _ hi (hside x i).2)
      intro y hy
      change y 0 = i at hy
      change side x (y 0) ≤ side x i
      rw [hy]
  have hPos (x : X) (i : ι) (hp : 0 < (π x : Measure (ℕ → ι)).real {y | y 0 = i}) :
      0 < side x i := by
    by_contra! hg
    have hs₀ : side x i = 0 := le_antisymm hg (hside x i).1
    have hh := hAtom x i
    rw [hs₀,Real.zero_rpow hβ'.ne',mul_zero] at hh
    exact (not_lt_of_ge hh) hp
  let bin (x : X) (i : ι) := sideLogBin (side x i)
  let small (j : ℕ) := (hFinite (Real.exp (-(j:ℝ))) (Real.exp_pos _)).toFinset
  let largeFinite (x : X) (j : ℕ) :
      {i : ι | Real.exp (-(j:ℝ)-1) ≤ side x i}.Finite :=
    (hFinite _ (Real.exp_pos _)).subset (fun i hi ↦ ⟨x,hi⟩)
  let large (x : X) (j : ℕ) := (largeFinite x j).toFinset
  refine ⟨bin, small, large, hAtom, hPosAE, ?_, ?_, ?_, ?_, ?_⟩
  · intro x k i hin hout
    by_contra hn
    have hi := hPos x i (lt_of_le_of_ne measureReal_nonneg (fun h ↦ hn h.symm))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hin)
    have hh := exp_neg_succ_lt_of_sideLogBin_le hi (Nat.lt_succ_iff.mp hin)
    have he : Real.exp (-(j:ℝ)-1) = Real.exp (-(↑(j+1):ℝ)) := by push_cast; ring_nf
    exact hout (by
      simp only [small,Finite.mem_toFinset]
      exact ⟨x,he ▸ hh.le⟩)
  · intro x j i hin hout
    by_contra hn
    have hi := hPos x i (lt_of_le_of_ne measureReal_nonneg (fun h ↦ hn h.symm))
    apply hout
    simp only [large,Finite.mem_toFinset]
    exact (exp_neg_succ_lt_of_sideLogBin_le hi hin).le
  · intro x j
    have hu : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    have h := hTail x _ (Real.exp_pos _) hu
    rw [exp_neg_rpow_nat] at h
    refine (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _)).trans h
    exact side_le_of_le_sideLogBin (hside x (y 0)).1 (hside x (y 0)).2 hy
  · intro x j
    have h := hCount x (Real.exp (-(j:ℝ)-1)) (Real.exp_pos _)
    have hpow' : (Real.exp (-(j:ℝ)-1))^(-d) = Real.exp d * (Real.exp d)^j := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hpow', ← mul_assoc] at h
    have he : (↑(large x j) : Set ι) = {i | Real.exp (-(j:ℝ)-1) ≤ side x i} := by
      simp [large]
    rwa [← Set.ncard_coe_finset,he]
  · intro x i hp
    have hi := hPos x i hp
    simpa only [bin,sideLogBin,ite_eq_left hi] using (Nat.lt_floor_add_one (-Real.log (side x i))).le

/-- Side-count bounds and a power bound under the actual root law supply
the bins, entropy tightness and logarithmic moment bounds for attenuation.
Dormant sites of side zero are allowed. -/
theorem continuous_stationary_score_of_root_side_power
    [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    [TopologicalSpace X] [FirstCountableTopology X]
    (root π : X → ProbabilityMeasure (ℕ → ι)) (side : X → ι → ℝ)
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (ha' : a < 1)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (hroot : ∀ n (w : Fin n → ι), Continuous fun x => (root x : Measure (ℕ → ι)).real (addressCylinder w))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hside : ∀ x i, side x i ∈ Icc (0:ℝ) q) (hs : ∀ i, Continuous fun x => side x i)
    (hFinite : ∀ u > 0, {i : ι | ∃ x, u ≤ side x i}.Finite)
    {A d B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hCount : ∀ x u, 0 < u → (({i : ι | u ≤ side x i}).ncard : ℝ) ≤ A*u^(-d))
    (hRootTail : ∀ x u, 0 < u → u ≤ 1 →
      (root x : Measure (ℕ → ι)).real {y | side x (y 0) ≤ u} ≤ B*u^β) (dim : ℝ) :
    Continuous fun x => max 0
      ((∫ y, addressInfiniteConditionalInformation (π x : Measure (ℕ → ι)) y ∂(π x : Measure (ℕ → ι))) /
        (∫ y, addressLogContraction (side x) y ∂(π x : Measure (ℕ → ι))) - dim) := by
  let data := rootSideBins root π side hC ha hpow
    (fun x i => ⟨(hside x i).1, (hside x i).2.trans hq₁.le⟩) hFinite hB hβ hCount hRootTail
  have hβ' : 0 < β * a := mul_pos hβ ha
  have hρ₁ : Real.exp (-(β * a)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ')
  exact continuous_stationary_address_attenuation_score_of_firstLetter_bins root π side
    hstat hC ha ha' hpow hroot data.bin data.small data.large
    (Real.exp_pos _).le hρ₁ (Real.exp_pos _).le data.small_zero data.large_zero data.tail_le data.card_le
    hq₀ hq₁ hβ' hside hs data.atom_le data.log_le dim

/-- Root-law side tails and finite side counts give the two stationary
first-letter moments. Letters of zero side have stationary mass zero. -/
theorem stationary_address_moments_of_root_side_power
    (root ν : Measure (ℕ → ι)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν] (side : ι → ℝ)
    (hstat : MeasurePreserving (addressShift 1) ν ν)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (hpow : AddressPowerComparison ν root C a)
    (hside : ∀ i, side i ∈ Icc (0 : ℝ) 1)
    (hFinite : ∀ u > 0, {i : ι | u ≤ side i}.Finite)
    {A d B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hCount : ∀ u, 0 < u → (({i : ι | u ≤ side i}).ncard : ℝ) ≤ A * u ^ (-d))
    (hRootTail : ∀ u, 0 < u → u ≤ 1 → root.real {y | side (y 0) ≤ u} ≤ B * u ^ β) :
    (Summable fun i => Real.negMulLog (ν.real {y | y 0 = i})) ∧
      Integrable (addressLogContraction side) ν ∧ ∀ᵐ y ∂ν, 0 < side (y 0) := by
  classical
  let data := rootSideBins (X := Unit) (fun _ => ⟨root, inferInstance⟩)
    (fun _ => ⟨ν, inferInstance⟩) (fun _ => side)
    hC ha (fun _ => hpow) (fun _ => hside) (fun u hu => by simpa using hFinite u hu)
    hB hβ (fun _ => hCount) (fun _ => hRootTail)
  have hβ' : 0 < β * a := mul_pos hβ ha
  have hρ : 0 ≤ Real.exp (-(β * a)) := (Real.exp_pos _).le
  have hρ₁ : Real.exp (-(β * a)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ')
  have hentropy := continuous_addressBlockEntropy_of_firstLetter_bins (X := Unit)
    (fun _ => ν) (fun _ => inferInstance) (fun _ => hstat) data.bin data.small data.large
    hρ hρ₁ (Real.exp_pos _).le data.small_zero data.large_zero data.tail_le data.card_le
    1 (fun _ => continuous_const)
  have hlog := continuous_log_side_sum_of_firstLetter_bins (X := Unit)
    (fun _ => ν) (fun _ => inferInstance) (fun _ => side) data.bin data.small data.large
    hρ hρ₁ hβ' (fun _ => hside) (fun _ => continuous_const) (fun _ => continuous_const)
    data.atom_le data.small_zero data.large_zero data.log_le data.tail_le
  exact ⟨summable_addressMarginalEntropy_of_block_one ν (hentropy.1 ()),
    (addressLogContraction_integral_eq_tsum ν side hside (hlog.1 ())).1, data.ae_pos ()⟩

end

end ABG5
