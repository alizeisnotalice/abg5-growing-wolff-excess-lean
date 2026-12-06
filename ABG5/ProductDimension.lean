module

public import Harmonic.MeasureDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal

section Products
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

omit [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] in
/-- The max product metric makes equal-radius balls exact rectangles. -/
theorem local_dimension_product (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {x : X} {y : Y} (hx : x ∈ μ.support)
    (hy : y ∈ ν.support) {d e : ℝ}
    (hd : Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d))
    (he : Tendsto (localDimensionQuotient ν y) (𝓝[>] 0) (𝓝 e)) :
    Tendsto (localDimensionQuotient (μ.prod ν) (x,y)) (𝓝[>] 0) (𝓝 (d+e)) := by
  apply (hd.add he).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  have hm := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr0)
  have hn := (Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds y hr0)
  change _ + _ = Real.log ((μ.prod ν) (ball (x,y) r)).toReal / Real.log r
  rw [← ball_prod_same, Measure.prod_prod, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)).ne'
      (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)).ne', add_div]
  rfl

omit [BorelSpace X] [BorelSpace Y] in
theorem ae_local_dimension_product (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d e : ℝ≥0}
    (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d:ℝ)))
    (he : ∀ᵐ y ∂ν, Tendsto (localDimensionQuotient ν y) (𝓝[>] 0) (𝓝 (e:ℝ))) :
    ∀ᵐ z ∂μ.prod ν, Tendsto (localDimensionQuotient (μ.prod ν) z) (𝓝[>] 0) (𝓝 ((d+e:ℝ≥0):ℝ)) := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)
  have hsx : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  have hsy : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  filter_upwards [h1.tendsto_ae.eventually (hsx.and hd), h2.tendsto_ae.eventually (hsy.and he)]
    with z hz hz'
  exact local_dimension_product μ ν hz.1 hz'.1 hz.2 hz'.2

theorem exact_dimension_product (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hprod : μ.prod ν ≠ 0) {d e : ℝ≥0}
    (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d:ℝ)))
    (he : ∀ᵐ y ∂ν, Tendsto (localDimensionQuotient ν y) (𝓝[>] 0) (𝓝 (e:ℝ))) :
    upperHausdorffDimension (μ.prod ν) = ((d+e : ℝ≥0) : ENNReal) := by
  apply upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient hprod
  exact ae_local_dimension_product μ ν hd he

end Products

/-- The Lebesgue factor has exact local dimension one at every interior
point of a bounded open interval. -/
theorem interval_local_dimension {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (localDimensionQuotient (volume.restrict (Ioo a b)) x) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  have hlim := Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log 2)
  apply (show Tendsto (fun r : ℝ => Real.log 2 / Real.log r + 1) (𝓝[>] 0) (𝓝 1) by
    simpa using hlim.add_const 1).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < min δ 1 by positivity))]
    with r hr hr'
  have hr0 : 0 < r := hr
  have hrδ : r < δ := lt_of_lt_of_le hr' (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le hr' (min_le_right _ _)
  have he : ball x r ⊆ Ioo a b := (Metric.ball_subset_ball hrδ.le).trans hsub
  unfold localDimensionQuotient
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr he, Real.volume_ball,
    ENNReal.toReal_ofReal (by positivity), Real.log_mul (by norm_num) hr0.ne', add_div,
    div_self (Real.log_neg hr0 hr1).ne]

/-- Above the full-carrier dimension, the measure's balls have the indicated
lower mass bound at arbitrarily small radii almost everywhere. -/
theorem ae_frequently_le_ball_of_upperHausdorffDimension_lt {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {d : ℝ≥0}
    (hd : upperHausdorffDimension μ < (d : ℝ≥0∞)) :
    ∀ᵐ x ∂μ, ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r) := by
  obtain ⟨A, hA, hfull, hdim⟩ := exists_full_carrier_dimH_lt hd
  let bad : Set X := {x ∈ A | ¬ ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)}
  have hbad : μ bad = 0 := by
    by_contra hmass
    have hlow := le_dimH_of_eventually_ball_le (μ := μ) (s := bad) (d := d) hmass (by
      intro x hx
      exact (not_frequently.mp hx.2).mono fun _ hr => (lt_of_not_ge hr).le)
    exact (not_le_of_gt hdim) (hlow.trans (dimH_mono fun _ hx => hx.1))
  have hav : ∀ᵐ x ∂μ, x ∈ A := mem_ae_iff.mpr hfull
  have havoid : ∀ᵐ x ∂μ, x ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hav, havoid] with x hx ha
  by_contra h
  exact ha ⟨hx, h⟩

/-- A finite measure has a full Borel carrier whose product with a bounded
interval has dimension at most the carrier exponent plus one. -/
theorem exists_full_carrier_prod_interval_of_dim_lt {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (a b : ℝ) {d : ℝ≥0}
    (hd : upperHausdorffDimension μ < (d : ℝ≥0∞)) :
    ∃ A : Set X, MeasurableSet A ∧ μ Aᶜ = 0 ∧
      dimH (A ×ˢ Ioo a b) ≤ ((d + 1 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨N, hNsub, hN, hNnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_frequently_le_ball_of_upperHausdorffDimension_lt μ hd))
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  refine ⟨Nᶜ, hN.compl, by simpa using hNnull, ?_⟩
  apply dimH_le_of_frequently_le_ball (μ := μ.prod ν)
  intro z hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo z.2 hz.2
  have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball z.1 r) := by
    by_contra h
    exact hz.1 (hNsub h)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall := hpos.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
  apply (hfreq.and_eventually hsmall).mono
  intro r ⟨hr, hr0, hrδ⟩
  have hball := (Metric.ball_subset_ball (le_of_lt hrδ)).trans hsub
  have hn : ν (ball z.2 r) = ENNReal.ofReal (2 * r) := by
    change (volume.restrict (Ioo a b)) (ball z.2 r) = _
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hball, Real.volume_ball]
  have hp : ENNReal.ofReal r ^ ((d : ℝ) + 1) = ENNReal.ofReal r ^ (d : ℝ) * ENNReal.ofReal r := by
    rw [ENNReal.rpow_add_of_nonneg (d : ℝ) (1 : ℝ) d.2 zero_le_one, ENNReal.rpow_one]
  rw [← ball_prod_same, Measure.prod_prod, hn, NNReal.coe_add, NNReal.coe_one, hp]
  exact mul_le_mul' hr (ENNReal.ofReal_le_ofReal (by linarith))

private theorem upperHausdorffDimension_prod_interval {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (a b : ℝ) {d : ℝ≥0}
    (hd : upperHausdorffDimension μ < (d : ℝ≥0∞)) :
    upperHausdorffDimension (μ.prod (volume.restrict (Ioo a b))) ≤ ((d + 1 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨A, hA, hAfull, hdim⟩ := exists_full_carrier_prod_interval_of_dim_lt μ a b hd
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have ha : ∀ᵐ x ∂μ, x ∈ A := mem_ae_iff.mpr hAfull
  have hb : ∀ᵐ y ∂ν, y ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  refine (upperHausdorffDimension_le_dimH (hA.prod measurableSet_Ioo) ?_).trans hdim
  apply mem_ae_iff.mp
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually ha,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae.eventually hb]
    with _ hx hy
  exact ⟨hx, hy⟩

/-- Tensoring a finite measure with Lebesgue measure increases its upper
full-carrier Hausdorff dimension by at most one, even for a mixture of
components with different local dimensions. -/
theorem upperHausdorffDimension_prod_lebesgue_le {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    upperHausdorffDimension (μ.prod (volume : Measure ℝ)) ≤ upperHausdorffDimension μ + 1 := by
  let strips : ℕ → Set (X × ℝ) := fun j => univ ×ˢ Ioo (-(j : ℝ) - 1) (j + 1)
  have hcover : ⋃ j, strips j = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨j, hj⟩ := exists_nat_gt |z.2|
    exact mem_iUnion.mpr ⟨j, mem_univ z.1, by
      have hh := abs_lt.mp hj
      constructor <;> linarith [hh.1, hh.2]⟩
  rw [upperHausdorffDimension_eq_iSup_restrict (s := strips) (by simp [hcover])]
  apply iSup_le
  intro j
  rw [show (μ.prod (volume : Measure ℝ)).restrict (strips j) =
      μ.prod (volume.restrict (Ioo (-(j : ℝ) - 1) (j + 1))) by
    simpa [strips] using (Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ))
      univ (Ioo (-(j : ℝ) - 1) (j + 1))).symm]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have h1 : (1 : ℝ≥0∞) ≤ c := le_of_lt ((le_add_self : 1 ≤ upperHausdorffDimension μ + 1).trans_lt hc)
  have hsub : upperHausdorffDimension μ < c - 1 := by
    rw [← ENNReal.add_lt_add_iff_right ENNReal.one_ne_top, tsub_add_cancel_of_le h1]
    exact hc
  obtain ⟨u, hu, huc⟩ := exists_between hsub
  have huTop : u ≠ ⊤ := ne_top_of_lt huc
  have hu' : upperHausdorffDimension μ < (u.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal huTop]
  refine (upperHausdorffDimension_prod_interval μ _ _ hu').trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal huTop, ENNReal.coe_one]
  have huAdd := ENNReal.add_lt_add_right ENNReal.one_ne_top huc
  rw [tsub_add_cancel_of_le h1] at huAdd
  exact huAdd.le

/-- Tensoring an exact-dimensional probability with all of Lebesgue measure
increases its upper full-carrier Hausdorff dimension by exactly one. -/
theorem dimension_times_lebesgue_of_nonzero {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {d : ℝ≥0}
    (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d:ℝ))) :
    upperHausdorffDimension (μ.prod (volume : Measure ℝ)) = ((d+1 : ℝ≥0) : ENNReal) := by
  let I := fun j : ℕ => Ioo (-(j:ℝ)-1) ((j:ℝ)+1)
  let strips := fun j : ℕ => (univ : Set X) ×ˢ I j
  have hcover : ⋃ j, strips j = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨j,hj⟩ := exists_nat_gt |z.2|
    have hh := abs_lt.mp hj
    exact mem_iUnion.mpr ⟨j, mem_univ z.1, by dsimp [I]; constructor <;> linarith [hh.1,hh.2]⟩
  rw [upperHausdorffDimension_eq_iSup_restrict (s := strips) (by simp [hcover])]
  have hdim (j : ℕ) :
      upperHausdorffDimension ((μ.prod (volume : Measure ℝ)).restrict (strips j)) =
        ((d+1 : ℝ≥0) : ENNReal) := by
    have hI : 0 < (volume : Measure ℝ) (I j) := by
      simp only [I, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hmass : μ.prod (volume.restrict (I j)) ≠ 0 := by
      intro hz
      have hzero := congrArg (fun m : Measure (X × ℝ) => m univ) hz
      simp [← univ_prod_univ, Measure.prod_prod, hI.ne', Measure.measure_univ_ne_zero.mpr hμ] at hzero
    have he : ∀ᵐ x ∂volume.restrict (I j),
        Tendsto (localDimensionQuotient (volume.restrict (I j)) x) (𝓝[>] 0) (𝓝 ((1 : ℝ≥0):ℝ)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx => interval_local_dimension hx
    rw [show (μ.prod (volume : Measure ℝ)).restrict (strips j) =
      μ.prod (volume.restrict (I j)) by
        simpa [strips] using (Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ)) univ (I j)).symm]
    exact exact_dimension_product μ _ hmass hd he
  simp only [hdim, iSup_const]

theorem dimension_times_lebesgue {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℝ≥0}
    (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d:ℝ))) :
    upperHausdorffDimension (μ.prod (volume : Measure ℝ)) = ((d+1 : ℝ≥0) : ENNReal) :=
  dimension_times_lebesgue_of_nonzero μ (Measure.measure_univ_ne_zero.mp (by simp)) hd

end ABG5
