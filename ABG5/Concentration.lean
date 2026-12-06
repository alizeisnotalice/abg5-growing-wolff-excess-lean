module

public import Harmonic.MeasureDimension
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace ABG5
open MeasureTheory Harmonic Set Metric Filter
open scoped ENNReal NNReal Topology

/-- At most k cells, each confined to a radius-r ball about each of its own
points. No null-grid-boundary or measurability condition on the cells is needed. -/
theorem mass_of_cell_list {X I : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (code : X → I) (S : Finset I) (r : ℝ) (b : ENNReal)
    (hdiam : ∀ x y, code x = code y → dist y x < r) :
    μ {x | code x ∈ S} ≤ μ {x | b < μ (ball x r)} + S.card*b := by
  classical
  let bad := {x | b < μ (ball x r)}
  let goodCell := fun i => {x | code x = i ∧ x ∉ bad}
  have hc : ∀ i, μ (goodCell i) ≤ b := by
    intro i
    rcases (goodCell i).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · simp [he]
    · have hs : goodCell i ⊆ ball z r := fun y hy => hdiam z y (hz.1.trans hy.1.symm)
      exact (measure_mono hs).trans (le_of_not_gt hz.2)
  have hcover : {x | code x ∈ S} ⊆ bad ∪ ⋃ i ∈ S, goodCell i := by
    intro x hx
    by_cases h : x ∈ bad
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.mpr ⟨code x, hx, rfl, h⟩)
  apply (measure_mono hcover).trans
  apply (measure_union_le _ _).trans
  apply add_le_add_right
  refine (measure_biUnion_finset_le S goodCell).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := S) (f := fun i => μ (goodCell i)) (g := fun _ => b) (fun i _ => hc i)

theorem measure_vanishing_events {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (B : ℕ → Set X) (hm : ∀ j, MeasurableSet (B j))
    (hv : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ B j) : Tendsto (fun j => μ (B j)) atTop (𝓝 0) := by
  let U := fun j => ⋃ i ≥ j, B i
  have hanti : Antitone U := by
    intro i j hij x hx
    obtain ⟨l, hl, h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨l, hij.trans hl, h⟩
  have hzero : μ (⋂ j, U j) = 0 := by
    suffices h : (⋂ j, U j)ᶜ ∈ ae μ by simpa using mem_ae_iff.mp h
    filter_upwards [hv] with x hx hxU
    obtain ⟨j,hj⟩ := eventually_atTop.mp hx
    obtain ⟨l, hl, h⟩ := mem_iUnion₂.mp (mem_iInter.mp hxU j)
    exact hj l hl h
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := U)
    (fun j => (MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun j => measure_mono (fun x hx => mem_iUnion₂.mpr ⟨j,le_rfl,hx⟩))

/-- A pointwise exact-dimensional law provides a uniform exceptional mass
tending to zero at every sequence of positive radii tending to zero. -/
theorem mass_large_balls_tends_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {d : ℝ} (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d))
    {a : ℝ≥0} (ha : (a:ℝ) < d) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun j => μ {x | (ENNReal.ofReal (r j))^(a:ℝ) < μ (ball x (r j))})
      atTop (𝓝 0) := by
  let B (j : ℕ) := {x | (ENNReal.ofReal (r j))^(a:ℝ) < μ (ball x (r j))}
  have hm (j : ℕ) : MeasurableSet (B j) := by
    have hball : Measurable fun x => μ (ball x (r j)) :=
      measurable_measure_prodMk_left (ν := μ) (s := {z : X × X | dist z.2 z.1 < r j})
        (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    exact measurableSet_lt measurable_const hball
  apply measure_vanishing_events μ B hm
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [hd,hs] with x hx hxs
  apply hr.eventually (p := fun v => ¬ (ENNReal.ofReal v)^(a:ℝ) < μ (ball x v))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)),
    hx.eventually (Ioi_mem_nhds ha)] with ρ hρ hρ1 hquot
  have hr0 : 0 < ρ := hρ
  have hmass : 0 < μ (ball x ρ) := (Measure.mem_support_iff_forall x).mp hxs _ (ball_mem_nhds x hr0)
  have hl : Real.log (μ (ball x ρ)).toReal < (a:ℝ)*Real.log ρ :=
    (lt_div_iff_of_neg (Real.log_neg hr0 hρ1)).mp hquot
  have hpow := (Real.lt_rpow_iff_log_lt (ENNReal.toReal_pos hmass.ne' (measure_ne_top μ _)) hr0).mpr hl
  apply not_lt_of_ge
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (ball x ρ)), ENNReal.ofReal_rpow_of_pos hr0]
  exact ENNReal.ofReal_le_ofReal hpow.le

/-- Exact dimensionality suppresses every list of cells whose cardinality
times the upper good-cell mass tends to zero. All lists share the same cutoff. -/
theorem concentration_of_exact_dimension {X I : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {d : ℝ} (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d))
    {a : ℝ≥0} (ha : (a:ℝ) < d) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    (code : ℕ → X → I) (k : ℕ → ℕ) (hc : ∀ j x y, code j x = code j y → dist y x < r j)
    (hk : Tendsto (fun j => (k j : ENNReal)*(ENNReal.ofReal (r j))^(a:ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → μ {x | code j x ∈ S} < ε := by
  have hb := mass_large_balls_tends_zero μ hd ha r hr
  have ht := (hb.add hk).eventually_lt_const (show (0 : ENNReal)+0 < ε by simpa using hε)
  filter_upwards [ht] with j hj S hS
  apply lt_of_le_of_lt (mass_of_cell_list μ (code j) S (r j) ((ENNReal.ofReal (r j))^(a:ℝ)) (hc j))
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_left (Nat.cast_le.mpr hS) _) _) hj

/-- Uniform epsilon-delta absolute continuity with only the dominated law
finite. This transports small lists between equivalent finite-pole root laws. -/
theorem uniform_small_of_ac {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure ν] (hac : ν ≪ μ) {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ : ENNReal, 0 < δ ∧ ∀ S : Set X, MeasurableSet S → μ S < δ → ν S < ε := by
  classical
  by_contra! h
  let q := fun j : ℕ => (2:ENNReal)⁻¹^j
  have hq (j : ℕ) : 0 < q j := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  choose B hB hμ hν using fun j => h (q j) (hq j)
  have ht : (∑' j, μ (B j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun j => (hμ j).le))
    simpa only [q, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤)
  have hv := hac.ae_le (ae_eventually_notMem ht)
  have hh := (measure_vanishing_events ν B hB hv).eventually_lt_const hε
  obtain ⟨j,hj⟩ := hh.exists
  exact (hν j).not_gt hj

theorem concentration_of_dominated_exact_dimension {X I : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : ν ≪ μ)
    {d : ℝ} (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d))
    {a : ℝ≥0} (ha : (a:ℝ) < d) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    (code : ℕ → X → I) (k : ℕ → ℕ) (hc : ∀ j x y, code j x = code j y → dist y x < r j)
    (hm : ∀ j (S : Finset I), MeasurableSet {x | code j x ∈ S})
    (hk : Tendsto (fun j => (k j : ENNReal)*(ENNReal.ofReal (r j))^(a:ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j → ν {x | code j x ∈ S} < ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_small_of_ac hac hε
  filter_upwards [concentration_of_exact_dimension μ hd ha r hr code k hc hk hδ] with j hj S hS
  exact h _ (hm j S) (hj S hS)

end ABG5
