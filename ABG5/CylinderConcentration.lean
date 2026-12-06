module

public import ABG5.CylinderDimension
public import ABG5.Concentration

@[expose] public section
namespace ABG5
open Set Harmonic MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

/-- Small-list concentration for the ordinary Brownian exit law of the true
comparison product, localized to an arbitrary bounded transverse strip.
The index and cell cardinality can both vary with the scale. -/
theorem actual_product_small_lists_open {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (p : Ambient (n+1)) (hp : dropLast p ∈ D)
    {d : ℝ≥0} (hd : ∀ᵐ x ∂harmonicMeasure D (dropLast p),
      Tendsto (localDimensionQuotient (harmonicMeasure D (dropLast p)) x) (𝓝[>] 0) (𝓝 (d:ℝ)))
    (a b : ℝ) {q : ℝ≥0} (hq : (q:ℝ) < (d:ℝ)+1) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    {I : Type*} (code : ℕ → Ambient n × ℝ → I) (k : ℕ → ℕ)
    (hc : ∀ j x y, code j x = code j y → dist y x < r j)
    (hm : ∀ j (S : Finset I), MeasurableSet {z | code j z ∈ S})
    (hk : Tendsto (fun j => (k j : ENNReal)*(ENNReal.ofReal (r j))^(q:ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j →
      harmonicMeasure (dropLast ⁻¹' D) p {v | code j (splitPoint v) ∈ S ∧
        (splitPoint v).2 ∈ Ioo a b} < ε := by
  let M := harmonicMeasure D (dropLast p)
  let N := harmonicMeasure (dropLast ⁻¹' D) p
  let B := (univ : Set (Ambient n)) ×ˢ Ioo a b
  let ν := (N.map splitPoint).restrict B
  let μ := M.prod (volume.restrict (Ioo a b))
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Ioo
  have : IsFiniteMeasure M := harmonicMeasure_finite _ _
  have : IsFiniteMeasure N := harmonicMeasure_finite _ _
  have hclass : ν ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hzero
    have hprod : μ = (M.prod volume).restrict B := by
      simpa [μ,B] using Measure.prod_restrict (μ := M) (ν := (volume : Measure ℝ)) univ (Ioo a b)
    rw [hprod, Measure.restrict_apply hS] at hzero
    rw [show ν = (N.map splitPoint).restrict B from rfl, Measure.restrict_apply hS,
      Measure.map_apply (measurable_splitPoint n) (hS.inter hB)]
    exact (harmonic_cylinder_null_iff_open p hD hp (hS.inter hB)).mpr hzero
  have he : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (localDimensionQuotient (volume.restrict (Ioo a b)) x) (𝓝[>] 0) (𝓝 ((1 : ℝ≥0):ℝ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => interval_local_dimension hx
  have hx := ae_local_dimension_product M (volume.restrict (Ioo a b)) hd he
  have hlim := concentration_of_dominated_exact_dimension μ ν hclass hx hq r hr code k hc hm hk hε
  filter_upwards [hlim] with j hj S hS
  have h := hj S hS
  rw [show ν = (N.map splitPoint).restrict B from rfl, Measure.restrict_apply (hm _ _),
    Measure.map_apply (measurable_splitPoint n) ((hm _ _).inter hB)] at h
  simpa [N,B,Set.preimage, Set.mem_prod] using h

theorem actual_product_small_lists {n : ℕ} (_hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (_hb : Bornology.IsBounded D) (p : Ambient (n+1)) (hp : dropLast p ∈ D)
    {d : ℝ≥0} (hd : ∀ᵐ x ∂harmonicMeasure D (dropLast p),
      Tendsto (localDimensionQuotient (harmonicMeasure D (dropLast p)) x) (𝓝[>] 0) (𝓝 (d:ℝ)))
    (a b : ℝ) {q : ℝ≥0} (hq : (q:ℝ) < (d:ℝ)+1) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    {I : Type*} (code : ℕ → Ambient n × ℝ → I) (k : ℕ → ℕ)
    (hc : ∀ j x y, code j x = code j y → dist y x < r j)
    (hm : ∀ j (S : Finset I), MeasurableSet {z | code j z ∈ S})
    (hk : Tendsto (fun j => (k j : ENNReal)*(ENNReal.ofReal (r j))^(q:ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset I, S.card ≤ k j →
      harmonicMeasure (dropLast ⁻¹' D) p {v | code j (splitPoint v) ∈ S ∧
        (splitPoint v).2 ∈ Ioo a b} < ε :=
  actual_product_small_lists_open hD p hp hd a b hq r hr code k hc hm hk hε

end ABG5
