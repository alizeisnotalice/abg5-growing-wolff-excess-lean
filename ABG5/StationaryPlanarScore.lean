module

public import ABG5.OutwardReferenceScore
public import Harmonic.PlanarLayers
public import Harmonic.MeasureClassDimension

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The stationary rate of the normalized planar aperture gives the local
exponent and the Wolff score of the ordinary finite-pole Brownian exit law. -/
theorem outward_stationary_planar_aperture_rate {I : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {k : ℕ} {D A : Set (Space k)} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hUpper : upperHalfSpace (k+2) ⊆ D)
    (hCompact : IsCompact (closure (D \ upperHalfSpace (k+2))))
    {floor : ℝ} (hLower : ∀ z ∈ D, floor ≤ z.ofLp (Fin.last (k+2)))
    {p : Space k} (hp : p ∈ upperHalfSpace (k+2)) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hMass : 0 < planarEntranceMeasure hD A) (hFinite : planarEntranceMeasure hD A < ∞)
    (root ν : Measure (ℕ → I)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν]
    (K : AddressMetricCoding root (normalizeOn (planarEntranceMeasure hD) A))
    (hStat : Ergodic (addressShift 1) ν) (hνroot : ν ≪ root) (hrootν : root ≪ ν)
    {q : ℝ} {side : I → ℝ} (hq₀ : 0 < q) (hq : q < 1)
    (hSide : ∀ᵐ x ∂ν, side (x 0) ∈ Ioc 0 q)
    (hEntropy : Summable fun i : I => Real.negMulLog (ν.real {x | x 0 = i}))
    (hLog : Integrable (addressLogContraction side) ν) (B : AddressBallTrap K side) :
    let d := (∫ x, addressInfiniteConditionalInformation ν x ∂ν) /
      (∫ x, addressLogContraction side x ∂ν)
    0 ≤ d ∧ harmonicMeasure D p A ≠ 0 ∧
      (∀ᵐ y ∂harmonicApertureMeasure D p A,
        Tendsto (localDimensionQuotient (harmonicApertureMeasure D p A) y) (𝓝[>] 0) (𝓝 d)) ∧
      wolff D p = max 0 (d - (k + 2 : ℕ)) := by
  let μ := normalizeOn (planarEntranceMeasure hD) A
  let _ : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ hMass hFinite
  obtain ⟨hh, hχ, hRate⟩ := ae_localDimension_of_stationary_addressLaw root ν μ K hStat hνroot hrootν
    hq₀ hq hSide (finite_addressInformation_marginal_tail_of_entropy ν hEntropy) hLog B
  let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
  let χ := ∫ x, addressLogContraction side x ∂ν
  let ρ := harmonicApertureMeasure D p A
  let ξ := (planarEntranceMeasure hD).restrict A
  let χp := (harmonicMeasure D p).restrict A
  have hd : 0 ≤ h/χ := div_nonneg hh hχ.le
  obtain ⟨hForward, hReverse⟩ :=
    harmonicMeasure_planarEntranceMeasure_absolutelyContinuous hD hUpper hLower hp
  have hExitMass : harmonicMeasure D p A ≠ 0 := fun hz ↦ hMass.ne' (hReverse hz)
  let : IsFiniteMeasure (harmonicMeasure D p) := harmonicMeasure_finite D p
  let : IsProbabilityMeasure ρ :=
    normalizeOn_isProbabilityMeasure _ _ (pos_iff_ne_zero.mpr hExitMass) (measure_lt_top _ _)
  have hAC₁ : ρ ≪ χp := Measure.smul_absolutelyContinuous
  have hAC₂ : χp ≪ ξ := hForward.restrict A
  have hAC₃ : ξ ≪ μ :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hFinite.ne)
  have hExact : ∀ᵐ y ∂ρ,
      Tendsto (localDimensionQuotient ρ y) (𝓝[>] 0) (𝓝 (h/χ)) :=
    ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
      (hAC₁.trans (hAC₂.trans hAC₃)) hRate
  exact ⟨hd, hExitMass, hExact, outward_wolff_eq_capped_aperture_rate
    (Fin.last (k+2)) hD hConn hUpper hCompact (hUpper hp) hA hCover hExitMass hd hExact⟩

/-- The actual finite-pole score is the capped stationary aperture rate. -/
theorem outward_wolff_eq_stationary_planar_score {I : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {k : ℕ} {D A : Set (Space k)} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hUpper : upperHalfSpace (k+2) ⊆ D)
    (hCompact : IsCompact (closure (D \ upperHalfSpace (k+2))))
    {floor : ℝ} (hLower : ∀ z ∈ D, floor ≤ z.ofLp (Fin.last (k+2)))
    {p : Space k} (hp : p ∈ upperHalfSpace (k+2)) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hMass : 0 < planarEntranceMeasure hD A) (hFinite : planarEntranceMeasure hD A < ∞)
    (root ν : Measure (ℕ → I)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν]
    (K : AddressMetricCoding root (normalizeOn (planarEntranceMeasure hD) A))
    (hStat : Ergodic (addressShift 1) ν) (hνroot : ν ≪ root) (hrootν : root ≪ ν)
    {q : ℝ} {side : I → ℝ} (hq₀ : 0 < q) (hq : q < 1)
    (hSide : ∀ᵐ x ∂ν, side (x 0) ∈ Ioc 0 q)
    (hEntropy : Summable fun i : I => Real.negMulLog (ν.real {x | x 0 = i}))
    (hLog : Integrable (addressLogContraction side) ν) (B : AddressBallTrap K side) :
    wolff D p = max 0 ((∫ x, addressInfiniteConditionalInformation ν x ∂ν) /
      (∫ x, addressLogContraction side x ∂ν) - (k + 2 : ℕ)) := by
  exact (outward_stationary_planar_aperture_rate hD hConn hUpper hCompact hLower
    hp hA hCover hMass hFinite root ν K hStat hνroot hrootν hq₀ hq hSide hEntropy hLog B).2.2.2

end ABG5
