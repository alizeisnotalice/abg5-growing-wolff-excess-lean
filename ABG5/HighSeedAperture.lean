module

public import ABG4.MixedSignedEndpoint
public import ABG5.HighSeedGeometry
public import ABG5.InitialMacrocell

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.MixedHighLocalDimension ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout
open ABG4.SixFaces Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

def aperture (B : GeneratorBounds t) : Set (Ambient 3) :=
  horizontalRootPatch (mixedGraft B 1)

theorem measurableSet_aperture (B : GeneratorBounds t) : MeasurableSet (aperture B) :=
  measurable_horizontalRootPatch (mixedGraft_topology B 1).2.2.2.1

theorem aperture_carrier (B : GeneratorBounds t) :
    (dropLast ⁻¹' sweepUnitBase 2) ∩ frontier ((motion B).fluid ()) ⊆ aperture B := by
  rw [fluid_eq_highGraft]
  intro x hx
  refine ⟨hx.1, ?_⟩
  have he := (mixedGraft_topology B 1).2.2.2.1.interior_eq
  exact he ▸ hx.2.2

theorem aperture_mass_ne_zero (B : GeneratorBounds t) {p : Ambient 3}
    (hp : p ∈ upperHalfSpace 2) : harmonicMeasure ((motion B).fluid ()) p (aperture B) ≠ 0 := by
  rw [fluid_eq_highGraft]
  obtain ⟨hG, _, _, hU, _⟩ := mixedGraft_topology B 1
  intro h
  apply (horizontalRootMeasure_univ_pos hG hU).ne'
  apply (horizontalRoot_restriction_null_iff hG hU p hp MeasurableSet.univ).mp
  rw [Measure.restrict_apply_univ]
  exact h

/-- The ordinary finite-pole aperture inherits the exponent of the physical
pure-high root probability. The strict gain uses ABG4's signed site estimates. -/
theorem exists_finitePole_aperture_dimension (B : GeneratorBounds t) (H : HighSiteEstimates B) :
    ∃ d : ℝ, 2 + 21667200125/953884995657993 < d ∧
      ∀ p ∈ upperHalfSpace 2,
        ∀ᵐ x ∂harmonicApertureMeasure ((motion B).fluid ()) p (aperture B),
          Tendsto (localDimensionQuotient
            (harmonicApertureMeasure ((motion B).fluid ()) p (aperture B)) x)
            (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨ν, _, _, _, _, _, _, hh, hχ, hDim⟩ := actual_pure_high_localDimension B
  have hGain := high_surplus_of_site_estimates B H hh hχ hDim
  refine ⟨_, (lt_div_iff₀ hχ).mpr hGain, ?_⟩
  intro p hp
  have hMass := aperture_mass_ne_zero B hp
  rw [fluid_eq_highGraft] at hMass ⊢
  let μ := harmonicMeasure (horizontalRoot (mixedGraft B 1)) p
  let ρ := horizontalRootMeasure (mixedGraft B 1)
  let σ := harmonicApertureMeasure (horizontalRoot (mixedGraft B 1)) p (aperture B)
  let _ : IsFiniteMeasure μ := harmonicMeasure_finite _ _
  let _ : IsFiniteMeasure σ :=
    (μ.restrict (aperture B)).smul_finite (ENNReal.inv_ne_top.mpr hMass)
  have hρ : ρ ≪ physicalRootProbability (mixedGraft B 1) :=
    Measure.AbsolutelyContinuous.rfl.smul_right
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  obtain ⟨hG, _, _, hU, _⟩ := mixedGraft_topology B 1
  let _ := physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos hG hU).ne'
  have hμ : μ.restrict (aperture B) ≪ ρ := horizontalRoot_absolutelyContinuous hG hU p hp
  have hσ : σ ≪ physicalRootProbability (mixedGraft B 1) :=
    (hμ.smul_left (μ (aperture B))⁻¹).trans hρ
  exact ae_tendsto_localDimensionQuotient_of_absolutelyContinuous hσ hDim

end
end ABG5.HighSeedReference
