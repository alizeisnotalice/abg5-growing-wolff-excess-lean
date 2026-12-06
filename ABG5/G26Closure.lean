module

public import ABG5.G26WitnessedConstruction

@[expose] public section

namespace ABG5

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Harmonic MeasureTheory Set

/-- Apply the quarter-generator site estimates to the native witnessed construction. -/
theorem g26_witnessed_of_generator_and_high_sites
    (h : ∃ (t : Ambient 2 → ℝ) (B : GeneratorBounds t), Nonempty (HighSiteEstimates B)) :
    G26WitnessedConstruction g26_nativeForwardRecords := by
  obtain ⟨_, B, ⟨HS⟩⟩ := h
  exact g26_witnessed_from_site_estimates B HS

/-- The same sequence of bounded domains and finite interior poles satisfies the exact
Euclidean sections and carries positive, strictly increasing Wolff excess. -/
theorem growing_wolff_excess_of_generator_and_high_sites
    (h : ∃ (t : Ambient 2 → ℝ) (B : GeneratorBounds t), Nonempty (HighSiteEstimates B)) :
    ∃ (D : (k : ℕ) → Set (Ambient (k + 3))) (p : (k : ℕ) → Ambient (k + 3)),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, p (k + 1) = euclideanZero (p k)) ∧
      (∀ k, euclideanZero ⁻¹' D (k + 1) = D k) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (D k) (p k)) ∧
        harmonicMeasure (D k) (p k) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < (upperHausdorffDimension (harmonicMeasure (D k) (p k))).toReal - (k + 2 : ℕ)) ∧
      StrictMono (fun k ↦
        (upperHausdorffDimension (harmonicMeasure (D k) (p k))).toReal - (k + 2 : ℕ)) := by
  obtain ⟨_, _, _, _, _, s, _, _, _, _, _, _, hOpen, hPole, hSection, hExit, hPos, hStrict⟩ :=
    g26_witnessed_of_generator_and_high_sites h
  exact ⟨fun k ↦ (s k).domain, fun k ↦ (s k).pole, hOpen, hPole, hSection, hExit, hPos, hStrict⟩

end ABG5
