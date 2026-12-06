import ABG5.G26Closure

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout ABG5 Harmonic MeasureTheory Set

#check @g26_witnessed_of_generator_and_high_sites
#check @growing_wolff_excess_of_generator_and_high_sites
#print axioms ABG5.g26_witnessed_of_generator_and_high_sites
#print axioms ABG5.growing_wolff_excess_of_generator_and_high_sites

private def appendZero {k : ℕ} (x : Ambient (k + 3)) : Ambient ((k + 1) + 3) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 0)

/-- Spell out the exit law as the first exit of Euclidean Brownian motion from
the same domain that contains its starting point, and write the embedding by
appending a zero coordinate. -/
theorem ordinary_brownian_exit_audit
    (h : ∃ (t : Ambient 2 → ℝ) (B : GeneratorBounds t), Nonempty (HighSiteEstimates B)) :
    ∃ (D : (k : ℕ) → Set (Ambient (k + 3))) (p : (k : ℕ) → Ambient (k + 3)),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, p (k + 1) = appendZero (p k)) ∧
      (∀ k, appendZero ⁻¹' D (k + 1) = D k) ∧
      (∀ k, IsProbabilityMeasure (firstExitLaw (D k) (euclideanWiener (k + 3) (p k))) ∧
        firstExitLaw (D k) (euclideanWiener (k + 3) (p k)) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < (upperHausdorffDimension
        (firstExitLaw (D k) (euclideanWiener (k + 3) (p k)))).toReal - (k + 2 : ℕ)) ∧
      StrictMono (fun k ↦ (upperHausdorffDimension
        (firstExitLaw (D k) (euclideanWiener (k + 3) (p k)))).toReal - (k + 2 : ℕ)) := by
  have hEmbed : @euclideanZero = @appendZero := rfl
  simpa only [harmonicMeasure_eq_firstExitLaw, hEmbed] using
    growing_wolff_excess_of_generator_and_high_sites h

#print axioms ordinary_brownian_exit_audit
