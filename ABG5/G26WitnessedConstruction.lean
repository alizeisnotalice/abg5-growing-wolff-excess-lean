module

public import ABG5.HighSeedAllAmplitudeWitness
public import ABG5.G26ClosedNativeForward

@[expose] public section

namespace ABG5

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Harmonic MeasureTheory Set

/-- The calibrated states use the same seed and prescribed raises throughout.
The exit measures, sections and Wolff scores all refer to the bounded domains
of these states. Rigidity concerns their marked active reference families. -/
def G26WitnessedConstruction (records : G26NativeForwardRecords) : Prop :=
  ∃ seed : G26PositiveReference 0,
    21667200125 / 1907769991315986 < seed.data.reference.score 1 ∧
    let R := seed.forwardRule records
    ∃ (q : ℚ) (r : (k : ℕ) → G26PositiveReference k) (a : ℕ → ℝ)
      (s : (k : ℕ) → OutwardBoxState k),
      0 < q ∧ r 0 = seed ∧
      (∀ k, a k ∈ Ioc (0 : ℝ) 1 ∧
        wolff (s k).domain (s k).pole = (R.family (r k)).score (a k)) ∧
      (∀ k, wolff (s k).domain (s k).pole = (target q k : ℝ)) ∧
      (∀ k, r (k + 1) = R.raise (r k) (loss q k)) ∧
      (∀ k, G26ReferenceRigid (r k).data.reference) ∧
      (∀ k, IsOpen (s k).domain ∧ IsConnected (s k).domain ∧
        Bornology.IsBounded (s k).domain ∧ (s k).pole ∈ (s k).domain) ∧
      (∀ k, (s (k + 1)).pole = euclideanZero (s k).pole) ∧
      (∀ k, euclideanZero ⁻¹' (s (k + 1)).domain = (s k).domain) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (s k).domain (s k).pole) ∧
        harmonicMeasure (s k).domain (s k).pole (frontier (s k).domain)ᶜ = 0) ∧
      (∀ k, 0 < wolff (s k).domain (s k).pole) ∧
      StrictMono (fun k ↦ wolff (s k).domain (s k).pole)

/-- The ABG4 site estimates choose an actual seed with both the strict
full-amplitude score and rigidity at every positive attenuation. -/
theorem g26_witnessed_from_site_estimates {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (HS : HighSiteEstimates B) :
    G26WitnessedConstruction g26_nativeForwardRecords := by
  obtain ⟨seed, hScore, hRigid⟩ := HighSeedReference.exists_g26PositiveReference_seed_rigid B HS
  exact ⟨seed, hScore, g26_witnessed_brownian_forward seed hRigid g26_nativeForwardRecords⟩

end ABG5
