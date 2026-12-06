module

public import ABG5.G26Closure
import ABG4.R42QuarterFinal

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set

/-- The calibrated Wolff construction with its marked native reference family. -/
theorem g26_witnessed : G26WitnessedConstruction g26_nativeForwardRecords :=
  g26_witnessed_of_generator_and_high_sites ABG4.R42QuarterFinal.generator_and_high_sites

/-- In dimensions `k + 3`, bounded connected Euclidean domains with compatible finite
interior poles have positive and strictly increasing harmonic-measure dimension excess.
The domain in each dimension is the exact zero-coordinate section of the next. -/
theorem growing_wolff_excess :
    ∃ (D : (k : ℕ) → Set (Ambient (k + 3))) (p : (k : ℕ) → Ambient (k + 3)),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, p (k + 1) = euclideanZero (p k)) ∧
      (∀ k, euclideanZero ⁻¹' D (k + 1) = D k) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (D k) (p k)) ∧
        harmonicMeasure (D k) (p k) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < (upperHausdorffDimension (harmonicMeasure (D k) (p k))).toReal - (k + 2 : ℕ)) ∧
      StrictMono (fun k ↦
        (upperHausdorffDimension (harmonicMeasure (D k) (p k))).toReal - (k + 2 : ℕ)) :=
  growing_wolff_excess_of_generator_and_high_sites ABG4.R42QuarterFinal.generator_and_high_sites

end ABG5
