module

public import ABG5.Recursion
public import Harmonic.EuclideanWiener
public import Harmonic.MeasureDimension

public section

namespace ABG5
open Set MeasureTheory

abbrev Space (k : ℕ) := Harmonic.Ambient (k+3)

def coordinateDomain {k : ℕ} (D : Set (Point k)) : Set (Space k) :=
  WithLp.ofLp ⁻¹' D

@[expose] def euclideanZero {k : ℕ} (x : Space k) : Space (k+1) :=
  WithLp.toLp 2 (zeroEmbed x.ofLp)

@[expose] noncomputable def wolff {k : ℕ} (D : Set (Space k)) (p : Space k) : ℝ :=
  (Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure D p)).toReal - (k+2:ℕ)

theorem wolff_eq_dimension_sub {k : ℕ} (D : Set (Space k)) (p : Space k) :
    wolff D p =
      (Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure D p)).toReal - (k+2:ℕ) := rfl

theorem wolff_eq_of_exit_dimensions {k : ℕ} {U V : Set (Space k)} {p q : Space k}
    (h : Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure U p) =
      Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure V q)) :
    wolff U p = wolff V q := by
  simp only [wolff, h]

theorem exit_dimension_finite {k : ℕ} (D : Set (Space k)) (p : Space k) :
    Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure D p) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := dimH (univ : Set (Space k)))
  · rw [Real.dimH_univ_eq_finrank]
    exact ENNReal.natCast_ne_top _
  · apply Harmonic.upperHausdorffDimension_le_dimH MeasurableSet.univ
    simp

/-- Per-state identification of the score with ordinary first-exit dimension.
The analytic realization of the capped, attenuated Wolff rule is outstanding. -/
structure BrownianRealization (R : MarkedRule) where
  pole : {k : ℕ} → R.State k → Space k
  open_domain : ∀ {k} (s : R.State k), IsOpen (coordinateDomain (R.domain s))
  connected : ∀ {k} (s : R.State k), IsConnected (coordinateDomain (R.domain s))
  bounded : ∀ {k} (s : R.State k), Bornology.IsBounded (coordinateDomain (R.domain s))
  pole_mem : ∀ {k} (s : R.State k), pole s ∈ coordinateDomain (R.domain s)
  score_eq : ∀ {k} (s : R.State k), R.actual s = wolff (coordinateDomain (R.domain s)) (pole s)

/-- Both conclusions refer to the same distinguished finite pole and the same
realized domain in each ambient dimension. -/
theorem brownian_forward_of_realization (R : MarkedRule) (B : BrownianRealization R) :
    ∃ (D : (k : ℕ) → Set (Space k)) (p : (k : ℕ) → Space k),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, euclideanZero ⁻¹' D (k+1) = D k) ∧
      (∀ k, IsProbabilityMeasure (Harmonic.harmonicMeasure (D k) (p k)) ∧
        Harmonic.harmonicMeasure (D k) (p k) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < wolff (D k) (p k)) ∧ StrictMono (fun k => wolff (D k) (p k)) := by
  obtain ⟨_,s,_,_,_,_,_,hsec,hpos,hinc⟩ := R.marked_forward
  refine ⟨fun k => coordinateDomain (R.domain (s k)), fun k => B.pole (s k),
    fun k => ⟨B.open_domain _, B.connected _, B.bounded _, B.pole_mem _⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    exact congrArg (fun A : Set (Point k) => (WithLp.ofLp : Space k → Point k) ⁻¹' A) (hsec k)
  · intro k
    exact ⟨Harmonic.harmonicMeasure_isProbabilityMeasure (by omega) _ (B.open_domain _)
      (B.bounded _), Harmonic.harmonicMeasure_frontier_compl (B.open_domain _) (B.pole_mem _)⟩
  · intro k
    simpa only [← B.score_eq] using hpos k
  · simpa only [← B.score_eq] using hinc

end ABG5
