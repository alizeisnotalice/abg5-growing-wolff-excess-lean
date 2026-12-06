module

public import ABG5.HighSeedAperture
public import ABG5.OutwardReferenceScore

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ}

theorem seed_frontier_cover (B : GeneratorBounds t) :
    frontier ((motion B).fluid ()) ⊆
      aperture B ∪ {x | x.ofLp (Fin.last 2) = 0} := by
  intro x hx
  have hOpen := (motion B).open_fluid ()
  have hUp : upperHalfSpace 2 ⊆ (motion B).fluid () := by
    rw [fluid_eq_highGraft]
    exact subset_union_left
  have hNonpos : planarHeight x ≤ 0 := by
    apply le_of_not_gt
    intro hp
    exact hx.2 (by rw [hOpen.interior_eq]; exact hUp hp)
  rcases eq_or_lt_of_le hNonpos with h | h
  · exact Or.inr h
  · apply Or.inl
    apply aperture_carrier B
    refine ⟨?_,hx⟩
    have hCont : Continuous fun y : Ambient 3 => infDist (dropLast y) (sweepUnitBase 2)ᶜ :=
      (continuous_infDist_pt ..).comp (continuous_dropLast 2)
    have hs : (motion B).fluid () ⊆
        {y | -(1/10)*infDist (dropLast y) (sweepUnitBase 2)ᶜ ≤ planarHeight y} :=
      fun _ hy => wall_depth B _ hy
    have hd := closure_minimal hs (isClosed_le (continuous_const.mul hCont)
      continuous_planarHeight) (frontier_subset_closure hx)
    change -(1/10)*infDist (dropLast x) (sweepUnitBase 2)ᶜ ≤ planarHeight x at hd
    by_contra hn
    rw [infDist_zero_of_mem hn, mul_zero] at hd
    exact h.not_ge hd

/-- The ordinary upper-half-space poles all see the same exact positive
excess of the complete pure-high seed under the signed site estimates. -/
theorem exists_seed_wolff_eq_excess (B : GeneratorBounds t) (H : HighSiteEstimates B) :
    ∃ e : ℝ, 21667200125/953884995657993 < e ∧
      ∀ p ∈ upperHalfSpace 2, wolff ((motion B).fluid ()) p = e := by
  obtain ⟨d,hd,hDim⟩ := exists_finitePole_aperture_dimension B H
  refine ⟨d-2,by linarith,?_⟩
  intro p hp
  have hOpen := (motion B).open_fluid ()
  have hUp : upperHalfSpace 2 ⊆ (motion B).fluid () := by
    rw [fluid_eq_highGraft]
    exact subset_union_left
  have hConn : IsPreconnected ((motion B).fluid ()) := by
    rw [fluid_eq_highGraft]
    exact (mixedGraft_topology B 1).2.2.2.2
  have hScore := outward_wolff_eq_capped_aperture_rate (k := 0) (Fin.last 2) hOpen hConn
    hUp (compact_perturbation B) (hUp hp) (measurableSet_aperture B) (seed_frontier_cover B)
    (aperture_mass_ne_zero B hp) (by linarith : 0 ≤ d) (hDim p hp)
  have hd' : 0 ≤ d-2 := by linarith
  simpa [max_eq_right hd'] using hScore

end
end ABG5.HighSeedReference
