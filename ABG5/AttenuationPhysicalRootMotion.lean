module

public import ABG5.AttenuationWordMotion

/-!
# The physical root-motion certificate from actual word apertures
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- Open word apertures and their frontier cells induce the same mass for
any normalized genuine planar exit law supported on the frontier. -/
theorem normalizeOn_wordBoundaryCell_eq_aperture (t : X) (B R : Set (Ambient ((n+1)+1)))
    (hFront : ∀ᵐ z ∂planarEntranceMeasure (G.open_fluid t), z ∈ frontier (G.fluid t)) (w : List I) :
    (normalizeOn (planarEntranceMeasure (G.open_fluid t)) B) (G.wordBoundaryCell t R w) =
      (normalizeOn (planarEntranceMeasure (G.open_fluid t)) B) (G.wordAperture t R w) := by
  have hFront' : ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (G.open_fluid t)) B,
      z ∈ frontier (G.fluid t) :=
    Measure.ae_smul_measure (hFront.filter_mono ae_restrict_le) _
  exact measure_congr (hFront'.mono fun _ hz => ⟨And.right, fun h => ⟨hz,h⟩⟩)

variable [MeasurableSpace I]

/-- Assemble all the root-motion columns from the mounted infinite
construction and its rooted cylinder law. The only wall input is for
positive words. Disappearing words use the ordinary planar flux estimate
at their physical widths. -/
noncomputable def UnitRootGeometry.physicalRootMotion {η K M τ : ℝ} (h : G.UnitRootGeometry η)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R) (hRne : R.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hRad : ∀ z ∈ R, ‖z‖ ≤ D)
    (hRB : R ⊆ frameCylinder (initialRootBox (n+1)))
    (hChild : ∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    {root : X → ProbabilityMeasure (ℕ → I)}
    (hLaw : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure (G.open_fluid t)) (frameCylinder (initialRootBox (n+1))))
        (G.wordBoundaryCell t R (List.ofFn w)))
    (hWall : ∀ t w, 0 < G.siteWidth t w →
      planarEntranceMeasure (G.open_fluid t) (frontier (G.wordAperture t R w)) = 0) :
    PhysicalRootMotion (n+1) root := by
  classical
  have hMass (x : X) := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid x) (hShape x)
  refine {
    domain := G.fluid
    rootPatch := fun _ => frameCylinder (initialRootBox (n+1))
    cylinder := fun x m w => G.wordAperture x R (List.ofFn w)
    open_domain := G.open_fluid
    measurable_cylinder := fun x _ w => (G.isOpen_wordAperture x hR (List.ofFn w)).measurableSet
    cylinder_inside_root := fun x _ w => (G.wordAperture_subset x R (hChild x) (List.ofFn w)).trans hRB
    positive_root := fun x => ENNReal.toReal_pos (hMass x).1.ne' (hMass x).2.ne
    cylinder_law := ?_
    motion := fun hs => h.planarMotionAlong G hShape hK hM hτ hτK hs
    root_motion := fun hs => h.initialRootPatchMotion G hShape hK hM hτ hτK hs
    cylinder_motion := ?_
  }
  · intro t m w
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper hFloor
    rw [measureReal_def, measureReal_def, hLaw, G.normalizeOn_wordBoundaryCell_eq_aperture t _ _ hFront]
  · intro s x hs k w
    let v := List.ofFn w
    by_cases hv : 0 < G.siteWidth x v
    · exact Or.inl (h.positive_wordPatchMotion G hShape hK hM hτ hτK hR hRB hChild hs v hv
        (hWall x v hv))
    · obtain ⟨C,β,hC,hβ,hBound⟩ := h.uniform_wordAperture_mass G hShape hK hM hτ hτK hRne hD hRad hChild
      refine Or.inr ⟨by simp [wordAperture, v, hv], fun j => G.siteWidth (s j) v, C, β,
        hβ, ?_, fun j => hBound (s j) v⟩
      have hZero : G.siteWidth x v = 0 := le_antisymm (le_of_not_gt hv) (G.siteWidth_bounds x v).1
      rw [← hZero]
      exact (G.continuous_siteWidth v).continuousAt.tendsto.comp hs

end ResetMotion

end
end ABG5
