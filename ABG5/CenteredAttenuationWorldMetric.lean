module

public import ABG5.CenteredAttenuationMetric

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] [Countable I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (G : ResetMotion ((n+1)+1) X I)

local notation "Q" => sweepUnitBase (n+1)
local notation "midpoint" => centeredAttenuationMidpoint (n+1)
local notation "T" => horizontalTranslate midpoint

/-- The actual world address law has the physical open cells and a ball
trap at the original clock widths. The provided coverage can use the
half-width moving apertures, while the trap uses full-width apertures. -/
theorem exists_centeredWorldPhysical_metricTrap {η b B K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hbB : b ≤ B) (hBase : G.base = upperHalfSpace (n+1))
    (hMounted : G.Mounted)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t B η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I))
    (hCover : ∀ t m, ∀ᵐ z ∂G.centeredWorldRootMeasure t, ∃ w : Fin m → I,
      z ∈ G.centeredWorldBoundaryCell t b (List.ofFn w))
    (hMass : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      G.centeredWorldRootMeasure t (G.centeredWorldBoundaryCell t B (List.ofFn w))) :
    ∀ t, ∃ metric : AddressMetricCoding (root t : Measure (ℕ → I)) (G.centeredWorldRootMeasure t),
      (∀ m w, metric.cell m w = G.centeredWorldAperture t B (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (G.ratio t)) := by
  have hCoverCentered (t : X) (m : ℕ) : ∀ᵐ z ∂G.centeredRootMeasure t, ∃ w : Fin m → I,
      z ∈ G.wordBoundaryCell t (resetDoublePyramid Q B) (List.ofFn w) := by
    have hc := hCover t m
    rw [← G.centeredRootMeasure_map_midpoint] at hc
    have hCentered := (T).measurableEmbedding.ae_map_iff.mp hc
    filter_upwards [hCentered] with z hz
    obtain ⟨w,hw⟩ := hz
    rw [← G.image_centeredWordBoundaryCell] at hw
    have hIn := (T).injective.mem_set_image.mp hw
    refine ⟨w,?_⟩
    have hAgree := G.fluid_word_agrees_of_first_generation t _ ((hLayout t).cap_subset G)
      ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G) ((hLayout t).wordMap_flat G)
      (List.ofFn w)
    rw [← G.centered_word_cells_eq_shrunk hη hηb hbB t (List.ofFn w) hBase (hThin t) hAgree]
    exact hIn
  intro t
  obtain ⟨metric,hCell,⟨trap⟩⟩ :=
    G.exists_centeredPhysical_metricTrap hη (hηb.trans_le hbB) hBase hMounted hThin hLayout
      hK hM hτ hτK hShape a₀ root hCoverCentered
      (fun x m w => (hMass x m w).trans (G.centeredWorldRootMeasure_boundaryCell x B _)) t
  rw [← G.centeredRootMeasure_map_midpoint]
  refine ⟨metric.horizontalTranslate midpoint,?_,⟨trap.horizontalTranslate midpoint⟩⟩
  intro m w
  change T '' metric.cell m w = T '' G.wordAperture t (resetDoublePyramid Q B) (List.ofFn w)
  rw [hCell]

end ResetMotion

end

end ABG5
