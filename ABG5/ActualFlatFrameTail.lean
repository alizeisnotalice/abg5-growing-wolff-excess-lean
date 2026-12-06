module

public import ABG5.ActualFrameTail
public import ABG5.FrameFlatResetSources

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- The flat part of the actual insertion domain is covered, up to null
projected planar flux, by its open emitted cubes. The same measure has a
power tail in the side of those cubes. -/
theorem uniform_actual_flat_frame_tail {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) :
    ∃ β : ℝ, 0 < β ∧
      ∀ {J : Type*} {F : Set (Ambient ((n+1)+1))} (b : Box (Fin (n+1)))
        (_hs : 0 < pitch b) (_hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
        (_hFlat : ∀ z ∈ frameCylinder b, z ∈ F ↔ 0 < planarHeight z)
        (P : J → Set (Ambient (n+1))) (inserted : J → Set (Ambient ((n+1)+1))) (a : ℝ)
        (_hDisjoint : Pairwise fun j k => Disjoint (P j) (P k))
        (_hSupport : ∀ j, inserted j ⊆ resetDoublePyramid (P j) a)
        (_hThin : ∀ j z, z ∈ inserted j → -(η * resetWall (P j) z) ≤ planarHeight z)
        (_hBase : ∀ j, (∃ p ∈ P j, p.ofLp ∈ frameInterior b) →
          ∃ v : FrameWord (Fin (n+1)), P j ⊆ {p | p.ofLp ∈ frameInterior (frameCubeAt b v)})
        (_hUpper : upperHalfSpace (n+1) ⊆ F)
        (hOpen : IsOpen (F ∪ ⋃ j, inserted j))
        (_hShape : OutwardPhaseModels (n+1) K M τ (F ∪ ⋃ j, inserted j)),
        let μ := projectedFrameMeasure hOpen b
        (∀ u > 0, μ (⋃ w : {w : FrameWord (Fin (n+1)) // frameCubeSide b w ≤ u},
          frameInterior (frameCubeAt b w.val)) ≤
          ENNReal.ofReal ((u/pitch b)^β)* μ (frameInterior b)) ∧
        μ (frameInterior b \ ⋃ w : FrameWord (Fin (n+1)), frameInterior (frameCubeAt b w)) = 0 := by
  obtain ⟨β, hβ, hTail⟩ := uniform_actual_frame_tail (n := n) hK hM hτ hτK hη
  refine ⟨β, hβ, ?_⟩
  intro J F b hs hTwo hFlat P inserted a hDisjoint hSupport hThin hBase hUpper hOpen hShape μ
  have hb (i : Fin (n+1)) : 0 ≤ b.width i :=
    hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hHeight := frameHeightEnvelope_of_flat_insertions hb hFlat P inserted hη hDisjoint
    hSupport hThin hBase hOpen hUpper
  obtain ⟨hSmall, hResidual⟩ := hTail hOpen hShape b hs hTwo hHeight
  have hNullCuts : μ (frameAllCoordinatePlanes b) = 0 := by
    have hCutIn : frameAllCoordinatePlanes b ⊆ frameInterior b := by
      intro x hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      exact frameInterior_boxAt_subset hb w hw.1
    rw [projectedFrameMeasure_apply hOpen b (measurableSet_frameAllCoordinatePlanes b) hCutIn]
    exact frameCutCylinder_planarEntranceMeasure_eq_zero hK hM hτ hτK hOpen hShape hη hb
      (frameThinResetSources_of_flat_insertions hb hFlat P inserted hDisjoint hSupport hThin hBase [])
  refine ⟨hSmall, measure_mono_null ?_ (measure_union_null hResidual hNullCuts)⟩
  intro p hp
  by_cases hCut : p ∈ frameAllCoordinatePlanes b
  · exact Or.inr hCut
  · exact Or.inl ⟨hp.1, fun h => h.elim hp.2 hCut⟩

end

end ABG5
