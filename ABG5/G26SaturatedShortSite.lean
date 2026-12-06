module

public import ABG5.G26ShortTerminalSite
public import ABG5.G26SaturatedTerminalPacking

/-! Short actual supports reduce to genuinely nonflat world-cap points. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

/-- For the saturated world atlas, a short support is uniformly close to
a genuine nonflat point or to a physical root-wall edge. The conclusion
holds on the closure of the support, including its full-depth descendants. -/
theorem g26_saturated_shortSupport_near_nonflat_or_rootWall
    {n : ℕ} {B b η A : ℝ}
    (hB : 0 ≤ B) (hBη : B < η) (hb : 0 < b) (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {C : Type*} {chart : C → TiltedTerminalChart (n+1)}
        (D : Set (Ambient (n+1+1))) (m : ℕ),
        let F := upperHalfSpace (n+1) ∪ g26WorldCap D B
        let o := attenuationUnitCenter (n+1)
        IsOpen F →
        (∀ a, (chart a).InsidePositive F) →
        (∀ a v, v ∈ frontier (chart a).patch →
          (chart a).pose (resetFrameBasePoint v) ∈ terminalRootObservation n η →
          ¬ HasFlatGerm F ((chart a).pose (resetFrameBasePoint v))) →
        (∀ s : TiltedTerminalSite chart (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) A m,
          s.support b ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η) →
        ∀ (s : TiltedTerminalSite chart (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) A m)
          (j : ℕ), s.width < resetOctadicSide (m+j) →
          ∀ x ∈ closure (s.support b),
            (∃ z ∈ frontier F, z ∈ terminalRootObservation n η ∧
              ¬ HasFlatGerm F z ∧ dist x z < L*resetOctadicSide (m+j)) ∨
            ∃ i : Fin (n+1), ∃ e : Bool,
              x ∈ entryTube (pyramidWallEdge o 1 i e) (L*resetOctadicSide (m+j)) := by
  let o := attenuationUnitCenter (n+1)
  let P := frameUnitOpenCube (n+1)
  let R := terminalRootRadius n η
  let S := 1+b+(1+B)*(8*(A+Real.sqrt ((n+1:ℕ):ℝ)))
  let anchor := pyramidWallOrigin o 1 (0 : Fin (n+1)) false
  let M := R+dist o anchor+1
  let L := max S (S*M)
  have hη : 0 < η := hB.trans_lt hBη
  have hR : 0 < R := by dsimp [R,terminalRootRadius]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨L,hS.trans_le (le_max_left _ _),?_⟩
  intro C chart D m F _ hOpen hSign hNonflat hInside s j hSmall x hx
  let r := resetOctadicSide (m+j)
  have hr := resetOctadicSide_pos (m+j)
  have hxR : dist x o ≤ R :=
    closure_minimal ((hInside s).trans ((root_subset_terminalRootRadius hη).trans ball_subset_closedBall))
      isClosed_closedBall hx
  have hPne : Pᶜ.Nonempty := ⟨0, fun h ↦ by simpa using (h (0 : Fin (n+1))).1⟩
  have hThin : ∀ z ∈ (chart s.1.1).physicalPatch, dropLast z ∈ P → z ∈ closedThinPyramid o 1 B :=
    fun z hz hzP ↦ terminalFoot_closedThin hB hzP
      (frontier_g26WorldCap_thin D hB hOpen (TiltedTerminalChart.InsidePositive.frontier (hSign s.1.1) hz))
  rcases s.short_closedSupport_near_patchFrontier_or_affineWall (o := o) terminalBase_eq_rootCube
    hPne (Nat.succ_pos n) hA hb hB hThin j hSmall hx with ⟨v,hv,hNear⟩ | ⟨i,e,hEdge⟩
  · let z := (chart s.1.1).pose (resetFrameBasePoint v)
    have hNear' : dist x z < S*r := hNear
    by_cases hFine : S*r < 1
    · left
      have hZ : z ∈ terminalRootObservation n η := by
        have hTri := dist_triangle z x o
        rw [dist_comm z x] at hTri
        change dist z o < R+1
        linarith [hNear'.trans hFine]
      have hEmbed : Continuous ((chart s.1.1).pose ∘ resetFrameBasePoint) :=
        (chart s.1.1).pose.continuous.comp
          (continuous_horizontalLayer.comp (continuous_const.prodMk continuous_id))
      have hCl : z ∈ closure (chart s.1.1).physicalPatch :=
        image_closure_subset_closure_image hEmbed ⟨v,hv.1,rfl⟩
      have hFr := closure_minimal (TiltedTerminalChart.InsidePositive.frontier (hSign s.1.1)) isClosed_frontier hCl
      exact ⟨z,hFr,hZ,hNonflat s.1.1 v hv hZ,hNear'.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)⟩
    · right
      have hAnchor : anchor ∈ pyramidWallEdge o 1 (0 : Fin (n+1)) false := by
        change anchor-anchor ∈ pyramidWallDirection _
        rw [sub_self]
        exact Submodule.zero_mem _
      refine ⟨0,false,?_⟩
      have hD := dist_triangle x o anchor
      have hBound : dist x anchor < M := by dsimp [M]; linarith
      change infDist x (pyramidWallEdge o 1 (0 : Fin (n+1)) false) < L*r
      exact (infDist_le_dist_of_mem hAnchor).trans_lt (hBound.trans_le (calc
        M ≤ M*(S*r) := le_mul_of_one_le_right hM.le (le_of_not_gt hFine)
        _ = (S*M)*r := by ring
        _ ≤ L*r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
  · right
    exact ⟨i,e,(show infDist x _ < S*r from hEdge).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)⟩

end

end ABG5
