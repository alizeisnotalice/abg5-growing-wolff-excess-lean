module

public import ABG5.G26PolyhedralEdges
public import ABG5.HighSeedFlatGermAtlas

/-! The actual G26 terminal packing on a saturated oriented atlas. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

theorem TiltedTerminalChart.hasFlatGerm_of_insidePositive {d : ℕ}
    {D : Set (Ambient (d+1))} {c : TiltedTerminalChart d}
    (hc : c.InsidePositive D) {x : Ambient (d+1)} (hx : x ∈ c.physicalPatch) :
    HasFlatGerm D x := by
  have hxF := hc.frontier hx
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨r,hr,hBall⟩ := hc v hv
  let a := resetFrameBasePoint v
  have hS : signedGerm D (c.pose '' upperHalfSpace d) (c.pose a) := by
    refine ⟨r,hr,?_⟩
    ext x
    obtain ⟨q,rfl⟩ := c.pose.surjective x
    apply and_congr_left
    intro hq
    have hq' : q ∈ ball a r := by rwa [mem_ball,c.pose.dist_eq] at hq
    rw [hBall q hq',c.pose.injective.mem_set_image]
    rfl
  exact ⟨c.pose,hS.mem_frontier_iff.mp hxF,hS⟩

/-- Build the actual world chart labels and fixed packing from maximal
oriented flat patches. At any internal chart frontier point, the world
cap has no affine half-space germ. -/
theorem exists_g26WorldCap_saturatedTerminalPacking {n : ℕ}
    (D : Set (Ambient (n+1+1))) {A B U b η : ℝ} (minLevel : ℕ)
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hb : 0 < b) (hBη : B < η)
    (hFit : b ≤ ((η-B)/(1+η))*A) (hDisk : (1+2*U)*(2*b) ≤ A)
    (hUniform : UniformPhaseModel (upperHalfSpace (n+1) ∪ g26CenteredCap D B) U)
    (hAffine : FiniteAffineSet (upperHalfSpace (n+1) ∪ g26WorldCap D B)) :
    let F := upperHalfSpace (n+1) ∪ g26WorldCap D B
    let W := terminalRootObservation n η
    let P := frameUnitOpenCube (n+1)
    ∃ m : ℕ, ∃ T : Fin m → TerminalAffineTest (n+1+1),
      ∃ Faces : Type, ∃ _ : Fintype Faces, ∃ chart : Faces → TiltedTerminalChart (n+1),
        let J := TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel
        (∀ a, (chart a).InsidePositive F) ∧
        Pairwise (fun a a' => Disjoint (chart a).physicalPatch (chart a').physicalPatch) ∧
        (frontier F ∩ resetDoublePyramid P η ⊆
          (⋃ a, (chart a).physicalPatch) ∪ ⋃ j, (terminalSeam T j).points) ∧
        (∀ a v, v ∈ frontier (chart a).patch → (chart a).pose (resetFrameBasePoint v) ∈ W →
          ¬ HasFlatGerm F ((chart a).pose (resetFrameBasePoint v))) ∧
        (∀ s : J, s.support b ⊆ resetDoublePyramid P η) ∧
        ∃ L : ℝ, 0 < L ∧
          ∃ proto : FixedTerminalPrototype (n+1) J (TerminalSeamIndex T ⊕ (Fin (n+1) × Bool)) L,
            (∀ s, proto.support s = s.support b) ∧ (∀ s, proto.side s = s.width) ∧
            Nonempty (FixedTerminalFacePacking proto Faces) := by
  intro F W P
  have hη := hB.trans_lt hBη
  have hWorld : UniformPhaseModel F U := g26WorldCap_phase hUniform
  have hExt : HasExteriorCorkscrews F :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (one_div_pos.mpr hU) hWorld.corkscrews
  obtain ⟨m,T,hSig⟩ := hAffine.exists_terminalSignRealization
  obtain ⟨Faces,hFinite,chart,hBound,hPatch,hDis,hCover,hSign,hNonflat⟩ :=
    exists_maximalFlatGermAtlas (Nat.succ_pos n) hSig hWorld.isOpen hExt
      (show IsOpen W from isOpen_ball) (show Bornology.IsBounded W from isBounded_ball)
  let _ : Fintype Faces := Fintype.ofFinite Faces
  have hEdge (a : Faces) (v : Ambient (n+1)) (hv : v ∈ frontier (chart a).patch)
      (hWv : (chart a).pose (resetFrameBasePoint v) ∈ W) :
      (chart a).pose (resetFrameBasePoint v) ∈ ⋃ j, (terminalSeam T j).points := by
    let z := (chart a).pose (resetFrameBasePoint v)
    have hEmb : Continuous ((chart a).pose ∘ resetFrameBasePoint) :=
      (chart a).pose.continuous.comp
        (continuous_horizontalLayer.comp (continuous_const.prodMk continuous_id))
    have hCl : z ∈ closure (chart a).physicalPatch :=
      image_closure_subset_closure_image hEmb ⟨v,hv.1,rfl⟩
    have hFr := closure_minimal ((hPatch a).trans inter_subset_left) isClosed_frontier hCl
    rcases hCover ⟨hFr,hWv⟩ with hGood | hSeam
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hGood
      exact (hNonflat a v hv hWv ((chart j).hasFlatGerm_of_insidePositive (hSign j) hj)).elim
    · exact hSeam
  obtain ⟨_,hInside,hSupportDis,_⟩ := g26WorldCap_signedTerminalGeometry
    (chart := chart) (minLevel := minLevel) D hA hB hU hb hη.le hBη hFit hDisk hUniform hSign hDis
  have hRB : resetDoublePyramid P η ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hh := resetDoublePyramid_subset_resetWallCylinder P (IsometryEquiv.refl _) η
    change id '' resetDoublePyramid P η ⊆ resetWallCylinder P (IsometryEquiv.refl _) at hh
    rwa [image_id,← attenuationRootCylinder_eq_resetWallCylinder] at hh
  obtain ⟨L,hL,hNear⟩ := terminalSupport_near_patch_edge hA hB hb hBη hEdge
    (fun a ↦ TiltedTerminalChart.InsidePositive.frontier (hSign a))
    (fun _ ↦ frontier_g26WorldCap_thin D hB hWorld.isOpen) hInside
  obtain ⟨proto,hSupport,hSide,hPack⟩ := TiltedTerminalSite.exists_fixedTerminalFacePacking
    (Nat.succ_pos n) hA hb hBound (polyhedralTerminalEdge T) (fun s ↦ (hInside s).trans hRB) hNear hSupportDis
  refine ⟨m,T,Faces,inferInstance,chart,hSign,hDis,?_,hNonflat,hInside,L,hL,proto,hSupport,hSide,hPack⟩
  intro z hz
  exact hCover ⟨hz.1,root_subset_terminalRootObservation hη hz.2⟩

end

end ABG5
