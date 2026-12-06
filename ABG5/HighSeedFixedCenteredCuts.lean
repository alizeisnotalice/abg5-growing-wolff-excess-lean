module

public import ABG5.HighSeedTerminalRecords

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint Harmonic MeasureTheory Metric Set
open scoped ENNReal Pointwise

noncomputable section

private lemma rim_anchor_mem :
    pyramidWallOrigin (0 : Ambient 3) 1 (0 : Fin 2) true ∈
      (initialTerminalRimCut ((0 : Fin 2), true)).points := by
  change pyramidWallOrigin (0 : Ambient 3) 1 (0 : Fin 2) true -
    pyramidWallOrigin 0 1 (0 : Fin 2) true ∈ pyramidWallDirection (0 : Fin 2)
  simp

private lemma rim_anchor_norm :
    dist (pyramidWallOrigin (0 : Ambient 3) 1 (0 : Fin 2) true) 0 ≤ 1 := by
  rw [dist_zero_right]
  simp [pyramidWallOrigin]
  norm_num

/-- At a fixed initial level, every literal centered terminal support is
within its own width times one fixed constant of either a terminal seam
or one of the four literal initial root rims.  The proper-depth branch
uses the maximal flat-germ cover; the finitely many shallow sites use a
fixed physical rim anchor. -/
theorem initialSeed_fixedCentered_nearCuts
    {ι I : Type*} [Finite ι] {T : ι → TerminalAffineTest 3}
    {F : Set (Ambient 3)} {chart : I → TiltedTerminalChart 2}
    {Germ : Ambient 3 → Prop}
    {A b η : ℝ} {minLevel : ℕ}
    (hA : 0 < A) (hb : 0 < b) (hη : 0 ≤ η) (hηR : η < 1/4)
    (hPatch : ∀ i, (chart i).physicalPatch ⊆ frontier F ∩ initialRootAperture)
    (hCover : frontier F ∩ initialRootAperture ⊆
      (⋃ i, (chart i).physicalPatch) ∪ ⋃ j, (terminalSeam T j).points)
    (hFlat : ∀ i x, x ∈ (chart i).physicalPatch → Germ x)
    (hNonflat : ∀ i v, v ∈ frontier (chart i).patch →
      (chart i).pose (resetFrameBasePoint v) ∈ initialRootAperture →
      ¬ Germ ((chart i).pose (resetFrameBasePoint v)))
    (hThin : ∀ i, (chart i).physicalPatch ⊆ closedThinPyramid 0 1 η)
    (hRooted : ∀ s : TiltedTerminalSite chart (sweepUnitBase 2)
      (IsometryEquiv.refl _) A minLevel, s.support b ⊆ initialRootAperture) :
    ∃ L > 0, ∀ s : TiltedTerminalSite chart (sweepUnitBase 2)
        (IsometryEquiv.refl _) A minLevel, ∀ x ∈ s.support b,
      ∃ e : TerminalSeamIndex T ⊕ (Fin 2 × Bool),
        x ∈ entryTube ((Sum.elim (terminalSeam T) initialTerminalRimCut) e).points
          (L*s.width) := by
  classical
  let D := 8*(A + Real.sqrt 2)
  let L := 12 / resetOctadicSide minLevel + (b + (1+η)*D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hSide : 0 < resetOctadicSide minLevel := resetOctadicSide_pos _
  have hL : 0 < L := by
    dsimp [L]
    positivity
  refine ⟨L,hL,?_⟩
  intro s x hx
  have hxRoot : x ∈ initialRootAperture := hRooted s hx
  by_cases hDeep : minLevel < s.1.2.1
  · rcases initialTerminal_near_patch_boundary_or_rim hA hb hη hThin s hDeep hx with hNear | hRim
    · obtain ⟨v,hv,hDist⟩ := hNear
      let z := (chart s.1.1).pose (resetFrameBasePoint v)
      have hzCl : z ∈ closure (chart s.1.1).physicalPatch :=
        image_closure_subset_closure_image
          ((chart s.1.1).pose.continuous.comp isometry_planeEmbed.continuous)
          ⟨v,frontier_subset_closure hv,rfl⟩
      have hCoeff : b+(1+η)*D ≤ L := by
        dsimp [L]
        have : 0 < 12 / resetOctadicSide minLevel := div_pos (by norm_num) hSide
        linarith
      have hCoeff' : b+D ≤ L := by
        have hMid : b+D ≤ b+(1+η)*D := by
          nlinarith [mul_nonneg hη hD.le]
        exact hMid.trans hCoeff
      have hBound : dist x z < L*s.width := by
        apply hDist.trans_le
        apply mul_le_mul_of_nonneg_right _ (resetOctadicSide_pos _).le
        exact hCoeff'
      by_cases hzRoot : z ∈ initialRootAperture
      · have hzF : z ∈ frontier F :=
          closure_minimal (fun y hy => (hPatch s.1.1 hy).1) isClosed_frontier hzCl
        rcases hCover ⟨hzF,hzRoot⟩ with hMark | hSeam
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hMark
          exact False.elim ((hNonflat s.1.1 v hv hzRoot) (hFlat i z hi))
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hSeam
          refine ⟨.inl j,?_⟩
          change infDist x (terminalSeam T j).points < L*s.width
          exact (infDist_le_dist_of_mem hj).trans_lt hBound
      · have hzThin : z ∈ closedThinPyramid 0 1 η :=
          closure_minimal (hThin s.1.1) (isClosed_closedThinPyramid 0 1 η) hzCl
        obtain ⟨e,he⟩ := mem_iUnion.mp
          (initialRoot_thin_outside_aperture_subset_rim hηR ⟨hzThin,hzRoot⟩)
        refine ⟨.inr e,?_⟩
        change infDist x (initialTerminalRimCut e).points < L*s.width
        exact (infDist_le_dist_of_mem he).trans_lt hBound
    · obtain ⟨e,he⟩ := hRim
      refine ⟨.inr e,?_⟩
      change infDist x (initialTerminalRimCut e).points < L*s.width
      apply he.trans_le
      apply mul_le_mul_of_nonneg_right _ (resetOctadicSide_pos _).le
      dsimp [L]
      have : 0 ≤ 12 / resetOctadicSide minLevel := (div_nonneg (by norm_num) hSide.le)
      linarith
  · have hLevel : s.1.2.1 = minLevel := by
      have hmin : minLevel ≤ s.1.2.1 := s.2.1.1
      omega
    let q := pyramidWallOrigin (0 : Ambient 3) 1 (0 : Fin 2) true
    have hq : q ∈ (initialTerminalRimCut ((0 : Fin 2), true)).points := rim_anchor_mem
    have hqNorm : dist q 0 ≤ 1 := rim_anchor_norm
    have hxBound : dist x 0 < 5 := initialRootAperture_bounded hxRoot
    have hNear : infDist x (initialTerminalRimCut ((0 : Fin 2), true)).points < 12 := by
      apply (Metric.infDist_lt_iff (s := (initialTerminalRimCut ((0 : Fin 2), true)).points)
        ⟨q,hq⟩).2
      refine ⟨q,hq,?_⟩
      calc
        dist x q ≤ dist x 0 + dist 0 q := dist_triangle x 0 q
        _ = dist x 0 + dist q 0 := by rw [dist_comm 0 q]
        _ < 12 := by linarith
    refine ⟨.inr ((0 : Fin 2), true),?_⟩
    change infDist x (initialTerminalRimCut ((0 : Fin 2), true)).points < L*s.width
    have hWidth : s.width = resetOctadicSide minLevel := by
      simp only [TiltedTerminalSite.width,hLevel]
    rw [hWidth]
    apply hNear.trans_le
    dsimp [L]
    field_simp
    have : 0 ≤ (b+(1+η)*D) * resetOctadicSide minLevel := by positivity
    linarith

end
end ABG5.HighSeedReference
