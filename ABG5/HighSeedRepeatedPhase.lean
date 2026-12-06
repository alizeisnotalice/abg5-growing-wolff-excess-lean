module

public import ABG5.HighSeedRepeatedGeometry
public import ABG5.OctadicMarkedTerminal
public import ABG5.CenteredAttenuationGeometry

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic Metric Set
open scoped Topology Pointwise

noncomputable section

/-- The thin reset charts at every word, with their exact physical
supports and frozen phases. -/
structure InitialMarkedHierarchy {I : Type*} (G : ResetMotion 3 Unit I) (b η : ℝ) where
  ratio_pos : ∀ i, 0 < G.ratio () i
  hierarchy : MarkedCutoffHierarchy G () b η
  support_eq : hierarchy.support = G.placedSupport () ratio_pos (resetDoublePyramid (sweepUnitBase 2) b)
  frozen_eq : hierarchy.frozen = G.placedFrozen () ratio_pos
  root_piece : G.piece () [] ⊆ resetDoublePyramid (sweepUnitBase 2) b
  first_inside : ∀ i, G.placedWord () ratio_pos [i] '' resetDoublePyramid (sweepUnitBase 2) b ⊆
    resetDoublePyramid (sweepUnitBase 2) b
  first_flat : ∀ i x, x ∈ resetDoublePyramid (sweepUnitBase 2) b →
    (G.placedWord () ratio_pos [i] x ∈ G.base ∪ G.piece () [] ↔ x ∈ G.base)

/-- The first-letter chart in its actual placed root coordinates. -/
def InitialMarkedHierarchy.firstChart {I : Type*} {G : ResetMotion 3 Unit I} {b η : ℝ}
    (H : InitialMarkedHierarchy G b η) {F : Set (Ambient 3)}
    (hF : G.base ∪ G.piece () [] = F) (i : I) :
    ThinOutwardResetChart F (G.fluid ())
      (G.placedWordPose () [i] '' resetDoublePyramid (G.siteWidth () [i] • sweepUnitBase 2) b) b η := by
  have C := H.hierarchy.chart [] i
  simp only [List.nil_append, H.hierarchy.root_frozen, hF, H.support_eq, ResetMotion.placedSupport,
    G.placedWord_unitSupport_eq] at C
  exact C

private theorem centered_mark_from_signed_germ {C : Type*} (chart : C → TiltedTerminalChart 2)
    {A b η₀ : ℝ} {minLevel : ℕ}
    {G : ResetMotion 3 Unit (TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)}
    (hA : 0 < A) (hb : 0 < b)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)
    (hWidth : G.siteWidth () [s] = s.width) (hPose : G.placedWordPose () [s] = s.centeredPose)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier (G.base ∪ G.piece () []))
    (hThin : ∀ x ∈ (chart s.1.1).physicalPatch,
      |x (Fin.last 2)| ≤ η₀*resetWall (sweepUnitBase 2) x)
    (hGerm : ∀ v ∈ (chart s.1.1).patch, ∃ r > 0, ∀ z ∈ ball (resetFrameBasePoint v) r,
      (chart s.1.1).pose z ∈ G.base ∪ G.piece () [] ↔ 0 < z (Fin.last 2)) :
    UnitResetSiteMarking G () s A A b η₀ := by
  have hShift (u : Ambient 3) (hu : dropLast u ∈ s.width • sweepUnitBase 2) :
      dropLast (resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u) ∈
        resetOctadicCube s.1.2.1 s.1.2.2 := by
    have hDrop (c : Ambient 2) :
        dropLast (resetFrameBasePoint c + u) = c + dropLast u := by
      apply WithLp.ofLp_injective 2
      funext j
      simp [dropLast, resetFrameBasePoint, PiLp.add_apply]
    rw [hDrop, ← resetOctadicCube_centered]
    exact ⟨dropLast u,hu,rfl⟩
  have hPatchMem {u : Ambient 2} (hu : u ∈ resetOctadicCube s.1.2.1 s.1.2.2) :
      u ∈ (chart s.1.1).patch := by
    have hclr := (s.2.1.2 _ hu).trans (min_le_left _ _)
    by_contra hn
    rw [infDist_zero_of_mem hn] at hclr
    exact (not_lt_of_ge hclr) (mul_pos hA (resetOctadicSide_pos _))
  have hFoot (u : Ambient 3) :
      s.centeredPose (resetFrameFoot u) =
        (chart s.1.1).pose (resetFrameFoot (resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u)) :=
    resetOctadicCenteredPose_foot _ _ _ _
  constructor
  · rw [hWidth,hPose]
    exact (s.markedFace (by decide : 0 < 2) hPatch).resetOctadicCentered
  · intro u hu
    rw [hWidth] at hu
    rw [hWidth,hPose]
    let v := resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u
    let p := resetFrameFoot v
    have hv : dropLast v ∈ (chart s.1.1).patch := hPatchMem (hShift u hu)
    obtain ⟨r,hr,hLocal⟩ := hGerm (dropLast v) hv
    let t := min (r/2) (b*s.width)
    have hs : 0 < s.width := resetOctadicSide_pos _
    have ht : 0 < t := lt_min (half_pos hr) (mul_pos hb hs)
    let x := (chart s.1.1).pose (down p (-t))
    have hd : dist (down p (-t)) p = t := by
      rw [resetFrame_normal_dist,abs_neg,abs_of_pos ht]
    refine ⟨x,?_,?_,?_⟩
    · rw [hFoot,mem_ball]
      change dist ((chart s.1.1).pose (down p (-t))) ((chart s.1.1).pose p) < _
      rw [(chart s.1.1).pose.dist_eq,hd]
      exact (min_le_right _ _).trans_lt (by linarith [mul_pos hb hs])
    · have hp : p = resetFrameBasePoint (dropLast v) :=
        (resetFrameBasePoint_drop_eq_foot v).symm
      apply (hLocal (down p (-t)) ?_).mpr
      · simpa only [down_last,p,resetFrameFoot_height,zero_sub,neg_neg] using ht
      · rw [← hp,mem_ball,hd]
        exact (min_le_left _ _).trans_lt (by linarith)
    · rw [TiltedTerminalSite.centeredPose,resetOctadicCenteredPose_height]
      simpa only [x,resetFrameHeight_pose,down_last,p,resetFrameFoot_height,zero_sub,neg_neg] using ht
  · intro u hu
    rw [hWidth] at hu
    rw [hWidth,hPose]
    dsimp only
    rw [hFoot]
    let v := resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u
    have hv : dropLast v ∈ resetOctadicCube s.1.2.1 s.1.2.2 := hShift u hu
    change |((chart s.1.1).pose (resetFrameFoot v)) (Fin.last 2)| ≤
        η₀*resetWall (sweepUnitBase 2) ((chart s.1.1).pose (resetFrameFoot v)) ∧
      A*s.width ≤ resetWall (sweepUnitBase 2) ((chart s.1.1).pose (resetFrameFoot v))
    have hvPatch : (chart s.1.1).pose (resetFrameFoot v) ∈ (chart s.1.1).physicalPatch :=
      ⟨dropLast v,hPatchMem hv,by simp⟩
    refine ⟨hThin _ hvPatch,?_⟩
    have h := (s.2.1.2 (dropLast v) hv).trans (min_le_right _ _)
    rw [resetFrameBasePoint_drop_eq_foot] at h
    exact h

/-- A fixed signed terminal atlas produces the literal full-amplitude
initial reset motion, its first-level comparison data, and the uniform
outward phase model of the repeated domain. -/
theorem exists_mountedInitialRepeat_from_signedAtlas {C : Type*} [Finite C]
    (chart : C → TiltedTerminalChart 2) {F cap : Set (Ambient 3)}
    {A b η₀ η K M ε : ℝ} {minLevel : ℕ} (hLevel : 0 < minLevel)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hη₀ : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hF : UniformPhaseModel F K) (hCapEq : upperHalfSpace 2 ∪ cap = F)
    (hOpen : IsOpen cap)
    (hCap : cap ⊆ resetDoublePyramid (sweepUnitBase 2) b)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hBound : ∀ c, Bornology.IsBounded (chart c).patch)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hThin : ∀ c x, x ∈ (chart c).physicalPatch →
      |x (Fin.last 2)| ≤ η₀*resetWall (sweepUnitBase 2) x)
    (hDistinct : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    (hGerm : ∀ c v, v ∈ (chart c).patch → ∃ r > 0, ∀ z ∈ ball (resetFrameBasePoint v) r,
      (chart c).pose z ∈ F ↔ 0 < z (Fin.last 2)) :
    let J := TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel
    ∃ G : ResetMotion 3 Unit J, G.amplitude () = 1 ∧
      (∀ s, G.siteWidth () [s] = s.width ∧ G.placedWordPose () [s] = s.centeredPose) ∧
      Nonempty (InitialMarkedRepeat F G b η (resetOctadicSide minLevel)) ∧
      Nonempty (InitialMarkedHierarchy G b η) ∧
      OutwardPhaseModels 2 K M ε (G.fluid ()) ∧ G.Mounted ∧ G.prototype = cap ∧
      (∃ U ≥ (3:ℝ), SweepPredecessorGeometry G () U η) := by
  intro J
  have hb : 0 < b := by linarith
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hNear := hCap.trans ((unitResetDoublePyramid_subset_closedThin hb).trans
    (closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1) hb.le))
  obtain ⟨R,hR,hRBound⟩ := (Metric.isBounded_ball.subset hNear).exists_pos_norm_le
  obtain ⟨X,hX,Y,hY,hXBound,hYBound⟩ := TiltedTerminalSite.exists_patch_center_bounds
    (chart := chart) (P := sweepUnitBase 2) (parent := IsometryEquiv.refl _) (minLevel := minLevel) hA hBound
  let G : ResetMotion 3 Unit J := TiltedTerminalSite.fixedResetMotion hA hLevel cap hOpen
    hR.le hX.le hY.le hRBound hXBound hYBound
  have hBase : G.base = upperHalfSpace 2 := rfl
  have hPiece : G.piece () [] = cap := TiltedTerminalSite.fixedResetMotion_piece_nil
    hA hLevel cap hOpen hR.le hX.le hY.le hRBound hXBound hYBound
  have hFrozen : G.base ∪ G.piece () [] = F := by rwa [hBase,hPiece]
  have hWidth (s : J) : G.siteWidth () [s] = s.width := TiltedTerminalSite.fixedResetMotion_siteWidth
    hA hLevel cap hOpen hR.le hX.le hY.le hRBound hXBound hYBound s
  have hPose (s : J) : G.placedWordPose () [s] = s.centeredPose := TiltedTerminalSite.fixedResetMotion_placedWordPose
    hA hLevel cap hOpen hR.le hX.le hY.le hRBound hXBound hYBound s
  have hMark (s : J) : UnitResetSiteMarking G () s A A b η₀ :=
    centered_mark_from_signed_germ chart hA hb s
      (hWidth s) (hPose s) (by rw [hFrozen]; exact hPatch) (hThin s.1.1)
      (by rw [hFrozen]; exact hGerm s.1.1)
  have hFeet (i j : J) (hij : i ≠ j) (u v : Ambient 3)
      (hu : dropLast u ∈ G.siteWidth () [i] • sweepUnitBase 2)
      (hv : dropLast v ∈ G.siteWidth () [j] • sweepUnitBase 2) :
      G.placedWordPose () [i] (resetFrameFoot u) ≠ G.placedWordPose () [j] (resetFrameFoot v) := by
    rw [hWidth] at hu hv
    rw [hPose,hPose]
    exact TiltedTerminalSite.centeredFeet_ne hA hDistinct hij u v hu hv
  have hR' (s : J) : 0 < G.ratio () s := resetOctadicSide_pos _
  have hSite (s : J) : G.siteWidth () [s] ≤ resetOctadicSide minLevel := hWidth s ▸ s.side_le_cutoff
  let P := InitialMarkedRepeat.of_unit_marks G hBase hFrozen hR' hb hη (by linarith) hη₀
    hFit hDisk hk hA hF (hPiece.symm ▸ hCap) hMark hSite hFeet
  have hGen' : G.piece () [] \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η :=
    (sdiff_subset_sdiff_left (hFrozen ▸ (subset_union_right : G.piece () [] ⊆ G.base ∪ G.piece () []))).trans hGen
  obtain ⟨hInside,hDis,hFlat,hFirst⟩ := G.firstLevel_unitSites_of_marks () hBase hR' hb hη
    (by linarith) hη₀ hFit hDisk hk (hFrozen.symm ▸ hF) hMark hFeet
  let H := G.markedCutoffHierarchy_of_unit_sites () (by decide : 0 < 2) hBase hR' hη.le
    (hPiece.symm ▸ hCap) hInside hDis hFlat hGen' hFirst
  obtain ⟨U,hU,hSweep,hLocal,_,_⟩ := G.exists_sweepPredecessorGeometry_of_unit_marks ()
    (by decide : 0 < 2) hBase hR' hη hηb hη₀ hFit hDisk hK hM hε hεK hResetSmall hsmall
    (hFrozen.symm ▸ hF) (hPiece.symm ▸ hCap) hGen' hMark hFeet
  have hMounted : G.Mounted := by
    intro u
    cases u
    exact G.mounted_at_of_normalized_flat_sites () hR' hBase rfl (sweepUnitBase 2) b
      (hPiece.symm ▸ hCap) hInside hDis hFlat
  refine ⟨G,rfl,fun s => ⟨hWidth s,hPose s⟩,⟨P⟩,
    ⟨⟨hR',H,rfl,rfl,hPiece.symm ▸ hCap,hInside,hFlat⟩⟩,?_,hMounted,rfl,U,hU,hSweep⟩
  exact outwardPhaseModels_of_localModels (G.open_fluid ()) P.fluid_upper
    ⟨-(η/2),P.fluid_floor hη.le hGen⟩ hK hM hε hεK hLocal

/-- The geometric projection of the mounted signed-atlas construction. -/
theorem exists_fixedInitialRepeat_from_signedAtlas {C : Type*} [Finite C]
    (chart : C → TiltedTerminalChart 2) {F cap : Set (Ambient 3)}
    {A b η₀ η K M ε : ℝ} {minLevel : ℕ} (hLevel : 0 < minLevel)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hη₀ : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hF : UniformPhaseModel F K) (hCapEq : upperHalfSpace 2 ∪ cap = F)
    (hOpen : IsOpen cap)
    (hCap : cap ⊆ resetDoublePyramid (sweepUnitBase 2) b)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hBound : ∀ c, Bornology.IsBounded (chart c).patch)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hThin : ∀ c x, x ∈ (chart c).physicalPatch →
      |x (Fin.last 2)| ≤ η₀*resetWall (sweepUnitBase 2) x)
    (hDistinct : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    (hGerm : ∀ c v, v ∈ (chart c).patch → ∃ r > 0, ∀ z ∈ ball (resetFrameBasePoint v) r,
      (chart c).pose z ∈ F ↔ 0 < z (Fin.last 2)) :
    let J := TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel
    ∃ G : ResetMotion 3 Unit J, G.amplitude () = 1 ∧
      (∀ s, G.siteWidth () [s] = s.width ∧ G.placedWordPose () [s] = s.centeredPose) ∧
      Nonempty (InitialMarkedRepeat F G b η (resetOctadicSide minLevel)) ∧
      Nonempty (InitialMarkedHierarchy G b η) ∧
      OutwardPhaseModels 2 K M ε (G.fluid ()) := by
  obtain ⟨G,hAmp,hLiteral,hLayout,hHierarchy,hPhase,_,_,_⟩ :=
    exists_mountedInitialRepeat_from_signedAtlas chart hLevel hA hη hηb hη₀ hFit hDisk hK
      hM hε hεK hResetSmall hsmall hF hCapEq hOpen hCap hGen hBound hPatch hThin hDistinct hGerm
  exact ⟨G,hAmp,hLiteral,hLayout,hHierarchy,hPhase⟩

end
end ABG5.HighSeedReference
