module

public import ABG5.G26ActualNativeAtlas
public import ABG5.G26SaturatedTerminalPacking
public import ABG5.G26NativeSweepCuts

/-! Depth-independent native cut types for the genuinely nonflat old frontier. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

/-- A strict nonzero affine test on a neighborhood is a genuine
oriented flat boundary germ. -/
theorem HighSeedReference.HasFlatGerm.of_affine_window {d : ℕ}
    {D V : Set (Ambient (d+1))} {x : Ambient (d+1)} (hx : x ∈ frontier D)
    (hV : IsOpen V) (hxV : x ∈ V) {L : Ambient (d+1) →L[ℝ] ℝ} (hL : L ≠ 0)
    (hPhase : ∀ y ∈ V, y ∈ D ↔ 0 < L (y-x)) : HasFlatGerm D x := by
  let T : TerminalAffineTest (d+1) := ⟨L,L x⟩
  have hT : x ∈ T.wall := sub_self _
  obtain ⟨pose,s,hs,hPose⟩ := exists_oriented_wall_pose (f := T) hL hT (ε := 1) one_ne_zero
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hV x hxV
  have hGerm : signedGerm D (pose '' upperHalfSpace d) x := by
    refine ⟨r,hr,?_⟩
    ext y
    obtain ⟨z,rfl⟩ := pose.surjective y
    apply and_congr_left
    intro hy
    rw [hPhase _ (hBall hy),pose.injective.mem_set_image,map_sub]
    have h := hPose z
    change 1*(L (pose z)-L x) = s*z (Fin.last d) at h
    rw [one_mul] at h
    rw [h,mul_pos_iff_of_pos_left hs]
    rfl
  exact ⟨pose,hGerm.mem_frontier_iff.mp hx,hGerm⟩

/-- A native root-rim direction for one normalized old aperture. -/
def nativePrototypeRimCut {d : ℕ} (q : Fin d × Bool) : TerminalAffineCut (d+1) :=
  ⟨pyramidWallDirection q.1,pyramidWallOrigin 0 1 q.1 q.2,pyramidWallDirection_codim q.1⟩

/-- A point in the closure of an actual word aperture is within a fixed
normalized radius times that word's own width. -/
theorem ResetMotion.nativeClosureSupport_dist_le {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hd : 0 < d) {b : ℝ} (hb : 0 < b) (w : List J) {x : Ambient (d+1)}
    (hx : x ∈ closure (G.placedWord u h w '' resetDoublePyramid (sweepUnitBase d) b)) :
    dist x (G.wordMap u w 0) ≤ ((d:ℝ)+2)*(1+b)*G.siteWidth u w := by
  let E := G.placedWord u h w
  let R := ((d:ℝ)+2)*(1+b)
  have hP : resetDoublePyramid (sweepUnitBase d) b ⊆ closedBall 0 R := by
    intro z hz
    have hR := closedThinPyramid_subset_ball hd one_pos hb.le
      (unitResetDoublePyramid_subset_closedThin hb hz)
    exact (mem_ball.mp (by simpa only [mul_one] using hR)).le
  change x ∈ closure (E '' resetDoublePyramid (sweepUnitBase d) b) at hx
  rw [← E.image_closure] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hyR := closure_minimal hP isClosed_closedBall hy
  rw [show E y = G.wordMap u w y from G.wordSimilarity_apply u w (G.positive_word_width u h w) y]
  rw [G.wordMap_dist,mul_comm R]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hyR) (G.siteWidth_bounds u w).1

/-- One finite list of genuine native prototype cut types works at every
width cutoff in a fixed bounded observation. The old active word and its
width bin control the location, even when its physical width is nonoctadic. -/
theorem exists_g26_native_nonflat_predecessor_record
    {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j) (hd : 0 < d)
    {η b B R : ℝ} (hη : 0 < η) (hηb : η < b) (hWide : b < B) (hR : 0 < R)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase d) η)
    (hIn : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase d) b ⊆
      resetDoublePyramid (sweepUnitBase d) b)
    (hDis : Pairwise fun j k ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase d) b)
      (G.placedWord u h [k] '' resetDoublePyramid (sweepUnitBase d) b))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase d) B →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ upperHalfSpace d))
    (hBase : G.base = upperHalfSpace d)
    (hAffine : FiniteAffineSet (G.base ∪ G.piece u []))
    (hExt : HasExteriorCorkscrews (G.base ∪ G.piece u [])) :
    ∃ I : Type, ∃ _ : Fintype I, ∃ cut : I → TerminalAffineCut (d+1),
      ∀ m {x : Ambient (d+1)}, x ∈ frontier (G.widthCutoff u m) → x ∈ ball 0 R →
      ¬ HasFlatGerm (G.widthCutoff u m) x →
      ∃ (w : List J) (k : ℕ), resetOctadicSide m ≤ G.siteWidth u w ∧ k ≤ m ∧
        resetOctadicSide (k+1) < G.siteWidth u w ∧ G.siteWidth u w ≤ resetOctadicSide k ∧
        dist x (G.wordMap u w 0) ≤ (max R (((d:ℝ)+2)*(1+b)))*resetOctadicSide k ∧
        ∃ i, x ∈ ((cut i).placedWordImage G u h w).points := by
  classical
  let P := resetDoublePyramid (sweepUnitBase d) b
  let F := G.base ∪ G.piece u []
  let O := ball (0 : Ambient (d+1)) R
  have hF : IsOpen F := G.open_base.union (G.open_piece u [])
  have hb := hη.trans hηb
  have hPbounded : Bornology.IsBounded P := isBounded_ball.subset (fun _ hz ↦
    closedThinPyramid_subset_ball hd one_pos hb.le (unitResetDoublePyramid_subset_closedThin hb hz))
  obtain ⟨N,T,hT⟩ := hAffine.exists_terminalSignRealization
  obtain ⟨chart,_,_,_,hCover,hSide⟩ := exists_tiltedTerminal_atlas hd hT hF hExt
    (isOpen_ball.union (isOpen_resetDoublePyramid _ _)) (isBounded_ball.union hPbounded)
  have hSign (a) : (chart a).InsidePositive F := by
    obtain ⟨U,hU,hPatch,hHalf⟩ := hSide a
    exact (chart a).insidePositive_of_open_neighborhood hU hPatch hHalf
  have hAtlas (z : Ambient (d+1)) (hz : z ∈ frontier F) (hzP : z ∈ O ∪ P) :
      (∃ a, z ∈ (chart a).physicalPatch) ∨ ∃ s, z ∈ (terminalSeam T s).points := by
    have hCov := (tiltedTerminal_marking_of_atlas (show O ∪ P ⊆ O ∪ P from Subset.rfl) hCover) ⟨hz,hzP⟩
    exact hCov.imp mem_iUnion.mp mem_iUnion.mp
  let I := TerminalSeamIndex T ⊕ (Fin d × Bool)
  let cut : I → TerminalAffineCut (d+1) := Sum.elim (terminalSeam T) nativePrototypeRimCut
  let D := max R (((d:ℝ)+2)*(1+b))
  have hD : 0 ≤ D := hR.le.trans (le_max_left _ _)
  refine ⟨I,Fintype.ofFinite I,cut,?_⟩
  intro m x hx hxO hNo
  have hBin (w : List J) (hw : resetOctadicSide m ≤ G.siteWidth u w)
      (hDist : dist x (G.wordMap u w 0) ≤ D*G.siteWidth u w)
      (hRecord : ∃ i, x ∈ ((cut i).placedWordImage G u h w).points) :
      ∃ (w : List J) (k : ℕ), resetOctadicSide m ≤ G.siteWidth u w ∧ k ≤ m ∧
        resetOctadicSide (k+1) < G.siteWidth u w ∧ G.siteWidth u w ≤ resetOctadicSide k ∧
        dist x (G.wordMap u w 0) ≤ D*resetOctadicSide k ∧
        ∃ i, x ∈ ((cut i).placedWordImage G u h w).points := by
    obtain ⟨k,hk,_⟩ := exists_unique_activation_width_bin hw (G.siteWidth_le_one u w)
    exact ⟨w,k,hw,hk.1,hk.2.1,hk.2.2,hDist.trans (mul_le_mul_of_nonneg_left hk.2.2 hD),hRecord⟩
  rcases G.widthCutoff_native_atlas_cover u h hd hη hηb hWide hPiece hIn hDis hFlat hBase O
    chart (terminalSeam T) hAtlas m hx hxO with ⟨w,hw,⟨z,hz,rfl⟩,hCl⟩ | ⟨w,hw,hCarve,hLocal⟩
  · apply hBin w hw ((G.nativeClosureSupport_dist_le u h hd hb w hCl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.siteWidth_bounds u w).1))
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨s,hs⟩ := mem_iUnion.mp hi
    refine ⟨.inr (i,s),?_⟩
    rw [TerminalAffineCut.points_placedWordImage]
    exact mem_image_of_mem _ hs
  · rcases hLocal with ⟨j,hj⟩ | ⟨j,hj⟩
    · obtain ⟨V,hV,hxV,_,L,hL,hPhase⟩ := G.widthCutoff_affine_germ_of_native_facet u h m w
        hCarve.1 hCarve.2.2.2.1 (chart j) (hSign j) hCarve.2.1 hj
      exact (hNo (HighSeedReference.HasFlatGerm.of_affine_window hx hV hxV hL hPhase)).elim
    · have hDist : dist x (G.wordMap u w 0) ≤ D*G.siteWidth u w := by
        cases w with
        | nil =>
            change dist x 0 ≤ D*1
            rw [mul_one]
            exact (mem_ball.mp hxO).le.trans (le_max_left _ _)
        | cons a w =>
            have hSup : x ∈ G.placedWord u h (a::w) '' P := hCarve.2.2.1 hCarve.2.1
            exact (G.nativeClosureSupport_dist_le u h hd hb (a::w) (subset_closure hSup)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.siteWidth_bounds u (a::w)).1)
      refine hBin w hw hDist ⟨.inl j,?_⟩
      rwa [TerminalAffineCut.points_placedWordImage]

end

end ABG5
