module

public import ABG5.AttenuationWordWall

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal Pointwise

noncomputable section

variable {n : ℕ}

theorem isOpen_centered_unit_base (d : ℕ) : IsOpen (sweepUnitBase d) := by
  have he : sweepUnitBase d = ⋂ j : Fin d, {p : Ambient d | |p j| < (1:ℝ)/2} := by
    ext x
    simp [sweepUnitBase]
  rw [he]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt (PiLp.continuous_apply 2 _ j).abs continuous_const)

theorem sweepUnitBase_compl_nonempty : (sweepUnitBase (n+1))ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => 1), ?_⟩
  intro h
  have h0 := h (0 : Fin (n+1))
  change |(1:ℝ)| < 1/2 at h0
  norm_num at h0

/-- The literal coordinate facet inequalities of the closed centered thin
pyramid control the Euclidean reset wall distance. -/
theorem centered_closedThinPyramid_height_le_resetWall {η : ℝ} (hη : 0 ≤ η)
    {z : Ambient ((n+1)+1)} (hz : z ∈ closedThinPyramid 0 1 η) :
    |z (Fin.last (n+1))| ≤ η * resetWall (sweepUnitBase (n+1)) z := by
  let p := dropLast z
  by_cases hη0 : η = 0
  · have h := (hz (0 : Fin (n+1))).2
    simpa [pyramidHeight, hη0] using h
  · have hηPos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    rw [mul_comm]
    apply (div_le_iff₀ hηPos).mp
    change |z (Fin.last (n+1))| / η ≤ infDist p (sweepUnitBase (n+1))ᶜ
    apply (le_infDist sweepUnitBase_compl_nonempty).mpr
    intro q hq
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), 1/2 ≤ |q j| := by
      by_contra! h
      exact hq h
    have hy := (hz j).2
    simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero] at hy
    have hd : |q j|-|p j| ≤ dist p q := by
      have h := abs_sub_abs_le_abs_sub (q j) (p j)
      exact h.trans (by simpa only [Real.dist_eq, abs_sub_comm] using PiLp.dist_apply_le p q j)
    have hGap : (1:ℝ)/2-|p j| ≤ dist p q := by linarith
    apply (div_le_iff₀ hηPos).mpr
    have hy' : |z (Fin.last (n+1))| ≤ η*((1:ℝ)/2-|p j|) := hy
    exact hy'.trans (by simpa only [mul_comm η] using mul_le_mul_of_nonneg_right hGap hη)

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X]
  (G : ResetMotion ((n+1)+1) X I)
local notation "Q" => sweepUnitBase (n+1)

/-- The actual marked active-site construction, including zero label
dormancy, supplies exact word agreement on the larger windows. It also
keeps all children of a narrower window inside that window. -/
theorem centered_word_windows_of_active_marks
    (t : X) (hBase : G.base = upperHalfSpace (n+1))
    {A clearance K B η₀ η b : ℝ} (hη : 0 < η) (hηb : η < b) (hbB : b < B)
    (hη₀ : η₀ < η) (hFit : B ≤ ((η-η₀)/(1+η))*A)
    (hDisk : (1+2*K)*(2*B) ≤ clearance)
    (hK : 3 ≤ K) (hProto : UniformPhaseModel (upperHalfSpace (n+1) ∪ G.prototype) K)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid Q B)
    (marks : ∀ i, UnitResetSiteMarking (G.activeMotion t) () i A clearance B η₀)
    (hFeet : ∀ (i j : G.ActiveSite t), i ≠ j → ∀ u v,
      dropLast u ∈ (G.activeMotion t).siteWidth () [i] • Q →
      dropLast v ∈ (G.activeMotion t).siteWidth () [j] • Q →
      (G.activeMotion t).placedWordPose () [i] (resetFrameFoot u) ≠
        (G.activeMotion t).placedWordPose () [j] (resetFrameFoot v)) :
    (∀ w (hw : 0 < G.siteWidth t w),
      (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
        G.fluid t ∩ resetDoublePyramid Q B) ∧
    (∀ i, 0 < G.ratio t i → G.wordMap t [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b) := by
  let F := G.activeMotion t
  have hηB := hηb.trans hbB
  have hB := hη.trans hηB
  have hK₀ : 0 < K := by linarith
  have hF : UniformPhaseModel (F.base ∪ F.piece () []) K := by
    rw [G.activeMotion_piece t]
    exact G.uniform_frozen_of_centered_prototype hBase hK hProto t
  obtain ⟨hInside,hDis,hFlat,hFirst⟩ := F.firstLevel_unitSites_of_marks () hBase
    (G.activeMotion_ratio_pos t) hB hη hηB hη₀ hFit hDisk hK₀ hF marks hFeet
  have hMap (i : I) (hi : 0 < G.ratio t i) (z : Ambient ((n+1)+1)) :
      F.placedWord () (G.activeMotion_ratio_pos t) [⟨i,hi⟩] z = G.wordMap t [i] z := by
    rw [ResetMotion.placedWord, F.wordSimilarity_apply, G.activeMotion_wordMap t]
    rfl
  have hInside' (i : I) (hi : 0 < G.ratio t i) :
      G.wordMap t [i] '' resetDoublePyramid Q B ⊆ resetDoublePyramid Q B := by
    simpa only [show (F.placedWord () (G.activeMotion_ratio_pos t) [⟨i,hi⟩] : _ → _) =
      G.wordMap t [i] from funext (hMap i hi)] using hInside ⟨i,hi⟩
  have hDis' (i j : I) (hne : i ≠ j) (hi : 0 < G.ratio t i) (hj : 0 < G.ratio t j) :
      Disjoint (G.wordMap t [i] '' resetDoublePyramid Q B)
        (G.wordMap t [j] '' resetDoublePyramid Q B) := by
    have hne' : (⟨i,hi⟩ : G.ActiveSite t) ≠ ⟨j,hj⟩ := by
      intro e
      exact hne (congrArg Subtype.val e)
    simpa only [show (F.placedWord () (G.activeMotion_ratio_pos t) [⟨i,hi⟩] : _ → _) =
        G.wordMap t [i] from funext (hMap i hi),
      show (F.placedWord () (G.activeMotion_ratio_pos t) [⟨j,hj⟩] : _ → _) =
        G.wordMap t [j] from funext (hMap j hj)] using hDis hne'
  have hFlat' (i : I) (hi : 0 < G.ratio t i) (z : Ambient ((n+1)+1))
      (hz : z ∈ resetDoublePyramid Q B) :
      G.wordMap t [i] z ∈ G.base ∪ G.piece t [] ↔ z ∈ G.base := by
    have hh := hFlat ⟨i,hi⟩ z hz
    rw [hMap, G.activeMotion_piece t] at hh
    exact hh
  refine ⟨fun w hw => G.fluid_word_agrees_of_first_generation t _
    hPiece hInside' hDis' hFlat' w hw, ?_⟩
  intro i hi
  rintro _ ⟨z,hz,rfl⟩
  have hzWide := resetDoublePyramid_mono_aperture Q hbB.le hz
  have hIn := hInside' i hi ⟨z,hzWide,rfl⟩
  have hClosed := hFirst ⟨i,hi⟩ ⟨z,hzWide,hMap i hi z⟩
  have hThin := centered_closedThinPyramid_height_le_resetWall hη.le hClosed
  have hPos : 0 < resetWall Q (G.wordMap t [i] z) := by
    by_contra! hn
    have hh : |(G.wordMap t [i] z) (Fin.last (n+1))| < B*resetWall Q (G.wordMap t [i] z) := hIn
    have hz0 := le_antisymm hn (infDist_nonneg (x := dropLast (G.wordMap t [i] z)) (s := Qᶜ))
    change resetWall Q (G.wordMap t [i] z) = 0 at hz0
    rw [hz0, mul_zero] at hh
    exact (abs_nonneg _).not_gt hh
  exact hThin.trans_lt (mul_lt_mul_of_pos_right hηb hPos)

theorem centered_frontier_thin_from_global_lower {η : ℝ} (hη : 0 ≤ η)
    (t : X) (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    {z : Ambient ((n+1)+1)} (hz : z ∈ frontier (G.fluid t)) :
    |z (Fin.last (n+1))| ≤ η*resetWall Q z := by
  have hNonpos : z (Fin.last (n+1)) ≤ 0 := by
    apply le_of_not_gt
    intro hzPos
    have hNot := hz
    rw [frontier, (G.open_fluid t).interior_eq] at hNot
    apply hNot.2 (G.base_subset_fluid t ?_)
    rw [hBase]
    exact hzPos
  rcases eq_or_lt_of_le hNonpos with hZero | hNeg
  · rw [hZero, abs_zero]
    exact mul_nonneg hη infDist_nonneg
  · have hClosed : IsClosed {p : Ambient ((n+1)+1) |
        |p (Fin.last (n+1))| ≤ η*resetWall Q p} :=
      isClosed_le (PiLp.continuous_apply 2 _ _).abs
        (continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast (n+1))))
    exact closure_minimal (fun p hp => centered_closedThinPyramid_height_le_resetWall hη (hThin hp))
      hClosed (G.lower_frontier_mem_closure_diff t hz hNeg)


private def centeredUnitWallCut (i : Fin (n+1) × Bool) : TerminalAffineCut ((n+1)+1) :=
  ⟨pyramidWallDirection i.1, pyramidWallOrigin 0 1 i.1 i.2, pyramidWallDirection_codim i.1⟩

/-- The smaller physical word aperture has null wall for the actual
global entrance law. The larger marked region is used for open local
agreement, including the exterior side of the smaller wall. -/
theorem centered_word_wall_null_of_wide_windows {η b B K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hbB : b < B)
    (t : X) (w : List I) (hw : 0 < G.siteWidth t w)
    (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
      G.fluid t ∩ resetDoublePyramid Q B)
    (shape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    planarEntranceMeasure (G.open_fluid t)
      (frontier (G.wordAperture t (resetDoublePyramid Q b) w)) = 0 := by
  let e := G.wordSimilarity t w hw
  let S := frontier (G.wordAperture t (resetDoublePyramid Q b) w)
  have hLocal (y : Ambient ((n+1)+1)) (hy : y ∈ frontier (G.fluid t)) :=
    G.centered_frontier_thin_from_global_lower hη t hBase hThin hy
  have hCover : S ∩ frontier (G.fluid t) ⊆ ⋃ j, (G.wordCut t w hw (centeredUnitWallCut j)).points := by
    intro x hx
    let y := e.symm x
    have hy : y ∈ frontier (resetDoublePyramid Q b) := by
      have h : y ∈ e ⁻¹' S := by
        change e (e.symm x) ∈ S
        simpa using hx.1
      dsimp only [S] at h
      rwa [e.preimage_frontier, G.wordAperture_eq_image t _ w hw, e.injective.preimage_image] at h
    have hyThin := G.word_wall_thin_of_open_window_agreement t w hw Q hbB hAgree hLocal ⟨hx.2,hx.1⟩
    change |y (Fin.last (n+1))| ≤ η*resetWall Q y at hyThin
    have hNo : y ∉ resetDoublePyramid Q b := by
      have h := hy
      rw [frontier, (isOpen_resetDoublePyramid Q b).interior_eq] at h
      exact h.2
    have hZero : resetWall Q y = 0 := by
      apply le_antisymm _ infDist_nonneg
      by_contra! hp
      exact hNo (hyThin.trans_lt (mul_lt_mul_of_pos_right hηb hp))
    have hHeight : y (Fin.last (n+1)) = 0 := by
      rw [hZero, mul_zero, abs_nonpos_iff] at hyThin
      exact hyThin
    have hyClosed : y ∈ closedThinPyramid 0 1 b :=
      closure_minimal (unitResetDoublePyramid_subset_closedThin (hη.trans_lt hηb))
        (isClosed_closedThinPyramid 0 1 b) (frontier_subset_closure hy)
    have hNotIn : dropLast y ∉ Q := by
      intro hIn
      have hh : 0 < resetWall Q y :=
        ((isOpen_centered_unit_base (n+1)).isClosed_compl.notMem_iff_infDist_pos
          sweepUnitBase_compl_nonempty).mp (by simpa using hIn)
      exact hh.ne' hZero
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), (1:ℝ)/2 ≤ |y j.castSucc| := by
      by_contra! h
      exact hNotIn h
    have hUpper : |y j.castSucc| ≤ 1/2 := by
      have h := (hyClosed j).1
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at h
      linarith
    have hAbs := hUpper.antisymm hj
    have hEdge : ∃ u : Bool, y ∈ (centeredUnitWallCut (j,u)).points := by
      by_cases hNonneg : 0 ≤ y j.castSucc
      · refine ⟨true, ?_⟩
        change y ∈ pyramidWallEdge 0 1 j true
        rw [mem_pyramidWallEdge_iff]
        rw [abs_of_nonneg hNonneg] at hAbs
        simpa only [PiLp.zero_apply, ite_eq_left rfl, zero_add] using ⟨hAbs,hHeight⟩
      · refine ⟨false, ?_⟩
        change y ∈ pyramidWallEdge 0 1 j false
        rw [mem_pyramidWallEdge_iff]
        rw [abs_of_neg (lt_of_not_ge hNonneg)] at hAbs
        have hNeg : y j.castSucc = -(1:ℝ)/2 := by linarith
        simp [hHeight]
        linarith
    obtain ⟨u, hu⟩ := hEdge
    have hCut : (G.wordCut t w hw (centeredUnitWallCut (j,u))).points =
        e '' (centeredUnitWallCut (j,u)).points := by
      rw [ResetMotion.wordCut, TerminalAffineCut.points_map]
      congr 1
    exact mem_iUnion.mpr ⟨(j,u), hCut ▸ ⟨y,hu,e.apply_symm_apply x⟩⟩
  obtain ⟨floor,hFloor⟩ := shape.lower
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) shape.upper hFloor
  have hEq : planarEntranceMeasure (G.open_fluid t) S =
      planarEntranceMeasure (G.open_fluid t) (S ∩ frontier (G.fluid t)) :=
    measure_congr (hFront.mono fun _ hz => ⟨fun hy => ⟨hy,hz⟩, And.left⟩)
  rw [hEq]
  exact measure_mono_null hCover (measure_iUnion_null fun j =>
    (G.wordCut t w hw (centeredUnitWallCut j)).planarEntranceMeasure_eq_zero
      (G.open_fluid t) shape hK hM hτ hτK)

/-- The marked centered attenuation retains its cylinder cells under the
same aperture shrink that gives wall nullity. -/
theorem centered_word_cells_eq_shrunk {η b B : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hbB : b ≤ B)
    (t : X) (w : List I) (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hAgree : ∀ hw : 0 < G.siteWidth t w,
      (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
        G.fluid t ∩ resetDoublePyramid Q B) :
    G.wordBoundaryCell t (resetDoublePyramid Q b) w =
      G.wordBoundaryCell t (resetDoublePyramid Q B) w :=
  G.wordBoundaryCell_eq_shrunk_of_open_window_agreement t w Q hηb hbB hAgree
    (fun _ hz => G.centered_frontier_thin_from_global_lower hη t hBase hThin hz)

end ResetMotion

end

end ABG5
