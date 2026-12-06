module

public import ABG5.HighSeedNativeProvenance
public import ABG5.HighSeedFlatGermAtlas
public import ABG5.HighSeedTerminalRecords
public import ABG5.HighSeedAffine
public import ABG5.G26PolyhedralAtlas

/-! Fixed native cut types for all old high-prototype width cutoffs. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem native_rootFrozen_eq_widthCutoff_zero (B : GeneratorBounds t) :
    (nativeClippedMotion B).base ∪ (nativeClippedMotion B).piece () [] =
      (motion B).widthCutoff () 0 := by
  rw [nativeClippedMotion_rootFrozen_eq]
  let G := motion B
  ext x
  rw [G.mem_widthCutoff_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨[],by norm_num [resetOctadicSide],h⟩
  · rintro (h | ⟨w,hw,hx⟩)
    · exact Or.inl h
    · cases w with
      | nil => exact Or.inr hx
      | cons a w =>
        have hWidth : G.siteWidth () (a::w) ≤ 1/8 := by
          rw [G.siteWidth_cons]
          exact (mul_le_of_le_one_right (G.ratio_bounds () a).1 (G.siteWidth_le_one () w)).trans
            (G.ratio_bounds () a).2
        have hOne : (1:ℝ) ≤ G.siteWidth () (a::w) := by simpa [resetOctadicSide] using hw
        linarith

/-- Every genuine nonflat point of every old high cutoff is recorded by
the same list of native prototype cuts and basal rims. The actual active
word supplies both the old bin and its physical recording center. -/
theorem exists_native_widthCutoff_nonflat_recording (B : GeneratorBounds t) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ cut : J → TerminalAffineCut 3,
      ∀ m (x : Ambient 3),
        x ∈ frontier ((motion B).widthCutoff () m) →
        x ∈ resetDoublePyramid (sweepUnitBase 2) (1/5) →
        (¬ HasFlatGerm ((motion B).widthCutoff () m) x) →
        ∃ (w : List (HighLabel t)) (k : ℕ), k ≤ m ∧
          resetOctadicSide (k+1) < (motion B).siteWidth () w ∧
          (motion B).siteWidth () w ≤ resetOctadicSide k ∧
          dist x ((motion B).wordMap () w 0) ≤ 5*resetOctadicSide k ∧
          ∃ j, x ∈ (nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) w ''
            (cut j).points := by
  classical
  let H := nativeClippedMotion B
  let h := nativeClippedMotion_ratio_pos B
  let R := resetDoublePyramid (sweepUnitBase 2) (1/5)
  let F := H.base ∪ H.piece () []
  have hF : IsOpen F := H.open_base.union (H.open_piece () [])
  have hF0 : F = (motion B).widthCutoff () 0 := native_rootFrozen_eq_widthCutoff_zero B
  have hAffine : FiniteAffineSet F := hF0.symm ▸ affine_motion_widthCutoff B 0
  obtain ⟨K,hK,hUniform⟩ := exists_sweepPredecessorGeometry B
  have hPhase : UniformPhaseModel F K := hF0.symm ▸ hUniform.uniform_cutoff 0
  have hExt : HasExteriorCorkscrews F :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (one_div_pos.mpr (by linarith)) hPhase.corkscrews
  obtain ⟨N,T,hSig⟩ := hAffine.exists_terminalSignRealization
  have hROpen : IsOpen R := isOpen_resetDoublePyramid _ _
  have hRB : Bornology.IsBounded R :=
    Metric.isBounded_ball.subset ((unitResetDoublePyramid_subset_closedThin
      (by norm_num : (0:ℝ) < 1/5)).trans (closedThinPyramid_subset_ball (by decide : 0 < 2)
        (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) ≤ 1/5)))
  obtain ⟨chart,_,_,_,hCover,hSide⟩ := exists_tiltedTerminal_atlas
    (by decide : 0 < 2) hSig hF hExt hROpen hRB
  let J := TerminalSeamIndex T ⊕ (Fin 2 × Bool)
  let cut : J → TerminalAffineCut 3 := Sum.elim (terminalSeam T) initialTerminalRimCut
  refine ⟨J,Fintype.ofFinite J,cut,?_⟩
  intro m x hx hxR hNonflat
  have hBin (w : List (HighLabel t)) (hw : resetOctadicSide m ≤ (motion B).siteWidth () w)
      (hDist : dist x ((motion B).wordMap () w 0) ≤ 5*(motion B).siteWidth () w)
      (hEdge : ∃ j, x ∈ H.placedWord () h w '' (cut j).points) :
      ∃ (w : List (HighLabel t)) (k : ℕ), k ≤ m ∧
        resetOctadicSide (k+1) < (motion B).siteWidth () w ∧
        (motion B).siteWidth () w ≤ resetOctadicSide k ∧
        dist x ((motion B).wordMap () w 0) ≤ 5*resetOctadicSide k ∧
        ∃ j, x ∈ H.placedWord () h w '' (cut j).points := by
    obtain ⟨k,hk,_⟩ := exists_unique_activation_width_bin hw ((motion B).siteWidth_le_one () w)
    exact ⟨w,k,hk.1,hk.2.1,hk.2.2,
      hDist.trans (mul_le_mul_of_nonneg_left hk.2.2 (by norm_num)),hEdge⟩
  rcases native_widthCutoff_active_word_provenance B m hx with hRim | hChart
  · obtain ⟨w,hw,hCl,y,hy,rfl⟩ := hRim
    apply hBin w hw (native_widthCutoff_recording_radius B w (Or.inl hCl))
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hi
    exact ⟨.inr (i,e),y,he,rfl⟩
  · obtain ⟨w,hw,hSup,hFront,V,hV,hxV,hEq⟩ := hChart
    let E := H.placedWord () h w
    obtain ⟨y,hyEq⟩ := E.surjective x
    have hFR : y ∈ frontier F := by
      change x ∈ frontier (E '' F) at hFront
      rw [← E.image_frontier,← hyEq,E.injective.mem_set_image] at hFront
      exact hFront
    have hyR : y ∈ R := by
      cases w with
      | nil =>
        have he : E y = y := by simp [E,ResetMotion.placedWord,ResetMotion.wordSimilarity_apply,ResetMotion.wordMap]
        exact (he.symm.trans hyEq) ▸ hxR
      | cons a w =>
        change x ∈ E '' R at hSup
        rwa [← hyEq,E.injective.mem_set_image] at hSup
    have hDist := native_widthCutoff_recording_radius B w (Or.inr ⟨y,hyR,hyEq⟩)
    apply hBin w hw hDist
    have hNo : ¬ HasFlatGerm F y := by
      intro hY
      have hMove := hY.exitSimilarity_image (H.wordMap () w 0)
        (H.positive_word_width () h w) (H.wordTurn w)
      change HasFlatGerm (E '' F) (E y) at hMove
      rw [hyEq] at hMove
      exact hNonflat (hMove.of_local_agreement hV hxV hEq)
    have hSeam : y ∈ ⋃ j, (terminalSeam T j).points := by
      by_contra hNoSeam
      have hReg : y ∈ ⋃ i, (chart i).physicalPatch := hCover.symm ▸ ⟨⟨hFR,hyR⟩,hNoSeam⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hReg
      obtain ⟨U,hU,hPatch,hHalf⟩ := hSide i
      exact hNo (hasFlatGerm_of_signed_chart hU hPatch hHalf hi)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hSeam
    exact ⟨.inl j,y,hj,hyEq⟩

end

end ABG5.HighSeedReference
