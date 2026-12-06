module

public import ABG5.G26OpenBranchCutAtlas

/-! The literal successor's native open-branch record factory. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

local notation "full" => (⟨1, by simp⟩ : Icc (0:ℝ) 1)

theorem native_widthCutoff_zero {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X J) (t : X) : G.widthCutoff t 0 = G.base ∪ G.piece t [] := by
  ext x
  rw [G.mem_widthCutoff_iff]
  constructor
  · rintro (h | ⟨w,hw,hx⟩)
    · exact Or.inl h
    · cases w with
      | nil => exact Or.inr hx
      | cons a w =>
          have hWidth : G.siteWidth t (a::w) ≤ G.contraction := by
            rw [G.siteWidth_cons]
            exact (mul_le_of_le_one_right (G.ratio_bounds t a).1 (G.siteWidth_le_one t w)).trans
              (G.ratio_bounds t a).2
          have hOne : (1:ℝ) ≤ G.siteWidth t (a::w) := by simpa [resetOctadicSide] using hw
          exact (G.contraction_lt_one.not_ge (hOne.trans hWidth)).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨[],by norm_num [resetOctadicSide],h⟩

private theorem native_cap_y_inside {lo hi width y : ℝ} (hWidth : 0 < width)
    (hp : 0 < capAmplitude lo hi width y) : lo < y ∧ y < hi := by
  rw [capAmplitude,lt_max_iff] at hp
  have hh := (lt_min_iff.mp (hp.resolve_right (lt_irrefl _))).1
  rw [lt_div_iff₀ hWidth,zero_mul,lt_min_iff] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

private theorem native_cap_rise {lo hi width y : ℝ} (hWidth : 0 < width)
    (hSpace : 2*width ≤ hi-lo) (hy : y ∈ Ioo lo (lo+width)) :
    capAmplitude lo hi width y = (y-lo)/width :=
  capAmplitude_eq_rising_ramp hWidth hSpace hy.1.le hy.2.le

private theorem native_cap_fall {lo hi width y : ℝ} (hWidth : 0 < width)
    (hSpace : 2*width ≤ hi-lo) (hy : y ∈ Ioo (hi-width) hi) :
    capAmplitude lo hi width y = (hi-y)/width := by
  rw [capAmplitude_transverse_reflection,capAmplitude_eq_rising_ramp hWidth (by linarith)
    (by linarith [hy.2]) (by linarith [hy.1])]
  ring

private theorem native_cap_open_affine_branch {lo hi width y : ℝ} (hWidth : 0 < width)
    (hSpace : 2*width ≤ hi-lo) (hp : 0 < capAmplitude lo hi width y)
    (hJ₁ : y ≠ lo+width) (hJ₂ : y ≠ hi-width) :
    ∃ (I : Set ℝ) (α β : ℝ), IsOpen I ∧ y ∈ I ∧
      ∀ s ∈ I, 0 < α*s+β ∧ capAmplitude lo hi width s = α*s+β := by
  obtain ⟨hLo,hHi⟩ := native_cap_y_inside hWidth hp
  by_cases hRise : y < lo+width
  · refine ⟨Ioo lo (lo+width),width⁻¹,-lo/width,isOpen_Ioo,⟨hLo,hRise⟩,?_⟩
    intro s hs
    have hEq : (s-lo)/width = width⁻¹*s+(-lo/width) := by ring
    exact ⟨hEq ▸ div_pos (sub_pos.mpr hs.1) hWidth,(native_cap_rise hWidth hSpace hs).trans hEq⟩
  · by_cases hMiddle : y < hi-width
    · refine ⟨Ioo (lo+width) (hi-width),0,1,isOpen_Ioo,
        ⟨lt_of_le_of_ne (le_of_not_gt hRise) hJ₁.symm,hMiddle⟩,?_⟩
      intro s hs
      rw [zero_mul,zero_add]
      exact ⟨one_pos,capAmplitude_eq_one_of_middle hWidth hs.1.le (by linarith [hs.2])⟩
    · refine ⟨Ioo (hi-width) hi,-width⁻¹,hi/width,isOpen_Ioo,
        ⟨lt_of_le_of_ne (le_of_not_gt hMiddle) hJ₂.symm,hHi⟩,?_⟩
      intro s hs
      have hEq : (hi-s)/width = -width⁻¹*s+hi/width := by ring
      exact ⟨hEq ▸ div_pos (sub_pos.mpr hs.2) hWidth,(native_cap_fall hWidth hSpace hs).trans hEq⟩

set_option maxHeartbeats 2000000 in
/-- Cover every genuine nonflat point on a positive open branch of the
actual selected successor array, in the centered last-vertical root.
The applicable early records are finite and the late records are the
two literal transported tip cuts. -/
theorem exists_g26_actual_open_branch_native_atlas {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
    (old : G26LiteralReferenceData k η₀ cap₀ p₀) (hOldThin : η₀ ≤ 1/8)
    (R : G26SuccessorNativeRequest old hOldThin)
    (hContract : old.motion.contraction ≤ 1/8)
    (hOldAffine : FiniteAffineSet (old.motion.base ∪ old.motion.piece full []))
    (hOldPieceThin : old.motion.piece full [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) η₀) :
    let l := g26OctadicPitch R.q
    let c := R.w/4
    let lo := -(1/2:ℝ)+c
    let hi := 1/2-c
    let width := R.W*l
    let tip (s : Bool) := g26CenteredTipCut (k+2) (if s then hi else lo)
    ∃ A : G26NativeCutAtlas k l, ∃ radius tipRadius : ℝ, 0 < radius ∧ 0 < tipRadius ∧
      ∀ m j x (i : g26CellIndices (k+2) l c),
        x ∈ frontier (R.frozen m).domain → ¬ HasFlatGerm (R.frozen m).domain x →
        dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin (k+2)) l i →
        let y := x (Fin.last (k+3))
        0 < capAmplitude lo hi width y → y ≠ lo+width → y ≠ hi-width →
        let z := g26NativeCapSwapIso (k+2) x
        (∃ e ≤ m+j/2, ∃ q : A.Index m e,
          z ∈ (A.cut m e q).points ∧ z ∈ ball (A.center m e q) (radius*terminalBlockSide l e)) ∨
        ∃ s : Bool, infDist z (tip s).points ≤ tipRadius*terminalBlockSide l (j/2) := by
  intro l c lo hi width tip
  let G := old.motion
  let H := G.g26NativeActiveView full η₀
  let h := G.activeMotion_ratio_pos full
  let R₀ := (((k+2:ℕ):ℝ)+2)*(η₀+1)+1
  let D := 8*(max R₀ ((((k+2:ℕ):ℝ)+2)*(1+2*η₀)))
  have hη := old.thin_positive
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hn : 0 < k+2 := by omega
  have hl : 0 < l := resetOctadicSide_pos _
  have hW : 0 < R.W := by linarith [R.W_ge_one]
  have hWidth : 0 < width := mul_pos hW hl
  have hLen : l ≤ (hi-width)-(lo+width) := R.middle_length 0
  have hSpace : 2*width ≤ hi-lo := by linarith
  have hB := old.thin_lt_aperture
  obtain ⟨hEq,hRoot,hBase,hPiece,hInside,hDis,hFlat⟩ :=
    (old.first_generation full).g26_nativeView_geometry hη hB old.base_eq
  have hAff : FiniteAffineSet (H.base ∪ H.piece () []) := hRoot.symm ▸ hOldAffine
  have hUniform : UniformPhaseModel (H.base ∪ H.piece () []) old.sweep_constant := by
    rw [← native_widthCutoff_zero,hEq]
    exact old.sweep.uniform_cutoff 0
  have hExt : HasExteriorCorkscrews (H.base ∪ H.piece () []) :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls
      (one_div_pos.mpr (by linarith [old.sweep_constant_ge])) hUniform.corkscrews
  obtain ⟨Edge,hEdge,cut,hOldRecord⟩ := exists_g26_native_nonflat_predecessor_record H () h hn
    (by linarith : 0 < 3*η₀/2) (by linarith : 3*η₀/2 < 2*η₀) hB hR₀ hPiece hInside hDis hFlat hBase hAff hExt
  let _ : Fintype Edge := hEdge
  have hContract' : H.contraction ≤ 1/8 := hContract
  have hPiece' : H.piece () [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) (2*η₀) := by
    dsimp [H,ResetMotion.g26NativeActiveView]
    rw [ResetMotion.clipNativePrototype_piece_nil,G.activeMotion_piece,List.map_nil]
    exact inter_subset_left.trans (hOldPieceThin.trans (resetDoublePyramid_mono_aperture _ (by linarith)))
  have hFlat' i z (hz : z ∈ resetDoublePyramid (sweepUnitBase (k+2)) (2*η₀)) :
      H.placedWord () h [i] z ∈ H.base ∪ H.piece () [] ↔ z ∈ H.base :=
    (hFlat i z (resetDoublePyramid_mono_aperture _ hB.le hz)).trans (by rw [hBase])
  let σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)) := fun _ ↦ Equiv.refl _
  let flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool := fun _ _ ↦ false
  let E := nativeRampReflection (k+3)
  have hE : E 0 = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [E,nativeRampReflection,LinearIsometryEquiv.piLpCongrRight_apply]
  obtain ⟨U,hRise⟩ := exists_g26_open_ramp_cut_atlas H () h hContract'
    (by linarith : 0 < 2*η₀) hPiece' hInside hDis hFlat' (tip := lo) hl R.W_ge_eight_sevenths c
    σ flip cut (IsometryEquiv.refl _) rfl hD hR₀.le
  obtain ⟨V,hFall⟩ := exists_g26_open_ramp_cut_atlas H () h hContract'
    (by linarith : 0 < 2*η₀) hPiece' hInside hDis hFlat' (tip := -hi) hl R.W_ge_eight_sevenths c
    σ flip cut E hE hD hR₀.le
  obtain ⟨M,hMid⟩ := exists_g26_open_middle_cut_atlas H () h hContract'
    (by linarith : 0 < 2*η₀) hPiece' hInside hDis hFlat' hl hLen c σ flip cut hD
  let Rc := (((k+2:ℕ):ℝ)+2)*(1+2*η₀)
  let radius := D+(1+Rc/R.W)/2+1
  have hRc : 0 ≤ Rc := by dsimp [Rc]; positivity
  have hRadius : 0 < radius := by dsimp [radius]; positivity
  have hMidRadius : D+1 ≤ radius := by
    dsimp [radius]
    linarith [div_nonneg hRc hW.le]
  refine ⟨U.join (V.join M),radius,R₀+R.W,hRadius,by positivity,?_⟩
  intro m j x i hxFr hxNo hxCell y hp hJ₁ hJ₂ z
  obtain ⟨I,α,β,hI,hyI,hAff⟩ := native_cap_open_affine_branch hWidth hSpace hp hJ₁ hJ₂
  let E₀ := exitSimilarity ((R.frozen m).centers i) (mul_pos hl hp) (sweepSignedOrientation (σ i) (flip i))
  let v := E₀.symm (dropLast x)
  have hOld : v ∈ frontier (G.widthCutoff full m) ∧ ¬ HasFlatGerm (G.widthCutoff full m) v :=
    g26FrozenMicrocell_open_branch_old_nonflat G full old.sweep (by linarith [old.sweep_constant_ge])
      hη.le hOldThin hn m hl c hW σ flip i x hxCell hI hyI hAff hp hxFr hxNo
  have hvR : v ∈ ball 0 R₀ := G.nonflat_frontier_in_native_observation full old.sweep hη.le hn m hOld.1 hOld.2
  obtain ⟨w,a,hRet,ha,hBin₁,hBin₂,hDist,edge,hCut⟩ :=
    hOldRecord m ((hEq m).symm ▸ hOld.1) hvR ((hEq m).symm ▸ hOld.2)
  have hvHeight : |v (Fin.last (k+2))| ≤ R₀ :=
    ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le v _).trans
      (by simpa only [dist_zero_right] using (mem_ball.mp hvR).le)
  have hStep : resetOctadicSide a = 8*resetOctadicSide (a+1) := by
    rw [resetOctadicSide,resetOctadicSide,pow_succ]
    ring
  have hvDist : dist v (H.wordMap () w 0) ≤ D*H.siteWidth () w := by
    refine hDist.trans ?_
    rw [hStep]
    dsimp [D,R₀] at *
    nlinarith [mul_le_mul_of_nonneg_left hBin₁.le (by positivity :
      0 ≤ max ((((k+2:ℕ):ℝ)+2)*(η₀+1)+1) ((((k+2:ℕ):ℝ)+2)*(1+2*η₀)))]
  have hxLayer : horizontalLayer y ((R.frozen m).centers i+(l*capAmplitude lo hi width y) •
      sweepSignedOrientation (σ i) (flip i) v) = x := by
    have hLift : E₀ v = dropLast x := E₀.apply_symm_apply _
    rw [exitSimilarity_apply] at hLift
    rw [hLift]
    apply WithLp.ofLp_injective 2
    funext a
    refine Fin.lastCases ?_ (fun j ↦ ?_) a <;> simp [y,horizontalLayer,dropLast,Fin.snoc_castSucc]
  obtain ⟨hLo,hHi⟩ := native_cap_y_inside hWidth hp
  by_cases hL : y < lo+width
  · have hAmp := native_cap_rise hWidth hSpace (y := y) ⟨hLo,hL⟩
    have hxOrd := hxLayer
    rw [hAmp] at hxOrd
    have hp₁ : (y-lo)/(R.W*l) ≤ 1 := by
      apply (div_le_iff₀ hWidth).mpr
      linarith
    have hp' : 0 < (y-lo)/(R.W*l) := hAmp ▸ hp
    have hRec := hRise m j a i w edge hRet ha hBin₁ hBin₂ hCut hvDist hvHeight hp' hp₁
    change horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      (l*((y-lo)/(R.W*l))) • sweepSignedOrientation (σ i) (flip i) v) = x at hxOrd
    have hRefl (z : Space (k+1)) : IsometryEquiv.refl _ z = z := rfl
    simp only [hRefl,hxOrd] at hRec
    rcases hRec with ⟨e,he,q,hq,hball⟩ | ht
    · exact Or.inl ⟨e,he,Sum.inl q,hq,hball⟩
    · refine Or.inr ⟨false,?_⟩
      change infDist z (g26CenteredTipCut (k+2) lo).points ≤ _
      rw [← g26TransportedRampTipCut_refl_points]
      exact ht
  · by_cases hM : y < hi-width
    · have hy : y ∈ Ioc (lo+width) (hi-width) :=
        ⟨lt_of_le_of_ne (le_of_not_gt hL) hJ₁.symm,hM.le⟩
      have hAmp : capAmplitude lo hi width y = 1 :=
        capAmplitude_eq_one_of_middle hWidth hy.1.le (by linarith [hy.2])
      have hxOrd := hxLayer
      rw [hAmp,mul_one] at hxOrd
      have hRec := hMid m a i w edge hRet hBin₁ hBin₂ hCut hvDist hy
      change horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
        l • sweepSignedOrientation (σ i) (flip i) v) = x at hxOrd
      simp only [hxOrd] at hRec
      obtain ⟨q,hq,hball⟩ := hRec
      refine Or.inl ⟨a,by omega,Sum.inr (Sum.inr q),hq,?_⟩
      exact ball_subset_ball (mul_le_mul_of_nonneg_right hMidRadius (terminalBlockSide_pos hl _).le) hball
    · have hy : y ∈ Ioo (hi-width) hi := ⟨lt_of_le_of_ne (le_of_not_gt hM) hJ₂.symm,hHi⟩
      have hAmp := native_cap_fall hWidth hSpace hy
      have hp₁ : (-y- -hi)/(R.W*l) ≤ 1 := by
        apply (div_le_iff₀ hWidth).mpr
        linarith [hy.1]
      have hp' : 0 < (-y- -hi)/(R.W*l) := by
        rw [show -y- -hi = hi-y by ring,← hAmp]
        exact hp
      have hxOrd : E (horizontalLayer (-y) ((R.frozen m).centers i+(l*((-y- -hi)/width)) •
          sweepSignedOrientation (σ i) (flip i) v)) = x := by
        rw [show -y- -hi = hi-y by ring,← hAmp]
        change nativeRampReflection (k+3) (horizontalLayer (-y) _) = x
        rwa [nativeRampReflection_horizontalLayer,neg_neg]
      have hRec := hFall m j a i w edge hRet ha hBin₁ hBin₂ hCut hvDist hvHeight hp' hp₁
      change E (horizontalLayer (-y) (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
        (l*((-y- -hi)/(R.W*l))) • sweepSignedOrientation (σ i) (flip i) v)) = x at hxOrd
      simp only [hxOrd] at hRec
      rcases hRec with ⟨e,he,q,hq,hball⟩ | ht
      · exact Or.inl ⟨e,he,Sum.inr (Sum.inl q),hq,hball⟩
      · refine Or.inr ⟨true,?_⟩
        change infDist z (g26CenteredTipCut (k+2) hi).points ≤ _
        rw [← g26TransportedRampTipCut_reflect_points]
        exact ht

end

end ABG5
