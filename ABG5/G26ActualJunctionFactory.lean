module

public import ABG5.G26ActualOpenBranchFactory
public import ABG5.G26NativeJunctionRecords
public import ABG5.G26NativeRecordAssembly

/-! Literal positive junction records for the actual successor. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

local notation "full" => (⟨1, by simp⟩ : Icc (0:ℝ) 1)

private theorem exists_g26_native_junction_predecessor_records
    {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j) (hd : 0 < d)
    {η b B R : ℝ} (hη : 0 < η) (hηb : η < b) (hWide : b < B)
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
    ∃ (C S : Type) (_ : Fintype C) (_ : Fintype S)
      (chart : C → TiltedTerminalChart d) (cut : S → TerminalAffineCut (d+1)),
      ∀ m {v : Ambient (d+1)}, v ∈ frontier (G.widthCutoff u m) → v ∈ ball 0 R →
      ∃ (w : List J), resetOctadicSide m ≤ G.siteWidth u w ∧
        dist v (G.wordMap u w 0) ≤ max R (((d:ℝ)+2)*(1+b))*G.siteWidth u w ∧
        ((∃ a, v ∈ G.placedWord u h w '' (chart a).physicalPatch) ∨
          ∃ s, v ∈ ((cut s).placedWordImage G u h w).points) := by
  classical
  let P := resetDoublePyramid (sweepUnitBase d) b
  let F := G.base ∪ G.piece u []
  let O := ball (0 : Ambient (d+1)) R
  have hF : IsOpen F := G.open_base.union (G.open_piece u [])
  have hb := hη.trans hηb
  have hPbounded : Bornology.IsBounded P := isBounded_ball.subset (fun _ hz ↦
    closedThinPyramid_subset_ball hd one_pos hb.le (unitResetDoublePyramid_subset_closedThin hb hz))
  obtain ⟨_,T,hT⟩ := hAffine.exists_terminalSignRealization
  obtain ⟨chart,_,_,_,hCover,_⟩ := exists_tiltedTerminal_atlas hd hT hF hExt
    (isOpen_ball.union (isOpen_resetDoublePyramid _ _)) (isBounded_ball.union hPbounded)
  have hAtlas (z : Ambient (d+1)) (hz : z ∈ frontier F) (hzP : z ∈ O ∪ P) :
      (∃ a, z ∈ (chart a).physicalPatch) ∨ ∃ s, z ∈ (terminalSeam T s).points := by
    have hCov := (tiltedTerminal_marking_of_atlas (show O ∪ P ⊆ O ∪ P from Subset.rfl) hCover) ⟨hz,hzP⟩
    exact hCov.imp mem_iUnion.mp mem_iUnion.mp
  let S := TerminalSeamIndex T ⊕ (Fin d × Bool)
  let cut : S → TerminalAffineCut (d+1) := Sum.elim (terminalSeam T) nativePrototypeRimCut
  let D := max R (((d:ℝ)+2)*(1+b))
  refine ⟨_,S,Fintype.ofFinite _,Fintype.ofFinite _,chart,cut,?_⟩
  intro m v hv hvO
  have hDistance (w : List J) (hvP : v ∈ closure (G.placedWord u h w '' P)) :
      dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w :=
    (G.nativeClosureSupport_dist_le u h hd hb w hvP).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.siteWidth_bounds u w).1)
  rcases G.widthCutoff_native_atlas_cover u h hd hη hηb hWide hPiece hIn hDis hFlat hBase O
    chart (terminalSeam T) hAtlas m hv hvO with ⟨w,hw,⟨z,hz,rfl⟩,hCl⟩ | ⟨w,hw,hCarve,hLocal⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨s,hs⟩ := mem_iUnion.mp hi
    refine ⟨w,hw,hDistance w hCl,Or.inr ⟨.inr (i,s),?_⟩⟩
    rw [TerminalAffineCut.points_placedWordImage]
    exact mem_image_of_mem _ hs
  · refine ⟨w,hw,?_,hLocal.imp_right ?_⟩
    · cases w with
      | nil =>
          change dist v 0 ≤ D*1
          rw [mul_one]
          exact (mem_ball.mp hvO).le.trans (le_max_left _ _)
      | cons a w =>
          exact hDistance (a::w) (subset_closure (hCarve.2.2.1 hCarve.2.1))
    · rintro ⟨j,hj⟩
      refine ⟨.inl j,?_⟩
      rwa [TerminalAffineCut.points_placedWordImage]

set_option maxHeartbeats 2000000 in
private theorem exists_g26_fixed_junction_cut_atlas {k : ℕ} {X J C S : Type}
    [TopologicalSpace X] [Fintype C] [Fintype S]
    (G : ResetMotion (k+3) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP ⊆
      resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hDis : Pairwise fun j j' ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP)
      (G.placedWord u h [j'] '' resetDoublePyramid (sweepUnitBase (k+2)) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase (k+2)) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {l : ℝ} (hl : 0 < l) (c y : ℝ)
    (σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)))
    (flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool)
    (chart : C → TiltedTerminalChart (k+2)) (seam : S → TerminalAffineCut (k+3))
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ A : G26NativeCutAtlas k l,
      ∀ m a (i : g26CellIndices (k+2) l c) (w : List J) {v : Ambient (k+3)},
        resetOctadicSide m ≤ G.siteWidth u w →
        resetOctadicSide (a+1) < G.siteWidth u w → G.siteWidth u w ≤ resetOctadicSide a →
        dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w →
        ((∃ b, v ∈ G.placedWord u h w '' (chart b).physicalPatch) ∨
          ∃ s, v ∈ ((seam s).placedWordImage G u h w).points) →
        let z := g26NativeCapSwapIso (k+2) (horizontalLayer y
          (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i + l • sweepSignedOrientation (σ i) (flip i) v))
        ∃ q : A.Index m a, z ∈ (A.cut m a q).points ∧
          z ∈ ball (A.center m a q) ((D+1)*terminalBlockSide l a) := by
  classical
  have hn : 0 < k+2 := by omega
  let E := C ⊕ S
  let Rc := (((k+2:ℕ):ℝ)+2)*(1+bP)
  obtain ⟨Q,hOverlap⟩ := exists_g26_native_junction_record_overlap (Edge := E)
    G u h hn hq hbP hPiece hInside hDis hFlat (R := 2) zero_le_two
  obtain ⟨C₀,_,hCell⟩ := (Set.finite_range
    (fun i : g26CellIndices (k+2) l c ↦ sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i)).isBounded.exists_pos_norm_le
  let J₀ (m e : ℕ) := G26NativeJunctionRecord G u l c m e × E
  let center (m e : ℕ) (q : J₀ m e) := q.1.junctionCenter y σ flip
  let cut (m e : ℕ) (q : J₀ m e) : TerminalAffineCut (k+2+1+1) :=
    Sum.elim (fun a ↦ q.1.junctionCut h hl (chart a) y σ flip)
      (fun s ↦ q.1.cut ((seam s).placedWordImage G u h q.1.1.2.2) σ flip) q.2
  have hNorm (m e : ℕ) (q : J₀ m e) : ‖center m e q‖ ≤ C₀+l*Rc+|y| := by
    let i := q.1.1.2.1
    let w := q.1.1.2.2
    let v := sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      l • sweepSignedOrientation (σ i) (flip i) (G.wordMap u w 0)
    have hv : ‖v‖ ≤ C₀+l*Rc := by
      refine (norm_add_le _ _).trans (add_le_add (hCell _ (Set.mem_range_self i)) ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (native_wordCenter_norm_le G u h hn hbP hInside w) hl.le
    exact (native_norm_horizontalLayer_le y v).trans (add_le_add hv le_rfl)
  let A := G26NativeCutAtlas.of_ordinary hl J₀ (fun m e ↦ Fintype.ofFinite (J₀ m e)) center cut _ hNorm
    (Q*Fintype.card E) (fun m e x ↦ hOverlap hl c y σ flip m e x)
  refine ⟨A,?_⟩
  intro m a i w v hRet hBin₁ hBin₂ hv hLocal z
  let q : G26NativeJunctionRecord G u l c m a := ⟨(0,i,w),hRet,hBin₁,hBin₂⟩
  have hTransport (label : E)
      (hz : horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
        l • sweepSignedOrientation (σ i) (flip i) v) ∈
        (cut m a (q,label)).points ∩ ball (center m a (q,label)) ((D+1)*terminalBlockSide l a)) :
      ∃ j : A.Index m a, z ∈ (A.cut m a j).points ∧
        z ∈ ball (A.center m a j) ((D+1)*terminalBlockSide l a) := by
    refine ⟨(q,label),?_,?_⟩
    · change z ∈ ((cut m a (q,label)).isometricImage (g26NativeCapSwapIso (k+2))).points
      rw [TerminalAffineCut.points_isometricImage]
      exact mem_image_of_mem _ hz.1
    · change z ∈ ball (g26NativeCapSwapIso (k+2) (center m a (q,label))) _
      rw [mem_ball,(g26NativeCapSwapIso (k+2)).dist_eq]
      exact mem_ball.mp hz.2
  rcases hLocal with ⟨b,hb⟩ | ⟨s,hs⟩
  · exact hTransport (.inl b) (q.mem_junction_record h hl (chart b) y hD σ flip hb hv)
  · apply hTransport (.inr s)
    exact q.mem_record ((seam s).placedWordImage G u h w) (fun _ ↦ y) hl hD σ flip
      (by rw [sub_self,abs_zero]; exact (half_pos (terminalBlockSide_pos hl a)).le) hs hv

set_option maxHeartbeats 2000000 in
/-- Record both fixed unit-amplitude junctions of the actual selected cap.
Every old frontier point there is traced to an actual retained facet, seam, or rim. -/
theorem exists_g26_actual_junction_native_atlas {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
    (old : G26LiteralReferenceData k η₀ cap₀ p₀) (hOldThin : η₀ ≤ 1/8)
    (R : G26SuccessorNativeRequest old hOldThin)
    (hContract : old.motion.contraction ≤ 1/8)
    (hOldAffine : FiniteAffineSet (old.motion.base ∪ old.motion.piece full [])) :
    let l := g26OctadicPitch R.q
    let c := R.w/4
    let lo := -(1/2:ℝ)+c
    let hi := 1/2-c
    let width := R.W*l
    ∃ A : G26NativeCutAtlas k l, ∃ radius : ℝ, 0 < radius ∧
      ∀ m x (i : g26CellIndices (k+2) l c),
        x ∈ frontier (R.frozen m).domain →
        dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin (k+2)) l i →
        (x (Fin.last (k+3)) = lo+width ∨ x (Fin.last (k+3)) = hi-width) →
        let z := g26NativeCapSwapIso (k+2) x
        ∃ a ≤ m, ∃ q : A.Index m a, z ∈ (A.cut m a q).points ∧
          z ∈ ball (A.center m a q) (radius*terminalBlockSide l a) := by
  intro l c lo hi width
  let G := old.motion
  let H := G.g26NativeActiveView full η₀
  let h := G.activeMotion_ratio_pos full
  let R₀ := (((k+2:ℕ):ℝ)+2)*(η₀+1)+1
  let D := max R₀ ((((k+2:ℕ):ℝ)+2)*(1+2*η₀))
  have hη := old.thin_positive
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hD : 0 ≤ D := hR₀.le.trans (le_max_left _ _)
  have hn : 0 < k+2 := by omega
  have hl : 0 < l := resetOctadicSide_pos _
  have hW : 0 < R.W := by linarith [R.W_ge_one]
  have hWidth : 0 < width := mul_pos hW hl
  have hLen : l ≤ (hi-width)-(lo+width) := R.middle_length 0
  have hMid : lo+width ≤ hi-width := by linarith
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
  obtain ⟨C,S,hC,hS,chart,cut,hOldRecord⟩ := exists_g26_native_junction_predecessor_records H () h hn
    (by linarith : 0 < 3*η₀/2) (by linarith : 3*η₀/2 < 2*η₀) hB hPiece hInside hDis hFlat hBase hAff hExt
  let _ : Fintype C := hC
  let _ : Fintype S := hS
  have hContract' : H.contraction ≤ 1/8 := hContract
  have hPiece' : H.piece () [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) (2*η₀) :=
    hPiece.trans (resetDoublePyramid_mono_aperture _ (by linarith))
  have hFlat' i z (hz : z ∈ resetDoublePyramid (sweepUnitBase (k+2)) (2*η₀)) :
      H.placedWord () h [i] z ∈ H.base ∪ H.piece () [] ↔ z ∈ H.base :=
    (hFlat i z (resetDoublePyramid_mono_aperture _ hB.le hz)).trans (by rw [hBase])
  let σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)) := fun _ ↦ Equiv.refl _
  let flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool := fun _ _ ↦ false
  obtain ⟨U,hLower⟩ := exists_g26_fixed_junction_cut_atlas H () h hContract'
    (by linarith : 0 < 2*η₀) hPiece' hInside hDis hFlat' hl c (lo+width) σ flip chart cut hD
  obtain ⟨V,hUpper⟩ := exists_g26_fixed_junction_cut_atlas H () h hContract'
    (by linarith : 0 < 2*η₀) hPiece' hInside hDis hFlat' hl c (hi-width) σ flip chart cut hD
  refine ⟨U.join V,D+1,by positivity,?_⟩
  intro m x i hxFr hxCell hy z
  let y := x (Fin.last (k+3))
  have hAmp : capAmplitude lo hi width y = 1 := by
    rcases hy with hY | hY
    · rw [show y = lo+width from hY]
      exact capAmplitude_g26JunctionHeight hWidth hMid false
    · rw [show y = hi-width from hY]
      exact capAmplitude_g26JunctionHeight hWidth hMid true
  have hp : 0 < capAmplitude lo hi width y := hAmp.symm ▸ one_pos
  let E := exitSimilarity ((R.frozen m).centers i) hl (sweepSignedOrientation (σ i) (flip i))
  let v := E.symm (dropLast x)
  have hLift : E v = dropLast x := E.apply_symm_apply _
  have hFocus := (g26FrozenMicrocell_frontier_iff_positive_slice G full old.sweep
    (by linarith [old.sweep_constant_ge]) hη.le hOldThin hn m hl c hW σ flip i x hxCell hp).mp hxFr
  have hExit : exitSimilarity ((R.frozen m).centers i) (mul_pos hl hp)
      (sweepSignedOrientation (σ i) (flip i)) = E := by
    ext v
    simp only [E,exitSimilarity_apply,hAmp,mul_one]
  change dropLast x ∈ (exitSimilarity ((R.frozen m).centers i) (mul_pos hl hp) _) '' _ at hFocus
  rw [hExit,← hLift,E.injective.mem_set_image] at hFocus
  have hvR : v ∈ ball 0 R₀ := by
    by_contra hOut
    obtain ⟨_,_,_,hZero,_⟩ := G.widthCutoff_germ_outside_native_observation full old.sweep
      hη.le hn m hFocus hOut
    have hIn : dropLast v ∈ sweepUnitBase (k+2) := by
      apply (sweepPlaced_mem_microcell_iff (g26LatticeOrigin (k+2)) hl i (σ i) (flip i) v).mp
      change dropLast (E v) ∈ _
      rwa [hLift]
    have hPyramid : v ∈ resetDoublePyramid (sweepUnitBase (k+2)) η₀ := by
      apply (sweepUnitPyramid_mem_iff hn hη _).mpr
      intro j
      rw [hZero,abs_zero]
      exact mul_pos hη (sub_pos.mpr (hIn j))
    have hSmall := closedThinPyramid_subset_ball hn one_pos hη.le
      (unitResetDoublePyramid_subset_closedThin hη hPyramid)
    apply hOut (ball_subset_ball ?_ hSmall)
    dsimp [R₀]
    rw [mul_one,add_comm (1:ℝ) η₀]
    linarith
  obtain ⟨w,hRet,hDist,hLocal⟩ := hOldRecord m ((hEq m).symm ▸ hFocus) hvR
  obtain ⟨a,ha,_⟩ := exists_unique_activation_width_bin hRet (H.siteWidth_le_one () w)
  have hxOrd : horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      l • sweepSignedOrientation (σ i) (flip i) v) = x := by
    change horizontalLayer y (E v) = x
    rw [hLift]
    exact (splitLinear (k+3)).left_inv x
  rcases hy with hY | hY
  · obtain ⟨q,hCut,hBall⟩ := hLower m a i w hRet ha.2.1 ha.2.2 hDist hLocal
    have hx := (congrArg (fun t ↦ horizontalLayer t (E v)) hY.symm).trans hxOrd
    change horizontalLayer (lo+width) (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      l • sweepSignedOrientation (σ i) (flip i) v) = x at hx
    simp only [hx] at hCut hBall
    exact ⟨a,ha.1,Sum.inl q,hCut,hBall⟩
  · obtain ⟨q,hCut,hBall⟩ := hUpper m a i w hRet ha.2.1 ha.2.2 hDist hLocal
    have hx := (congrArg (fun t ↦ horizontalLayer t (E v)) hY.symm).trans hxOrd
    change horizontalLayer (hi-width) (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      l • sweepSignedOrientation (σ i) (flip i) v) = x at hx
    simp only [hx] at hCut hBall
    exact ⟨a,ha.1,Sum.inr q,hCut,hBall⟩

set_option maxHeartbeats 2000000 in
/-- One atlas records the actual rising, constant and falling branches,
including the two fixed unit-amplitude junctions. -/
theorem exists_g26_actual_positive_native_atlas {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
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
    ∃ A : G26NativeCutAtlas k l, ∃ radius tipRadius : ℝ,
      0 < radius ∧ 0 < tipRadius ∧ ∀ m j x (i : g26CellIndices (k+2) l c),
        x ∈ frontier (R.frozen m).domain → ¬ HasFlatGerm (R.frozen m).domain x →
        dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin (k+2)) l i →
        0 < capAmplitude lo hi width (x (Fin.last (k+3))) →
        A.EarlyOrTip tip radius tipRadius m j (g26NativeCapSwapIso (k+2) x) := by
  intro l c lo hi width tip
  obtain ⟨U,r,rt,hr,hrt,hOpen⟩ :=
    exists_g26_actual_open_branch_native_atlas old hOldThin R hContract hOldAffine hOldPieceThin
  obtain ⟨V,s,hs,hJoin⟩ := exists_g26_actual_junction_native_atlas old hOldThin R hContract hOldAffine
  have hl : 0 < l := resetOctadicSide_pos _
  refine ⟨U.join V,max r s,rt,hr.trans_le (le_max_left _ _),hrt,?_⟩
  intro m j x i hx hNo hCell hp
  by_cases hJ : x (Fin.last (k+3)) = lo+width ∨ x (Fin.last (k+3)) = hi-width
  · obtain ⟨a,ha,q,hCut,hBall⟩ := hJoin m x i hx hCell hJ
    apply Or.inl
    exact ⟨a,by omega,Sum.inr q,hCut,(mem_ball.mp hBall).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (terminalBlockSide_pos hl a).le)⟩
  · rcases hOpen m j x i hx hNo hCell hp (fun h ↦ hJ (Or.inl h)) (fun h ↦ hJ (Or.inr h)) with
      ⟨a,ha,q,hCut,hBall⟩ | hTip
    · apply Or.inl
      exact ⟨a,ha,Sum.inl q,hCut,(mem_ball.mp hBall).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (terminalBlockSide_pos hl a).le)⟩
    · exact Or.inr hTip

end

end ABG5
