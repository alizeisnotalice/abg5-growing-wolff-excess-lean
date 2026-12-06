module

public import ABG5.HighSeedRepeatedScore
public import ABG5.G26TerminalMeasurableCover
public import ABG5.TiltedTerminalCoverage
public import ABG5.G26AffinePrototype
public import ABG5.PolyhedralTerminalAtlas
public import ABG5.HighSeedRepeatedPhase
public import ABG5.TiltedRootAddressLaw

/-! Recording old-scale cuts for the actual three-dimensional first letter. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise

noncomputable section

/-- The physical cut centers at each old scale are separated on that
scale. Every center carries the same finite set of prototype cut types. -/
structure InitialNativeCutFamily (L : ℝ) (J : Type*) where
  rootCenter : Ambient 3
  rootRadius : ℝ
  rootRadius_pos : 0 < rootRadius
  centerDist : ℝ
  centerDist_pos : 0 < centerDist
  radiusFactor : ℝ
  radiusFactor_pos : 0 < radiusFactor
  cutFactor : ℝ
  cutFactor_pos : 0 < cutFactor
  Carrier : ℕ → ℕ → Type
  finiteCarrier : ∀ m k, Fintype (Carrier m k)
  center : ∀ m k, Carrier m k → Ambient 3
  cut : ∀ m k, Carrier m k → J → TerminalAffineCut 3
  separated : ∀ m k (u v : Carrier m k), u ≠ v →
    centerDist * terminalBlockSide L⁻¹ k ≤ dist (center m k u) (center m k v)
  enclosed : ∀ m k u, ball (center m k u) (2 * (radiusFactor * terminalBlockSide L⁻¹ k)) ⊆
    ball rootCenter (2 * rootRadius)

universe u v

variable {I : Type u} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- A physical cut on the scale of each short first-generation aperture
gives uniform recorded width tails. The exceptional set is removed from
the short-width events without changing the physical root law. -/
theorem InitialNativeCutFamily.exists_terminalRecords {U : ℕ → Set (Ambient 3)}
    {hU : ∀ m, IsOpen (U m)} {L C a b : ℝ} {J : Type v} [Fintype J]
    (hL : 0 < L) (N : InitialNativeCutFamily L J)
    (S : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m))
      initialRootAperture L C a b)
    (zeroLabel : ℕ → I) (hZero : ∀ m, S.age m (zeroLabel m) = 0)
    (nearCut : ∀ m i x, 0 < S.age m i →
      x ∈ closure (S.pose m i '' resetDoublePyramid (S.cube m i) b) →
      ∃ k ≤ m, ∃ u e,
        x ∈ entryTube (N.cut m k u e).points
          (N.cutFactor * terminalBlockSide L⁻¹ (m + S.age m i)) ∧
        x ∈ ball (N.center m k u) (N.radiusFactor * terminalBlockSide L⁻¹ k)) :
    ∃ S' : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m))
        initialRootAperture L C a b,
      S'.root = S.root ∧ S'.stationary = S.stationary ∧ S'.age = S.age ∧ S'.side = S.side ∧
      (∀ m, S'.code m =ᵐ[normalizeOn (planarEntranceMeasure (hU m)) initialRootAperture] S.code m) ∧
      Nonempty (InitialRepeatTerminalRecords.{u,v} hU S') := by
  classical
  let _ := N.finiteCarrier
  let X (m k : ℕ) := N.Carrier m k × J
  let recorded (m j : ℕ) : Set (Ambient 3) :=
    ⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ p : X m k,
      entryTube (N.cut m k p.1 p.2).points (N.cutFactor * terminalBlockSide L⁻¹ (m+j)) ∩
      ball (N.center m k p.1) (N.radiusFactor * terminalBlockSide L⁻¹ k)
  have hMeas (m j : ℕ) : MeasurableSet (recorded m j) := by
    show MeasurableSet (⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ p : X m k, _)
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
    exact MeasurableSet.iUnion fun p =>
      (measurableSet_lt (continuous_infDist_pt _).measurable measurable_const).inter measurableSet_ball
  have hCover m j :
      ∀ᵐ x ∂normalizeOn (planarEntranceMeasure (hU m)) initialRootAperture,
        terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j) →
          x ∈ recorded m j := by
    filter_upwards [S.coded_support m] with x hx hShort
    have hPos : 0 < S.age m (S.code m x 0) := by
      by_contra! h
      have hAge : S.age m (S.code m x 0) = 0 := Nat.eq_zero_of_le_zero h
      rw [hAge, Nat.add_zero] at hShort
      have hScale : terminalBlockSide L⁻¹ (m+j) ≤ terminalBlockSide L⁻¹ m := by
        unfold terminalBlockSide
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
        change (8 : ℝ)⁻¹ ^ (m+j) ≤ (8 : ℝ)⁻¹ ^ m
        rw [pow_add]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))
      exact hShort.not_ge hScale
    obtain ⟨k,hk,u,e,hTube,hBall⟩ := nearCut m (S.code m x 0) x hPos hx
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_iUnion_of_mem (u,e) ⟨?_,hBall⟩⟩
    exact hTube.trans (mul_lt_mul_of_pos_left hShort N.cutFactor_pos)
  obtain ⟨S',hRoot,hStat,hAge,hSide,hCode,hPoint⟩ :=
    exists_swept_code_pointwise_recording_cover hL.le S zeroLabel hZero recorded hMeas hCover
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound 3 N.centerDist_pos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) N.radiusFactor_pos.le)
  refine ⟨S',hRoot,hStat,hAge,hSide,hCode,⟨{
    rootCenter := N.rootCenter
    rootRadius := N.rootRadius
    rootRadius_pos := N.rootRadius_pos
    radiusFactor := N.radiusFactor
    radiusFactor_pos := N.radiusFactor_pos
    cutFactor := N.cutFactor
    cutFactor_pos := N.cutFactor_pos
    overlap := Q * Fintype.card J
    Index := X
    finiteIndex := fun _ _ => inferInstance
    center := fun m k p => N.center m k p.1
    direction := fun m k p => (N.cut m k p.1 p.2).direction
    anchor := fun m k p => (N.cut m k p.1 p.2).anchor
    codim := fun m k p => (N.cut m k p.1 p.2).codim
    enclosed := fun m k p => N.enclosed m k p.1
    overlap_bound := ?_
    cover := fun m j _ hx => hPoint m j _ hx.2
  }⟩⟩
  intro m k x
  apply recording_overlap_with_edge_types (N.center m k) _ Q _ x
  intro z
  simpa only [mul_assoc] using hQ (N.center m k)
    (terminalBlockSide_pos (inv_pos.mpr hL) k) (N.separated m k) z

/-- Finite native recordings extend from open supports to closed supports
with a fixed enlargement of the tube and recording radius. -/
theorem InitialNativeCutFamily.nearCut_on_closure {L : ℝ} {J : Type*} [Fintype J]
    (N : InitialNativeCutFamily L J) (m : ℕ) {w : ℝ} (hL : 0 < L) (hw : 0 < w)
    {E : Set (Ambient 3)}
    (nearCut : ∀ x ∈ E, ∃ k ≤ m, ∃ u e,
      x ∈ entryTube (N.cut m k u e).points (N.cutFactor * w / 2) ∧
      x ∈ ball (N.center m k u) (N.radiusFactor * terminalBlockSide L⁻¹ k / 2)) :
    ∀ x ∈ closure E, ∃ k ≤ m, ∃ u e,
      x ∈ entryTube (N.cut m k u e).points (N.cutFactor * w) ∧
      x ∈ ball (N.center m k u) (N.radiusFactor * terminalBlockSide L⁻¹ k) := by
  classical
  let _ := N.finiteCarrier
  let record (k : Fin (m+1)) (u : N.Carrier m k) (e : J) :=
    {z | infDist z (N.cut m k u e).points ≤ N.cutFactor*w/2} ∩
      closedBall (N.center m k u) (N.radiusFactor * terminalBlockSide L⁻¹ k / 2)
  let records := ⋃ (k : Fin (m+1)) (u : N.Carrier m k) (e : J), record k u e
  have hClosed : IsClosed records := by
    refine isClosed_iUnion_of_finite (fun k => isClosed_iUnion_of_finite fun u =>
      isClosed_iUnion_of_finite fun e => ?_)
    exact (isClosed_le (continuous_infDist_pt _) continuous_const).inter isClosed_closedBall
  have hSub : E ⊆ records := by
    intro x hx
    obtain ⟨k,hk,u,e,hTube,hBall⟩ := nearCut x hx
    refine mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_of_le hk⟩,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨e,?_⟩⟩⟩
    exact ⟨(show infDist x (N.cut m k u e).points < _ from hTube).le, ball_subset_closedBall hBall⟩
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (closure_minimal hSub hClosed hx)
  obtain ⟨u,hu⟩ := mem_iUnion.mp hk
  obtain ⟨e,he⟩ := mem_iUnion.mp hu
  refine ⟨k,Nat.le_of_lt_succ k.isLt,u,e,?_⟩
  refine ⟨?_,mem_ball.mpr ((mem_closedBall.mp he.2).trans_lt ?_)⟩
  · change infDist x (N.cut m k u e).points < N.cutFactor*w
    exact he.1.trans_lt (by linarith [mul_pos N.cutFactor_pos hw])
  · linarith [mul_pos N.radiusFactor_pos (terminalBlockSide_pos (inv_pos.mpr hL) k)]

/-- The four edges of the actual centered initial root. -/
def initialTerminalRimCut (e : Fin 2 × Bool) : TerminalAffineCut 3 :=
  ⟨pyramidWallDirection e.1, pyramidWallOrigin 0 1 e.1 e.2, pyramidWallDirection_codim e.1⟩

/-- Rejection by the actual parent box wall gives a recorded root-rim
edge at the child's scale. -/
theorem initialTerminal_near_rim {x z : Ambient 3} {η b A w : ℝ} (hη : 0 ≤ η)
    (hThin : z ∈ closedThinPyramid 0 1 η) (hWall : resetWall (sweepUnitBase 2) z < A*w)
    (hDist : dist x z < b*w) :
    ∃ e, x ∈ entryTube (initialTerminalRimCut e).points ((b+(1+η)*A)*w) := by
  have hBase : sweepUnitBase 2 = {v | ∀ i : Fin 2, |v i-(0 : Ambient 3) i.castSucc| < 1/2} := by
    ext v
    simp [sweepUnitBase]
  have hNE : (sweepUnitBase 2)ᶜ.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1:ℝ)),?_⟩
    intro h
    have hh : |(1:ℝ)| < 1/2 := h (0:Fin 2)
    norm_num at hh
  obtain ⟨i,e,he⟩ := thin_parent_wall_near_affine_cut hBase hNE hη hThin hWall
  refine ⟨(i,e),?_⟩
  change infDist x (pyramidWallEdge 0 1 i e) < _
  have hStep := infDist_le_infDist_add_dist (s := pyramidWallEdge 0 1 i e) (x := x) (y := z)
  have hEdge : infDist z (pyramidWallEdge 0 1 i e) < (1+η)*(A*w) := he
  calc
    _ ≤ infDist z (pyramidWallEdge 0 1 i e) + dist x z := hStep
    _ < (1+η)*(A*w) + b*w := add_lt_add hEdge hDist
    _ = _ := by ring

/-- A proper-depth terminal aperture approaches the boundary of its own
flat patch or an actual initial basal rim. The constants ignore the
cutoff and the number of flat patches. -/
theorem initialTerminal_near_patch_boundary_or_rim
    {C : Type*} {chart : C → TiltedTerminalChart 2} {A b η : ℝ} {minLevel : ℕ}
    (hA : 0 < A) (hb : 0 < b) (hη : 0 ≤ η)
    (hThin : ∀ c, (chart c).physicalPatch ⊆ closedThinPyramid 0 1 η)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)
    (hDeep : minLevel < s.1.2.1) {x : Ambient 3} (hx : x ∈ s.support b) :
    let D := 8*(A+Real.sqrt 2)
    (∃ v ∈ frontier (chart s.1.1).patch,
      dist x ((chart s.1.1).pose (resetFrameBasePoint v)) < (b+D)*s.width) ∨
    (∃ e, x ∈ entryTube (initialTerminalRimCut e).points ((b+(1+η)*D)*s.width)) := by
  intro D
  let c := chart s.1.1
  obtain ⟨y,hy,rfl⟩ := hx
  let u := dropLast y
  let z := c.pose (resetFrameBasePoint u)
  have hu : u ∈ resetOctadicCube s.1.2.1 s.1.2.2 := by
    by_contra h
    have hz := infDist_zero_of_mem (show u ∈ (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ from h)
    change |y (Fin.last 2)| < b*infDist u (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ at hy
    rw [hz,mul_zero] at hy
    exact hy.not_ge (abs_nonneg _)
  have huPatch : u ∈ c.patch := by
    have h := (s.2.1.2 u hu).trans (min_le_left _ _)
    by_contra he
    rw [infDist_zero_of_mem he] at h
    exact (mul_pos hA (resetOctadicSide_pos _)).not_ge h
  have hzThin : z ∈ closedThinPyramid 0 1 η := hThin s.1.1 ⟨u,huPatch,rfl⟩
  have hDist : dist (c.pose y) z < b*s.width := by
    rw [c.pose.dist_eq, show resetFrameBasePoint u = resetFrameFoot y from
      resetFrameBasePoint_drop_eq_foot y, dist_comm y (resetFrameFoot y)]
    change dist (down y (y (Fin.last 2))) y < _
    rw [resetFrame_normal_dist]
    exact hy.trans_le (mul_le_mul_of_nonneg_left (resetOctadicCube_wall_le (by decide) y hu) hb.le)
  obtain ⟨k,hk⟩ : ∃ k, s.1.2.1 = k+1 := ⟨s.1.2.1-1, by omega⟩
  have hMax : ResetOctadicMaximal
      (resetOctadicClearance c.patchᶜ (sweepUnitBase 2) c.pose (IsometryEquiv.refl _))
        A minLevel (k+1) s.1.2.2 := hk ▸ s.2
  have hu' : u ∈ resetOctadicCube (k+1) s.1.2.2 := hk ▸ hu
  have hReject := hMax.clearance_lt_of_rejected_parent (show minLevel ≤ k by omega) hu'
  rw [← hk] at hReject
  change min (infDist u c.patchᶜ) (resetWall (sweepUnitBase 2) z) < D*s.width at hReject
  rcases min_lt_iff.mp hReject with hPatch | hWall
  · left
    obtain ⟨v,hv,hvd⟩ := exists_mem_frontier_infDist_compl_eq_dist huPatch
      (nonempty_compl.mp c.patch_compl_nonempty)
    have hFeet : dist z (c.pose (resetFrameBasePoint v)) = dist u v := by
      rw [c.pose.dist_eq]
      change dist (planeEmbed u) (planeEmbed v) = dist u v
      exact isometry_planeEmbed.dist_eq _ _
    have hNear : dist z (c.pose (resetFrameBasePoint v)) < D*s.width := by rwa [hFeet,← hvd]
    refine ⟨v,hv,(dist_triangle (c.pose y) z (c.pose (resetFrameBasePoint v))).trans_lt ?_⟩
    rw [add_mul]
    exact add_lt_add hDist hNear
  · exact Or.inr (initialTerminal_near_rim hη hzThin hWall hDist)

/-- The observation boundary of the thin physical root contributes only
its actual basal rim. -/
theorem initialRoot_thin_outside_aperture_subset_rim {η : ℝ} (hη : η < 1/4) :
    closedThinPyramid 0 1 η \ initialRootAperture ⊆ ⋃ e, (initialTerminalRimCut e).points := by
  intro z hz
  have hNot : ¬ ∀ i : Fin 2, pyramidHeight 0 z < (1/4)*pyramidWallGap 0 1 i z := hz.2
  obtain ⟨i,hi⟩ := not_forall.mp hNot
  have hGap := (hz.1 i).1
  have hThin := (hz.1 i).2
  have h0 : pyramidWallGap 0 1 i z = 0 := by
    by_contra hn
    exact (mul_lt_mul_of_pos_right hη (lt_of_le_of_ne hGap (Ne.symm hn))).not_ge
      ((le_of_not_gt hi).trans hThin)
  have hHeight : z (Fin.last 2) = 0 := by
    rw [h0,mul_zero] at hThin
    simpa only [pyramidHeight, PiLp.zero_apply, sub_zero, abs_nonpos_iff] using hThin
  have hAbs : |z i.castSucc| = 1/2 := by
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at h0
    linarith
  let e := decide (0 ≤ z i.castSucc)
  refine mem_iUnion.mpr ⟨(i,e),?_⟩
  change z ∈ pyramidWallEdge 0 1 i e
  rw [mem_pyramidWallEdge_iff]
  refine ⟨?_, by simpa using hHeight⟩
  by_cases h : 0 ≤ z i.castSucc
  · simpa [e,h,abs_of_nonneg h] using hAbs
  · have h' := (lt_of_not_ge h).le
    have hCoord : z i.castSucc = -(1/2) := by rw [abs_of_nonpos h'] at hAbs; linarith
    simpa [e,h] using hCoord

/-- For the whole signed cells of the actual initial root, every short
aperture lies within its own width times a fixed constant of a chart
seam or of the literal basal rim. -/
theorem initialTerminal_near_signedAtlas_cut
    {ι : Type*} [Finite ι] {T : ι → TerminalAffineTest 3} {F : Set (Ambient 3)}
    {chart : TerminalFacetIndex T F initialRootAperture → TiltedTerminalChart 2}
    {A b η : ℝ} {minLevel : ℕ}
    (hA : 0 < A) (hb : 0 < b) (hη : 0 ≤ η) (hηR : η < 1/4)
    (hSig : TerminalSignRealization T F) (hF : IsOpen F)
    (hChart : ∀ c, (chart c).physicalPatch =
      {z ∈ initialRootAperture | ∀ i, (T i).sign z = c.1 i})
    (hThin : ∀ c, (chart c).physicalPatch ⊆ closedThinPyramid 0 1 η)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)
    (hDeep : minLevel < s.1.2.1) {x : Ambient 3} (hx : x ∈ s.support b) :
    let D := 8*(A+Real.sqrt 2)
    ∃ e : TerminalSeamIndex T ⊕ (Fin 2 × Bool),
      x ∈ entryTube ((Sum.elim (terminalSeam T) initialTerminalRimCut) e).points
        ((b+(1+η)*D)*s.width) := by
  intro D
  rcases initialTerminal_near_patch_boundary_or_rim hA hb hη hThin s hDeep hx with hPatch | hRim
  · obtain ⟨v,hv,hDist⟩ := hPatch
    let y := (chart s.1.1).pose (resetFrameBasePoint v)
    have hBound : (b+D)*s.width ≤ (b+(1+η)*D)*s.width := by
      apply mul_le_mul_of_nonneg_right _ (resetOctadicSide_pos _).le
      dsimp [D]
      have hD : 0 ≤ 8*(A+Real.sqrt 2) := by positivity
      nlinarith [mul_nonneg hη hD]
    have hyDist : dist x y < (b+(1+η)*D)*s.width := hDist.trans_le hBound
    by_cases hy : y ∈ initialRootAperture
    · obtain ⟨i,hi⟩ := mem_iUnion.mp
        (terminalFacet_relativeBoundary_subset_seams hSig hF s.1.1 (chart s.1.1)
          (hChart s.1.1) hv hy)
      exact ⟨.inl i,(infDist_le_dist_of_mem hi).trans_lt hyDist⟩
    · have hCl : y ∈ closure (chart s.1.1).physicalPatch :=
        image_closure_subset_closure_image
          ((chart s.1.1).pose.continuous.comp isometry_planeEmbed.continuous)
          ⟨v,frontier_subset_closure hv,rfl⟩
      have hyThin := closure_minimal (hThin s.1.1) (isClosed_closedThinPyramid 0 1 η) hCl
      obtain ⟨e,he⟩ := mem_iUnion.mp (initialRoot_thin_outside_aperture_subset_rim hηR ⟨hyThin,hy⟩)
      exact ⟨.inr e,(infDist_le_dist_of_mem he).trans_lt hyDist⟩
  · obtain ⟨e,he⟩ := hRim
    exact ⟨.inr e,he⟩

private theorem initialRootAperture_eq_unitReset :
    initialRootAperture = resetDoublePyramid (sweepUnitBase 2) (1/4) := by
  ext z
  rw [sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/4)]
  simp [rootDoublePyramid, pyramidHeight, pyramidWallGap]

/-- The normalized measure on the literal observation pyramid is carried
by the physical first-generation supports of the tilted atlas. -/
theorem InitialMarkedRepeat.ae_firstSupport_of_tiltedCharts
    {C J : Type*} [Countable C] [Countable J] {chart : C → TiltedTerminalChart 2}
    (seam : J → TerminalAffineCut 3) {A b η r K M τ : ℝ} {minLevel : ℕ}
    {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit
      (TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)}
    (P : InitialMarkedRepeat F G b η r)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hF : IsOpen F)
    (hShape : OutwardPhaseModels 2 K M τ (G.fluid ()))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hMarking : frontier F ∩ initialRootAperture ⊆
      (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points))
    (hSite : ∀ s, G.siteWidth () [s] = s.width ∧ G.placedWordPose () [s] = s.centeredPose)
    (hThin : ∀ s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel,
      ThinOutwardResetChart F (G.fluid ()) (s.support b) b η) :
    ∀ᵐ x ∂normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture,
      ∃ s, x ∈ G.placedWordPose () [s] ''
        resetDoublePyramid (G.siteWidth () [s] • sweepUnitBase 2) b := by
  let S := TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel
  let μ := planarEntranceMeasure (G.open_fluid ())
  have hRoot : (IsometryEquiv.refl (Ambient 3)) ''
      resetDoublePyramid (sweepUnitBase 2) (1/4) = initialRootAperture := by
    change id '' resetDoublePyramid (sweepUnitBase 2) (1/4) = initialRootAperture
    rw [image_id, initialRootAperture_eq_unitReset]
  have hEq (s : S) : P.layout.support [s] = s.support b := by
    rw [P.support_eq, (hSite s).1, (hSite s).2]
    exact resetOctadicCentered_pyramid_image _ _ _ _
  have hChanged : G.fluid () \ F ⊆ ⋃ s : S, s.support b := by
    simpa only [hEq] using P.extra_subset_supports
  have hNull : μ ((frontier (G.fluid ()) ∩ initialRootAperture) \
      (⋃ s : S, s.support b)) = 0 := by
    rw [← hRoot]
    exact planarEntranceMeasure_tiltedTerminal_uncovered_eq_zero (chart := chart) seam minLevel
      hA hη hηb hF (G.open_fluid ()) P.frozen_subset_fluid hShape hK hM hτ hτK
      (hRoot.symm ▸ hMarking) hChanged hThin
  have hNullAE : ∀ᵐ x ∂μ, x ∉ (frontier (G.fluid ()) ∩ initialRootAperture) \
      (⋃ s : S, s.support b) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hNull
  obtain ⟨floor,hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid ()) hShape.upper hFloor
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' (isOpen_rootDoublePyramid _ _ _).measurableSet).mpr
  filter_upwards [hFront,hNullAE] with x hx hNot hxRoot
  have h : x ∈ ⋃ s : S, s.support b := by
    by_contra hxNo
    exact hNot ⟨⟨hx,hxRoot⟩,hxNo⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp h
  refine ⟨s,?_⟩
  rwa [← P.support_eq s, hEq s]

/-- The literal normalized initial entrance is the root law of its
physical address, with all cylinder masses and actual first-letter
supports. The marked hierarchy supplies the local flat agreements. -/
theorem InitialMarkedRepeat.exists_rootAddress_of_tiltedCharts
    {C J : Type*} [Countable C] [Countable J] {chart : C → TiltedTerminalChart 2}
    (seam : J → TerminalAffineCut 3) {A b η r K M τ : ℝ} {minLevel : ℕ}
    {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit
      (TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel)}
    (P : InitialMarkedRepeat F G b η r) (H : InitialMarkedHierarchy G b η)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hb : b ≤ 1/4) (hF : IsOpen F)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels 2 K M τ (G.fluid ()))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hMarking : frontier F ∩ initialRootAperture ⊆
      (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points))
    (hSite : ∀ s, G.siteWidth () [s] = s.width ∧ G.placedWordPose () [s] = s.centeredPose) :
    let S := TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel
    let R := resetDoublePyramid (sweepUnitBase 2) b
    let μ := normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture
    ∀ [MeasurableSpace S] [MeasurableSingletonClass S],
    ∃ (root : ProbabilityMeasure (ℕ → S)) (encode : Ambient 3 → ℕ → S),
      MeasurePreserving encode μ (root : Measure (ℕ → S)) ∧
      (∀ m (w : Fin m → S), (root : Measure (ℕ → S)) (addressCylinder w) =
        μ (G.wordBoundaryCell () R (List.ofFn w))) ∧
      ∀ᵐ x ∂μ, x ∈ G.placedWordPose () [encode x 0] ''
        resetDoublePyramid (G.siteWidth () [encode x 0] • sweepUnitBase 2) b := by
  intro S R μ _ _
  let ν := planarEntranceMeasure (G.open_fluid ())
  have hb₀ : 0 < b := by linarith
  have hηB : η < 1/4 := by linarith
  have hηb' : η < b := by linarith
  have hR_eq : R = rootDoublePyramid 0 1 b := by
    ext z
    change z ∈ resetDoublePyramid (sweepUnitBase 2) b ↔ _
    rw [sweepUnitPyramid_mem_iff (by decide : 0 < 2) hb₀]
    simp [rootDoublePyramid, pyramidHeight, pyramidWallGap]
  have hRB : R ⊆ initialRootAperture := by
    rw [hR_eq]
    intro z hz i
    have ht := hz i
    exact ht.trans_le (mul_le_mul_of_nonneg_right hb
      (pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) hb₀.le).le)
  have hTrim : ν ((frontier (G.fluid ()) ∩ initialRootAperture) \ R) = 0 := by
    apply measure_mono_null (t := ∅) _ (measure_empty (μ := ν))
    intro z hz
    exact (hz.2 (by
      rw [hR_eq]
      rcases P.frontier_carrier hη.le hηb' hGen hz.1.1 with h | h
      · exact h
      · intro i
        have ht := hz.1.2 i
        have hGap : 0 < pyramidWallGap (0 : Ambient 3) 1 i z :=
          pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) (by norm_num)
        change pyramidHeight (0 : Ambient 3) z < b * pyramidWallGap 0 1 i z
        change z (Fin.last 2) = 0 at h
        simpa only [pyramidHeight, PiLp.zero_apply, sub_zero, h, abs_zero] using mul_pos hb₀ hGap)).elim
  obtain ⟨q,c,hq,_,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass
    hK hM hτ hτK hη.le hηB (0 : Ambient 3) (show (0:ℝ) < 1 by norm_num)
  have hMass' := hMass (G.open_fluid ()) hShape (P.fluid_floor hη.le hGen)
  have hPos : 0 < ν initialRootAperture := (ENNReal.coe_pos.mpr hq).trans_le hMass'.1
  have hFin : ν initialRootAperture < ∞ := hMass'.2.1.trans_lt ENNReal.coe_lt_top
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid ()) hShape.upper (P.fluid_floor hη.le hGen)
  have hPhysical (s : S) :
      G.placedWordPose () [s] '' resetDoublePyramid (G.siteWidth () [s] • sweepUnitBase 2) b =
        s.support b := by
    rw [(hSite s).1,(hSite s).2]
    exact resetOctadicCentered_pyramid_image _ _ _ _
  have hMap (w : List S) :
      (G.placedWord () H.ratio_pos w : Ambient 3 → Ambient 3) = G.wordMap () w := by
    funext z
    simp only [ResetMotion.placedWord, ResetMotion.wordSimilarity_apply]
  have hPlacement' (s : S) : G.wordMap () [s] '' R =
      G.placedWordPose () [s] '' resetDoublePyramid (G.siteWidth () [s] • sweepUnitBase 2) b := by
    rw [← hMap [s]]
    exact G.placedWord_unitSupport_eq () H.ratio_pos [s] b
  have hChild (s : S) (_ : 0 < G.ratio () s) : G.wordMap () [s] '' R ⊆ R := by
    rw [← hMap [s]]
    exact H.first_inside s
  have hSiblings (s t : S) (hst : s ≠ t) (_ : 0 < G.ratio () s) (_ : 0 < G.ratio () t) :
      Disjoint (G.wordMap () [s] '' R) (G.wordMap () [t] '' R) := by
    have hh := H.hierarchy.disjoint [s] [t]
      (by simpa using hst)
      (by simpa using hst.symm)
    rw [H.support_eq] at hh
    simpa only [ResetMotion.placedSupport, hMap [s], hMap [t]] using hh
  have hFlat (s : S) (_ : 0 < G.ratio () s) (x : Ambient 3) (hx : x ∈ R) :
      G.wordMap () [s] x ∈ G.base ∪ G.piece () [] ↔ x ∈ G.base := by
    rw [← hMap [s]]
    exact H.first_flat s x hx
  have hCharts (s : S) : ThinOutwardResetChart F (G.fluid ()) (s.support b) b η :=
    hPhysical s ▸ H.firstChart P.frozen_eq s
  have hChanged : G.fluid () \ F ⊆ ⋃ s : S, s.support b := by
    simpa only [P.support_eq,hPhysical] using P.extra_subset_supports
  have hOpenR := isOpen_resetDoublePyramid (sweepUnitBase 2) b
  have hCover (m : ℕ) : ∀ᵐ z ∂ν.restrict R, ∃ w : Fin m → S,
      z ∈ G.wordBoundaryCell () R (List.ofFn w) := by
    apply G.ae_wordBoundaryCell_of_affine_root_omissions () hOpenR H.root_piece
      hChild hSiblings hFlat hShape hK hM hτ hτK (tiltedTerminalCutAt chart seam) _ m
    rw [← tiltedTerminalCuts_eq_iUnion]
    intro z hz
    apply tiltedTerminal_uncovered_subset_cuts seam minLevel (by decide : 0 < 2) hA hη hηb
      hF (G.open_fluid ()) P.frozen_subset_fluid (P := sweepUnitBase 2)
      (parent := IsometryEquiv.refl _) ?_ hChanged hCharts
    · refine ⟨?_,?_⟩
      · have h : z ∈ frontier (G.fluid ()) ∩ R := by
          simpa only [ResetMotion.wordBoundaryCell, ResetMotion.wordAperture_nil] using hz.1
        exact ⟨h.1, z, h.2, rfl⟩
      · intro h
        obtain ⟨s,hs⟩ := mem_iUnion.mp h
        apply hz.2
        refine mem_iUnion.mpr ⟨s,hz.1.1,?_⟩
        change z ∈ G.wordAperture () R [s]
        rw [G.wordAperture_eq_image () R [s] (G.positive_word_width () H.ratio_pos [s])]
        change z ∈ G.placedWord () H.ratio_pos [s] '' R
        rw [hMap [s],hPlacement' s,hPhysical s]
        exact hs
    · rintro z ⟨hz,z',hz',rfl⟩
      exact hMarking ⟨hz,hRB hz'⟩
  have : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure ν _ hPos hFin
  have hFirst := P.ae_firstSupport_of_tiltedCharts seam hA hη hηb hF hShape hK hM hτ hτK
    hMarking hSite hCharts
  obtain ⟨_,a₀,_⟩ := hFirst.exists
  have hDiameter (x : Ambient 3) (hx : x ∈ R) (y : Ambient 3) (hy : y ∈ R) : dist x y ≤ 10 := by
    have h₁ : dist x 0 < 5 := initialRootAperture_bounded (hRB hx)
    have h₂ : dist y 0 < 5 := initialRootAperture_bounded (hRB hy)
    have h := dist_triangle x 0 y
    rw [dist_comm 0 y] at h
    linarith
  obtain ⟨root,enc,hEnc,hCyl,hSupport⟩ :=
    G.exists_normalizedRootAddress_of_apertureCoverage () a₀ hOpenR (by norm_num : (0:ℝ) ≤ 10)
      hDiameter hChild hSiblings (fun _ => True)
      (fun s => G.placedWordPose () [s] ''
        resetDoublePyramid (G.siteWidth () [s] • sweepUnitBase 2) b)
      (fun _ _ => trivial) (fun s _ => hPlacement' s) hRB hFront hTrim hPos hFin hCover
  exact ⟨root,enc,hEnc,hCyl,hSupport.mono (fun _ h => h.2)⟩

end

end ABG5.HighSeedReference
