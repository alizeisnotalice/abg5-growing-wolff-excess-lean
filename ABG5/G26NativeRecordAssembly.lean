module

public import ABG5.G26NativeCutAtlas
public import ABG5.G26SaturatedNativeReferences
public import ABG5.G26SaturatedShortSite

/-! Assemble the coherent terminal recording of the actual G26 code. -/

@[expose] public section

namespace ABG5

open Filter Harmonic HighSeedReference MeasureTheory Metric Set

noncomputable section

namespace G26NativeCutAtlas

/-- A genuine nonflat point falls in a literal coarse cut or near an
actual cap tip at the coarser of the two tested scales. -/
def EarlyOrTip {k : ℕ} {l : ℝ} (T : G26NativeCutAtlas k l)
    (tip : Bool → TerminalAffineCut (k+1+3))
    (radiusFactor tipFactor : ℝ) (m j : ℕ) (z : Space (k+1)) : Prop :=
  (∃ e ≤ m+j/2, ∃ i : T.Index m e, z ∈ (T.cut m e i).points ∧
    dist z (T.center m e i) ≤ radiusFactor*terminalBlockSide l e) ∨
  ∃ i : Bool, infDist z (tip i).points ≤ tipFactor*terminalBlockSide l (j/2)

end G26NativeCutAtlas

private theorem world_rim_eq_image {d : ℕ} (o : Ambient (d+1)) (i : Fin d) (a : Bool) :
    (IsometryEquiv.addLeft o) '' pyramidWallEdge 0 1 i a = pyramidWallEdge o 1 i a := by
  let e := IsometryEquiv.addLeft o
  ext z
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image]
  change y-pyramidWallOrigin 0 1 i a ∈ pyramidWallDirection i ↔
    o+y-pyramidWallOrigin o 1 i a ∈ pyramidWallDirection i
  rw [show o+y-pyramidWallOrigin o 1 i a = y-pyramidWallOrigin 0 1 i a from by
    simp only [pyramidWallOrigin, zero_add]
    abel]

private theorem unit_recording_root_bound {d : ℕ} (hd : 0 < d) :
    rootDoublePyramid (0 : Ambient (d+1)) 1 1 ⊆ ball 0 ((d+2:ℝ)*2) := by
  refine (show rootDoublePyramid 0 1 1 ⊆ closedThinPyramid (0 : Ambient (d+1)) 1 1 from ?_).trans ?_
  · intro x hx i
    exact ⟨(lt_of_le_of_lt (abs_nonneg _) (hx i)).le.trans_eq (one_mul _), (hx i).le⟩
  · simpa only [one_add_one_eq_two, mul_one] using
      closedThinPyramid_subset_ball (o := (0 : Ambient (d+1))) hd one_pos zero_le_one

section

variable {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
  {old : G26LiteralReferenceData k η₀ cap₀ p₀} {hOldThin : η₀ ≤ 1/8}
  (R : G26SuccessorNativeRequest old hOldThin)

local notation "pitch" => g26OctadicPitch R.q
local notation "eWorld" => IsometryEquiv.addLeft (attenuationUnitCenter (k+3))
local notation "swap" => capVerticalSwap (k+2)
local notation "obs" => g26SweptObservation (k+1) 1

abbrev G26SuccessorNativeRequest.witnessedDomain (m : ℕ) : Set (Space (k+1)) :=
  (R.frozen m).withG26Witness pitch (R.w/4)

abbrev G26SuccessorNativeRequest.rootWorldPhase (m : ℕ) : Set (Space (k+1)) :=
  upperHalfSpace (k+3) ∪ g26WorldCap (R.witnessedDomain m) R.B

set_option maxHeartbeats 2700000 in
/-- Select the saturated charts once, then put the supplied geometric cut
records on the very same first letters and planar flux. -/
theorem G26SuccessorNativeRequest.records_of_nativeCutAtlas
    (T : G26NativeCutAtlas k pitch) (tip : Bool → TerminalAffineCut (k+1+3)) {r₀ cTip : ℝ}
    (hr₀ : 0 ≤ r₀) (hTip : 0 ≤ cTip)
    (hNonflat : ∀ m j z, z ∈ frontier (R.rootWorldPhase m) → z ∈ terminalRootObservation (k+2) R.η →
      ¬ HasFlatGerm (R.rootWorldPhase m) z → T.EarlyOrTip tip r₀ cTip m j ((eWorld).symm z)) :
    Nonempty (G26RecordedNativeFamily k R.frozen pitch (R.w/4) R.B R.η R.A R.K R.M R.τ R.q) := by
  have hη : 0 < R.η := R.B_pos.trans R.B_lt_eta
  have hη₁ : R.η < 1 := by linarith [R.eta_le_eighth]
  have hη₂ : 2*R.η < 1 := by linarith [R.eta_le_eighth]
  have hK : 1 ≤ R.K := by linarith [R.K_ge_three]
  have hτ : 0 ≤ R.τ := by rw [R.τ_eq]; positivity
  let p : ℕ → Space (k+1) := fun _ ↦ horizontalLayer 1 0
  have hp (m : ℕ) : p m ∈ upperHalfSpace (k+3) := by
    change 0 < (horizontalLayer 1 (0 : Ambient (k+3))) (Fin.last (k+3))
    simp [horizontalLayer]
  have hWorldOpen (m : ℕ) : IsOpen (R.rootWorldPhase m) := by
    change IsOpen (upperHalfSpace (k+3) ∪ g26WorldCap (R.witnessedDomain m) R.B)
    rw [← g26WorldCap_phase_eq, (R.witnessed_geometry m).2.1]
    exact (eWorld).toHomeomorph.isOpenMap _ (R.witnessed_geometry m).1
  obtain ⟨Faces,chart,native,hSign,hInside,hSaturated⟩ := exists_g26_saturated_native_references
    R.frozen R.q_pos R.B_pos R.A_pos R.B_lt_eta hη₂ R.aperture_fit R.disk_fit R.central_fit
    R.K_ge_three R.M_eq.ge hτ R.τ_eq.le R.reset_small R.phase_small p hp
    (fun m ↦ (R.witnessed_geometry m).2.2.1) (fun m ↦ (R.witnessed_geometry m).2.2.2.2)
  obtain ⟨L,hL,hShort⟩ := g26_saturated_shortSupport_near_nonflat_or_rootWall
    (n := k+2) R.B_pos.le R.B_lt_eta one_pos R.A_pos
  let U := T.join (G26NativeCutAtlas.rootWall k pitch)
  have hl : 0 < pitch := resetOctadicSide_pos _
  let baseRadius : ℝ := ((k+3:ℕ)+2:ℝ)*2
  have hbPos : 0 < baseRadius := by dsimp [baseRadius]; positivity
  let radius := max (r₀+L) (baseRadius/pitch)+1
  have hRadius : 0 < radius := by dsimp [radius]; linarith [le_max_left (r₀+L) (baseRadius/pitch)]
  have hWallBall : baseRadius < radius*pitch := by
    have h : baseRadius/pitch < radius := by dsimp [radius]; linarith [le_max_right (r₀+L) (baseRadius/pitch)]
    exact (div_lt_iff₀ hl).mp h
  have hOldBall : r₀+L < radius := by dsimp [radius]; linarith [le_max_left (r₀+L) (baseRadius/pitch)]
  let rootRadius := baseRadius+|U.centerBound|+2*(radius*pitch)+1
  have hRoot : 0 < rootRadius := by dsimp [rootRadius]; positivity
  have hBaseRoot : baseRadius ≤ rootRadius := by
    dsimp [rootRadius]
    linarith [abs_nonneg U.centerBound, mul_pos hRadius hl]
  obtain ⟨Q,hOverlap⟩ := U.overlap radius hRadius
  obtain ⟨N,hN,hMassFirst⟩ := G26LiteralChartReferenceData.native_recording_mass_and_first native
    hK R.M_eq.ge hτ R.τ_eq.le hη hη₁ hRoot
  have hEnclosed (m e : ℕ) (i : U.Index m e) :
      ball (U.center m e i) (2*(radius*terminalBlockSide pitch e)) ⊆ ball 0 (2*rootRadius) := by
    intro y hy
    have hSide := terminalBlockSide_antitone_of_nonneg hl.le (show 0 ≤ e from Nat.zero_le e)
    rw [show terminalBlockSide pitch 0 = pitch from by simp [terminalBlockSide,resetOctadicSide]] at hSide
    have hPart : dist y (U.center m e i) < 2*(radius*pitch) :=
      (mem_ball.mp hy).trans_le (by gcongr)
    have hC : dist (U.center m e i) 0 ≤ |U.centerBound| := by
      rw [dist_zero_right]
      exact (U.norm_center_le m e i).trans (le_abs_self _)
    exact mem_ball.mpr ((dist_triangle y (U.center m e i) 0).trans_lt (by
      dsimp [rootRadius]
      linarith [mul_pos hRadius hl,abs_nonneg U.centerBound]))
  refine ⟨{ Faces := Faces, chart := chart, pole := p, native := native, records := ?_ }⟩
  intro Ce ae S hCode hAge
  refine ⟨{
    rootCenter := 0
    rootRadius := rootRadius
    rootRadius_pos := hRoot
    radiusFactor := radius
    radiusFactor_pos := hRadius
    cutFactor := L
    cutFactor_pos := hL
    tipFactor := cTip+L
    tipFactor_pos := by positivity
    massRatio := N
    massRatio_nonneg := hN
    mass_bound := fun m ↦ (hMassFirst m).1
    overlap := Q
    Index := U.Index
    finiteIndex := U.finite
    center := U.center
    direction := fun m e i ↦ (U.cut m e i).direction
    anchor := fun m e i ↦ (U.cut m e i).anchor
    codim := fun m e i ↦ (U.cut m e i).codim
    enclosed := ?_
    overlap_bound := ?_
    tip := tip
    cover := ?_ }⟩
  · simpa only [← g26OctadicPitch_eq_inv_pow] using hEnclosed
  · simpa only [← g26OctadicPitch_eq_inv_pow] using hOverlap
  · intro m j
    filter_upwards [(hMassFirst m).2] with x hx hTail
    have hxObs : x ∈ swap ⁻¹' obs := hTail.1
    have hxRoot : x ∈ rootDoublePyramid (0 : Space (k+1)) 1 1 := by
      change swap (swap x) ∈ rootDoublePyramid 0 1 1 at hxObs
      rwa [capVerticalSwap_involutive] at hxObs
    have hxBound := unit_recording_root_bound (d := k+3) (by omega) hxRoot
    have hxRootBall : x ∈ ball 0 rootRadius := ball_subset_ball hBaseRoot hxBound
    let i := (native m).data.fullActiveCode x 0
    let s := (native m).terminalFullEquiv.symm i
    have hCodeEq : S.code m (swap x) 0 = i := by
      rw [hCode m]
      change (native m).data.fullActiveCode (swap (swap x)) 0 = i
      rw [capVerticalSwap_involutive]
    have hMin : R.q+m ≤ s.1.2.1 := s.2.1.1
    have hSmall : s.width < resetOctadicSide (R.q+m+j) := by
      have ht := hTail.2
      change terminalBlockSide (((8:ℝ)^R.q)⁻¹) (m+S.age m (S.code m (swap x) 0)) <
        terminalBlockSide (((8:ℝ)^R.q)⁻¹) (m+j) at ht
      rw [hCodeEq, hAge m i, ← g26OctadicPitch_eq_inv_pow, terminalBlockSide_octadicPitch,
        terminalBlockSide_octadicPitch] at ht
      change resetOctadicSide (R.q+(m+(s.1.2.1-(R.q+m)))) < resetOctadicSide (R.q+(m+j)) at ht
      rw [show R.q+(m+(s.1.2.1-(R.q+m))) = s.1.2.1 by omega] at ht
      change resetOctadicSide s.1.2.1 < _
      simpa only [Nat.add_assoc] using ht
    have hWorldMem : eWorld x ∈ closure (s.support 1) := by
      obtain ⟨y,hy,hxy⟩ := hx hxObs
      apply subset_closure
      refine ⟨y,hy,?_⟩
      have he := congrArg eWorld hxy
      change eWorld ((eWorld).symm ((chart m s.1.1).pose y)) = eWorld x at he
      simpa only [(eWorld).apply_symm_apply] using he
    have hNear := hShort (R.witnessedDomain m) (R.q+m) (hWorldOpen m) (hSign m) (hSaturated m) (hInside m)
      s j hSmall (eWorld x) hWorldMem
    rw [← g26OctadicPitch_eq_inv_pow]
    rcases hNear with ⟨z,hz,hzRoot,hzNF,hxz⟩ | ⟨a,b,hWall⟩
    · let zc := (eWorld).symm z
      have hdist : dist x zc < L*terminalBlockSide pitch (m+j) := by
        rw [← (eWorld).dist_eq, (eWorld).apply_symm_apply, terminalBlockSide_octadicPitch]
        simpa only [Nat.add_assoc] using hxz
      rcases hNonflat m j z hz hzRoot hzNF with ⟨e,he,i,hiCut,hiBall⟩ | ⟨a,ha⟩
      · apply Or.inl
        refine mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
          mem_iUnion.mpr ⟨Sum.inl i,?_⟩⟩⟩
        have hSide := terminalBlockSide_antitone_of_nonneg hl.le (show e ≤ m+j by omega)
        have hSidePos := terminalBlockSide_pos hl e
        refine ⟨(infDist_le_dist_of_mem hiCut).trans_lt hdist,mem_ball.mpr ?_⟩
        calc
          dist x (T.center m e i) ≤ dist x zc + dist zc (T.center m e i) := dist_triangle _ _ _
          _ ≤ L*terminalBlockSide pitch e + r₀*terminalBlockSide pitch e :=
            add_le_add (hdist.le.trans (mul_le_mul_of_nonneg_left hSide hL.le)) hiBall
          _ < radius*terminalBlockSide pitch e := by
            rw [← add_mul]
            exact mul_lt_mul_of_pos_right (by simpa only [add_comm] using hOldBall) hSidePos
      · apply Or.inr
        refine mem_iUnion.mpr ⟨a,?_,hxRootBall⟩
        have hSide := terminalBlockSide_antitone_of_nonneg hl.le (show j/2 ≤ m+j by omega)
        change infDist x (tip a).points < _
        have hMove := hdist.trans_le (mul_le_mul_of_nonneg_left hSide hL.le)
        have hTriangle := infDist_le_infDist_add_dist (x := x) (y := zc) (s := (tip a).points)
        rw [add_mul]
        linarith
    · apply Or.inl
      refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
        mem_iUnion.mpr ⟨Sum.inr (a,b),?_,?_⟩⟩⟩
      · change infDist x (pyramidWallEdge 0 1 a b) < _
        have hEq := infDist_image (x := x) (t := pyramidWallEdge 0 1 a b) (eWorld).isometry
        rw [world_rim_eq_image] at hEq
        rw [← hEq, terminalBlockSide_octadicPitch]
        change infDist (eWorld x) (pyramidWallEdge (attenuationUnitCenter (k+3)) 1 a b) <
          L*resetOctadicSide (R.q+m+j) at hWall
        simpa only [Nat.add_assoc] using hWall
      · change dist x 0 < radius*terminalBlockSide pitch 0
        simp only [terminalBlockSide,resetOctadicSide,pow_zero,mul_one]
        exact (mem_ball.mp hxBound).trans hWallBall

end

end

end ABG5
