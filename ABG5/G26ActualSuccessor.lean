module

public import ABG5.G26RecordedNativeFamily
public import ABG5.OctadicFrozenLayout

/-! Actual successor selection from the native records of the literal G26 array. -/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

local notation "full" => (⟨1, by simp⟩ : Icc (0 : ℝ) 1)

variable {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}

local notation "baseDim" => (k+2 : ℕ)
local notation "oldScale" => ((((k+2 : ℕ) : ℝ)+2)*(η₀+1))

/-- The literal microcell array with identity orientations and the selected pitch. -/
abbrev g26SuccessorFrozenArray (old : G26LiteralReferenceData k η₀ cap₀ p₀)
    (hOldThin : η₀ ≤ 1/8) (W w : ℝ) (q : ℕ) (hW : 1 ≤ W) :
    ℕ → FrozenCapArray baseDim (g26CellIndices baseDim (g26OctadicPitch q) (w/4))
      (1/old.sweep_constant) (oldScale/W) :=
  fun m ↦ g26FrozenMicrocellArray old.motion full old.sweep
    (by linarith [old.sweep_constant_ge]) old.thin_positive.le hOldThin (by omega)
    m (resetOctadicSide_pos q) (w/4) (zero_lt_one.trans_le hW)
    (fun _ ↦ Equiv.refl _) (fun _ _ ↦ false)

/-- The fixed geometry supplied to the constructor of the actual native
records. The parameter choices and the array in this request are determined
before invoking that constructor. -/
structure G26SuccessorNativeRequest (old : G26LiteralReferenceData k η₀ cap₀ p₀)
    (hOldThin : η₀ ≤ 1/8) where
  W : ℝ
  w : ℝ
  q : ℕ
  W_ge_one : 1 ≤ W
  W_ge_eight_sevenths : 8/7 ≤ W
  w_pos : 0 < w
  w_lt_half : w < 1/2
  q_pos : 0 < q
  pitch_le_collar : g26OctadicPitch q ≤ w/4
  ramp_le_half_collar : W*g26OctadicPitch q ≤ w/2
  K : ℝ
  M : ℝ
  τ : ℝ
  η : ℝ
  B : ℝ
  A : ℝ
  K_ge_three : 3 ≤ K
  M_eq : M = (K+3)*(32*K)
  τ_eq : τ = 1/(16*K^2)
  B_pos : 0 < B
  B_lt_eta : B < η
  eta_le_eighth : η ≤ 1/8
  A_pos : 0 < A
  pitch_fits : g26OctadicPitch q*oldScale < B*(w/4)
  reset_small : 2*(4*η*(1+1)/(1-η)) ≤ 1
  phase_small : (4*η*(1+1)/(1-η))*(2*M) ≤ τ
  central_fit : 1 ≤ ((η-B)/(1+η))*A
  disk_fit : (1+2*K)*(2*1) ≤ A
  aperture_fit : 1 ≤ η*A
  witnessed_geometry : ∀ m,
    let F := g26SuccessorFrozenArray old hOldThin W w q W_ge_one m
    let D := F.withG26Witness (g26OctadicPitch q) (w/4)
    let cap := g26CenteredCap D B
    IsOpen D ∧ upperHalfSpace (k+3) ∪ cap = D ∧
      UniformPhaseModel (upperHalfSpace (k+3) ∪ cap) K ∧
      FiniteAffineSet cap ∧ FiniteAffineSet (upperHalfSpace (k+3) ∪ g26WorldCap D B)

namespace G26SuccessorNativeRequest

variable {old : G26LiteralReferenceData k η₀ cap₀ p₀} {hOldThin : η₀ ≤ 1/8}

/-- The request's physical domains are the same literal frozen array. -/
abbrev frozen (R : G26SuccessorNativeRequest old hOldThin) :=
  g26SuccessorFrozenArray old hOldThin R.W R.w R.q R.W_ge_one

/-- The middle branch has at least a pitch of physical transverse length. -/
theorem middle_length (R : G26SuccessorNativeRequest old hOldThin) (m : ℕ) :
    g26OctadicPitch R.q ≤ ((R.frozen m).hi-(R.frozen m).width) -
      ((R.frozen m).lo+(R.frozen m).width) := by
  change _ ≤ ((1/2-R.w/4)-R.W*g26OctadicPitch R.q) -
    ((-(1/2)+R.w/4)+R.W*g26OctadicPitch R.q)
  linarith [R.w_lt_half, R.pitch_le_collar, R.ramp_le_half_collar]

/-- At the selected pitch the literal witness fits in the unit observation collar. -/
theorem witness_pitch_lt_collar (R : G26SuccessorNativeRequest old hOldThin) :
    g26OctadicPitch R.q < R.w/4 := by
  have hN : 1 ≤ ((k+2:ℕ):ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) (k+2)]
  have hScale : 1 ≤ oldScale :=
    one_le_mul_of_one_le_of_one_le hN (by linarith [old.thin_positive])
  have hB₁ : R.B ≤ 1 := by linarith [R.B_lt_eta,R.eta_le_eighth]
  calc
    g26OctadicPitch R.q ≤ g26OctadicPitch R.q*oldScale :=
      le_mul_of_one_le_right (resetOctadicSide_pos R.q).le hScale
    _ < R.B*(R.w/4) := R.pitch_fits
    _ ≤ R.w/4 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hB₁ (div_nonneg R.w_pos.le (by norm_num : (0:ℝ) ≤ 4))

/-- The literal witness panels stay separated from the beginning of the sweep. -/
theorem witness_separated (R : G26SuccessorNativeRequest old hOldThin) (m : ℕ) :
    g26WitnessCenter baseDim (R.w/4) (Fin.last baseDim)+3*(g26OctadicPitch R.q/16) ≤
      (R.frozen m).lo :=
  (g26WitnessCenter_clearance baseDim (resetOctadicSide_pos R.q) R.pitch_le_collar
    (by linarith [R.w_lt_half])).1

end G26SuccessorNativeRequest

/-- The sole remaining geometric constructor, for the selected literal array. -/
abbrev G26NativeRecordConstructor (old : G26LiteralReferenceData k η₀ cap₀ p₀)
    (hOldThin : η₀ ≤ 1/8) : Prop :=
  ∀ R : G26SuccessorNativeRequest old hOldThin,
    Nonempty (G26RecordedNativeFamily k R.frozen (g26OctadicPitch R.q) (R.w/4)
      R.B R.η R.A R.K R.M R.τ R.q)

private theorem g26_rootPhase_subset_full
    {j : ℕ} {η : ℝ} {cap : Set (Space j)} {p : Space j}
    {Faces : Type} {charts : Faces → TiltedTerminalChart (j+2)} {A b K M τ : ℝ} {q : ℕ}
    (r : G26LiteralChartReferenceData j η cap p charts A b q K M τ) :
    upperHalfSpace (j+2) ∪ cap ⊆ r.data.motion.fluid full := by
  intro z hz
  rcases hz with hz | hz
  · exact (r.phase full).upper hz
  · have hPiece : z ∈ r.data.motion.piece full [] := by
      rw [r.data.motion.mem_piece_iff]
      refine ⟨?_,z,?_,?_⟩
      · rw [ResetMotion.physicalWidth, ResetMotion.siteWidth_nil, one_mul, r.full_amplitude_eq]
        norm_num
      · rwa [r.data.prototype_eq]
      · rw [r.full_amplitude_eq, one_smul]
        rfl
    rw [r.data.motion.fluid_eq_motionDomain]
    exact Or.inr (mem_iUnion.mpr ⟨[], hPiece⟩)

set_option maxHeartbeats 2800000 in
/-- Every positive old score has a positive actual successor with any
prescribed loss once the selected native family supplies its terminal records. -/
theorem exists_g26_actual_successor_family_of_native_records
    (old : G26LiteralReferenceData k η₀ cap₀ p₀) (hOldThin : η₀ ≤ 1/8)
    (hOldAffine : FiniteAffineSet cap₀) (hOldPos : 0 < old.reference.score 1)
    (build : G26NativeRecordConstructor old hOldThin)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : G26SuccessorNativeRequest old hOldThin,
      ∃ N : G26RecordedNativeFamily k R.frozen (g26OctadicPitch R.q) (R.w/4)
        R.B R.η R.A R.K R.M R.τ R.q,
      ∀ᶠ m : ℕ in atTop, 0 < (N.native m).data.reference.score 1 ∧
        old.reference.score 1 - ε < (N.native m).data.reference.score 1 ∧
        FiniteAffineSet (N.native m).data.motion.base ∧
        FiniteAffineSet (N.native m).data.motion.prototype := by
  let Kold := old.sweep_constant
  let Kf := 8*(80*Kold^2)^3
  let Mf := (Kf+3)*(32*Kf)
  let τf := 1/(16*Kf^2)
  let H : ℝ := oldScale
  let P := old.sweep
  have hn : 0 < baseDim := by omega
  have hKold : 3 ≤ Kold := old.sweep_constant_ge
  have hKold₀ : 0 < Kold := by linarith
  have hKold₁ : 1 ≤ Kold := by linarith
  have hη₀ := old.thin_positive.le
  have hKf : 1 ≤ Kf := by
    have h80 : 1 ≤ 80*Kold^2 := by nlinarith
    have hpow : 1 ≤ (80*Kold^2)^3 := one_le_pow₀ h80
    dsimp [Kf]
    linarith
  have hτf : 0 ≤ τf := by dsimp [τf]; positivity
  have hN₁ : 1 ≤ ((k+2:ℕ):ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) (k+2)]
  have hH₁ : 1 ≤ H := one_le_mul_of_one_le_of_one_le hN₁ (by linarith)
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  let p := (horizontalTranslate (centeredAttenuationMidpoint baseDim)).symm p₀
  let oldA := rootDoublePyramid (0 : Space k) 1 1
  have hp : p ∈ upperHalfSpace baseDim := old.center_pole_upper
  have hOldη1 : η₀ < 1 := by linarith
  obtain ⟨d,hd,hRate⟩ := old.full_centered_pyramid_rate_of_positive_score hOldη1 hOldPos
  obtain ⟨W,Kout,Mout,τout,η,B,A,hW,hKout,hMout,hτout,hB,hBη,hη8,hA,
    hReset,hSmall,hCentral,hDisk,hFitA,hRamp,hScales⟩ :=
    exists_g26_successor_scales old.motion full P hKold hη₀ hOldThin hn
      old.base_affine (old.prototype_affine hOldAffine)
  have hη : 0 < η := hB.trans hBη
  have hη1 : η < 1 := by linarith
  have hKout₁ : 1 ≤ Kout := by linarith
  have hτout₀ : 0 ≤ τout := by rw [hτout]; positivity
  obtain ⟨Ce,ae,hCe,hae,_,hCoding⟩ :=
    exists_g26IndexedSweptCoding_before_pitch (k := k+1) hη.le hη1 hη1 hKout₁
      hMout.ge hτout₀ hτout.le
  let loss := min ε (old.reference.score 1/2)
  have hloss : 0 < loss := lt_min hε (half_pos hOldPos)
  have hOldScore : wolff (old.motion.fluid full) p = old.reference.score 1 :=
    (old.centered_score full).symm
  obtain ⟨Λ,hΛ,e,he,hRaise⟩ :=
    exists_actual_octadic_indexed_swept_raise_with_exception old.motion old.mounted full p oldA
      (isOpen_rootDoublePyramid _ _ _).measurableSet old.full_preconnected (old.phase full).upper
      old.full_compact_lower hp (old.full_centered_frontier_cover_pyramid hOldη1) hRate.1 hd hRate.2
      (a := 1/Kold) (C := H/W) (bReset := 1) (bp := 1/Kold)
      (K := Kf) (M := Mf) (τ := τf) (Kout := Kout) (Mout := Mout) (τout := τout)
      (R := 1/8) (r := 1/16) (ell := 1) (b := 1) (b' := 1/2) (Ce := Ce) (ae := ae)
      (one_div_pos.mpr hKold₀) ((div_le_one hKold₀).mpr hKold₁)
      (div_nonneg hH.le (zero_lt_one.trans_le hW).le) (by norm_num) hKf le_rfl hτf le_rfl
      hKout₁ hMout.ge hτout₀ hτout.le hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hCe hae (one_div_pos.mpr hKold₀) (0 : Space (k+1)) hloss
  obtain ⟨A₀,γ₀,A₁,γ₁,_,hγ₀,_,hγ₁,hWindow⟩ :=
    uniform_g26_microcell_window_data (n := baseDim) (bRoot := 1) (b' := 1/2)
      hn hKold hη₀ hOldThin hW hτf (by norm_num) (by norm_num) le_rfl le_rfl hRamp
  obtain ⟨w,u,hw,hw₁,hu,hu₁,hBudget,_⟩ :=
    exists_frozen_lattice_widths_for_budget (A₀ := A₀) (A₁ := A₁) (ell := 1)
      hγ₀ hγ₁ (by norm_num) he
  obtain ⟨e₀,he₀,he₀e⟩ := exists_between he
  have he₀' : 0 < e₀.toReal := ENNReal.toReal_pos he₀.ne' he₀e.ne_top
  obtain ⟨rWitness,hrWitness,hWitness⟩ := exists_g26_collar_witness_flux_bound hn hH.le he₀'
  obtain ⟨q,hq,hlc,hRampWidth,hFit,hThin,hAnchor,hWitnessPitch⟩ :=
    exists_g26_raise_pitch (n := baseDim) (T := H) (W := W) (bRoot := 1) (b' := 1/2)
      hw hB (by norm_num) (by norm_num) hrWitness
  let l := g26OctadicPitch q
  let c := w/4
  have hl : 0 < l := resetOctadicSide_pos q
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1/4 := by dsimp [c]; linarith
  have hl₁ : l ≤ 1 := hlc.trans (hc₁.trans (by norm_num))
  let σ : g26CellIndices baseDim l c → Equiv.Perm (Fin baseDim) := fun _ ↦ Equiv.refl _
  let flip : g26CellIndices baseDim l c → Fin baseDim → Bool := fun _ _ ↦ false
  let F := g26SuccessorFrozenArray old hOldThin W w q hW
  have hWstrong : 8/7 ≤ W := by
    have hW₀ := zero_lt_one.trans_le hW
    have hMf : 1 ≤ Mf := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hτf₁ : τf ≤ 1 := by
      change 1/(16*Kf^2) ≤ 1
      apply (div_le_one (by positivity)).mpr
      have hs : 1 ≤ Kf^2 := one_le_pow₀ hKf
      linarith
    have hRamp' : 4*H*Mf ≤ τf*W := by
      have h := hRamp
      rw [div_mul_eq_mul_div, div_le_iff₀ hW₀] at h
      exact h
    have hHM : 1 ≤ H*Mf := one_le_mul_of_one_le_of_one_le hH₁ hMf
    nlinarith only [hHM,hRamp',mul_le_mul_of_nonneg_right hτf₁ hW₀.le]
  have hScalesAt (m : ℕ) := hScales m hl hlc hc₁ hFit σ flip
  let R : G26SuccessorNativeRequest old hOldThin :=
    { W := W, w := w, q := q, W_ge_one := hW, W_ge_eight_sevenths := hWstrong
      w_pos := hw, w_lt_half := hw₁, q_pos := hq
      pitch_le_collar := hlc, ramp_le_half_collar := hRampWidth
      K := Kout, M := Mout, τ := τout, η := η, B := B, A := A
      K_ge_three := hKout, M_eq := hMout, τ_eq := hτout, B_pos := hB, B_lt_eta := hBη
      eta_le_eighth := hη8, A_pos := hA, pitch_fits := hFit
      reset_small := hReset, phase_small := hSmall, central_fit := hCentral
      disk_fit := hDisk, aperture_fit := hFitA
      witnessed_geometry := fun m ↦
        ⟨(hScalesAt m).1,(hScalesAt m).2.1,(hScalesAt m).2.2.1,
          (hScalesAt m).2.2.2.1,(hScalesAt m).2.2.2.2.1⟩ }
  obtain ⟨N⟩ := build R
  obtain ⟨S,_,hCode,hAge,hSide,hCubePose,_,_⟩ := hCoding q N.native
  obtain ⟨records⟩ := N.records S hCode hAge
  let U (m : ℕ) := (N.native m).data.sweptPhase
  let pole (m : ℕ) := capVerticalSwap baseDim
    ((horizontalTranslate (centeredAttenuationMidpoint (k+3))).symm (N.pole m))
  let Obs := g26SweptObservation (k+1) 1
  let V (m : ℕ) := capVerticalSwap baseDim ⁻¹' ((F m).withG26Witness l c)
  let o := capVerticalSwap baseDim (resetFrameBasePoint (g26WitnessCenter baseDim c))
  let Wbad (_ : ℕ) := closedBall o (rWitness/2)
  let E (_ : ℕ) := ball o rWitness
  have hFrozenWindows :=
    hWindow old.motion full P p hp oldA hOldη1 inter_subset_right hw hw₁ hu hu₁ hl hRampWidth
      hThin σ flip hΛ
  have hWindows : Nonempty (OctadicFrozenWindows old.motion full p oldA F Obs Kf Mf τf H
      (1/Kold) Λ e) := by
    obtain ⟨win⟩ := hFrozenWindows
    exact ⟨win.weaken_discard (by simpa only [div_one] using hBudget.le)⟩
  have hFloor (m : ℕ) := g26FrozenMicrocell_floor old.motion full P hKold₁ hη₀ hOldThin hn m
    hl c (zero_lt_one.trans_le hW) σ flip
  have hFloorH (m : ℕ) (z : Space (k+1)) (hz : z ∈ capVerticalSwap baseDim ⁻¹' (F m).domain) :
      -H ≤ planarHeight z :=
    (neg_le_neg (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl₁ hH.le)).trans
      (hFloor m z hz)
  have hWGeom (m : ℕ) := hWitness (F m) (hFloorH m) ⟨hc.le,hc₁⟩ hl hWitnessPitch
  have hPhaseF (m : ℕ) := (hScalesAt m).2.2.2.2.2
  have hPhaseU (m : ℕ) :
      OutwardPhaseModels (k+3) Kout Mout τout (capVerticalSwap baseDim ⁻¹' U m) := by
    rw [show capVerticalSwap baseDim ⁻¹' U m = (N.native m).data.motion.fluid full from
      (N.native m).data.sweptPhase_preimage_swap]
    exact (N.native m).phase full
  have hGeom (m : ℕ) := (N.native m).data.full_cap_raise_geometry hη1
  have hSub (m : ℕ) : (F m).domain ⊆ U m := by
    intro z hz
    apply g26_rootPhase_subset_full (N.native m)
    rw [(hScalesAt m).2.1]
    exact Or.inl (by
      change capVerticalSwap baseDim (capVerticalSwap baseDim z) ∈ (F m).domain
      rwa [capVerticalSwap_involutive])
  have hThinF (m : ℕ) := g26FrozenMicrocell_root_thin old.motion full P hKold₁ hη₀ hOldThin hn m
    hl hc.le (zero_lt_one.trans_le hW) σ flip (bRoot := 1) (b' := 1/2)
    (by norm_num) (by norm_num) hThin
  have hAnchorF (m : ℕ) :
      ∃ x ∈ frontier (capVerticalSwap baseDim ⁻¹' (F m).domain),
        ‖x‖ ≤ 1/8 ∧ ball x (1/16) ⊆ rootDoublePyramid 0 1 1 := by
    simpa only [show (1:ℝ)/(8*(1+1)) = 1/16 by norm_num] using
      centeredDoublePyramid_anchor_of_floor
        ((F m).isOpen_domain.preimage (continuous_capVerticalSwap baseDim))
        (F m).upperHalfSpace_subset_swept (b := 1) (by norm_num) hAnchor (hFloor m)
  have hLowerU (m : ℕ) (z : Space (k+1)) (hz : z ∈ U m) :
      -H ≤ z.ofLp (Fin.last (k+2)).castSucc := by
    obtain ⟨_,_,_,_,hFloorNew,_,_,_,_,_⟩ := hGeom m
    have h : -(η/2) ≤ z.ofLp (Fin.last (k+2)).castSucc := hFloorNew (subset_closure hz)
    linarith only [h,hH₁,hη8]
  have hVeq (m : ℕ) :
      V m = capVerticalSwap baseDim ⁻¹' (upperHalfSpace (k+3) ∪
        g26CenteredCap ((F m).withG26Witness l c) B) :=
    congrArg (fun D : Set (Space (k+1)) ↦ capVerticalSwap baseDim ⁻¹' D) (hScalesAt m).2.1.symm
  have hFoot (m : ℕ) : V m \ (F m).domain ⊆ Obs := by
    rintro z ⟨hz,hzF⟩
    rw [hVeq m] at hz
    rcases hz with h | h
    · exact (hzF (by
        have hh := (F m).upperHalfSpace_subset_swept h
        change capVerticalSwap baseDim (capVerticalSwap baseDim z) ∈ (F m).domain at hh
        rwa [capVerticalSwap_involutive] at hh)).elim
    · change capVerticalSwap baseDim z ∈ rootDoublePyramid 0 1 1
      rw [← centered_resetDoublePyramid_eq_rootDoublePyramid (by norm_num : (0:ℝ) < 1)]
      exact resetDoublePyramid_mono_aperture _ (hBη.trans hη1).le h.2
  have hMarked (m : ℕ) (i : (N.native m).data.FullSite) :
      MarkedResetFace (V m) (S.cube m i) (S.pose m i) (S.side m i) A := by
    rw [hVeq, (hCubePose m i).1, (hCubePose m i).2, hSide]
    exact (N.native m).sweptMark i
  have hSupport (m : ℕ) : U m \ V m ⊆
      ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) 1 := by
    rw [hVeq]
    simp_rw [fun i ↦ (hCubePose m i).1, fun i ↦ (hCubePose m i).2]
    exact (N.native m).sweptPhase_diff_frozen_subset_supports
  have hParent (m : ℕ) (i : (N.native m).data.FullSite) :
      S.pose m i '' resetDoublePyramid (S.cube m i) 1 ⊆ Obs := by
    rw [(hCubePose m i).1, (hCubePose m i).2]
    exact (N.native m).sweptSupport_subset_observation hη1 i
  have hL : (1:ℝ) < (8:ℝ)^q := one_lt_pow₀ (by norm_num) hq.ne'
  have hRaised := hRaise hL F U (fun m ↦ (N.native m).data.isOpen_sweptPhase) hSub
    hPhaseF hPhaseU (fun m ↦ (hGeom m).2.1) hLowerU hThinF hAnchorF pole
    (fun m ↦ by obtain ⟨_,_,_,_,_,_,hp,_,_,_⟩ := hGeom m; exact hp)
    (fun m ↦ by obtain ⟨_,_,_,_,_,hc,_,_,_,_⟩ := hGeom m; exact hc)
    (fun m ↦ by obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := hGeom m; exact hh) hWindows
    S records V Wbad E (fun m ↦ (hWGeom m).1) (fun m ↦ (hWGeom m).2.1)
    (fun m ↦ (hWGeom m).2.2.1) hFoot
    (Eventually.of_forall fun m ↦ (hWGeom m).2.2.2.2.trans (by
      rw [ENNReal.ofReal_toReal he₀e.ne_top]; exact he₀e.le))
    (half_pos hrWitness) (fun m ↦ (hWGeom m).2.2.2.1)
    (fun _ _ ↦ A) (fun _ _ ↦ hA) hMarked hSupport hParent
  refine ⟨R,N,?_⟩
  filter_upwards [hRaised] with m hm
  rw [hOldScore, show wolff (U m) (pole m) = (N.native m).data.reference.score 1 from
    (N.native m).data.full_cap_wolff_eq_reference_score] at hm
  have hLoss₀ : loss ≤ old.reference.score 1/2 := min_le_right _ _
  refine ⟨by linarith, (sub_le_sub_left (min_le_left ε _) _).trans_lt hm,
    (N.native m).data.base_affine, (N.native m).data.prototype_affine (hScalesAt m).2.2.2.1⟩

/-- Select one actual positive successor from the eventual family. -/
theorem exists_g26_actual_successor_of_native_records
    (old : G26LiteralReferenceData k η₀ cap₀ p₀) (hOldThin : η₀ ≤ 1/8)
    (hOldAffine : FiniteAffineSet cap₀) (hOldPos : 0 < old.reference.score 1)
    (build : G26NativeRecordConstructor old hOldThin)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : G26SuccessorNativeRequest old hOldThin,
      ∃ N : G26RecordedNativeFamily k R.frozen (g26OctadicPitch R.q) (R.w/4)
        R.B R.η R.A R.K R.M R.τ R.q,
      ∃ m : ℕ, 0 < (N.native m).data.reference.score 1 ∧
        old.reference.score 1 - ε < (N.native m).data.reference.score 1 ∧
        FiniteAffineSet (N.native m).data.motion.base ∧
        FiniteAffineSet (N.native m).data.motion.prototype := by
  obtain ⟨R,N,h⟩ := exists_g26_actual_successor_family_of_native_records
    old hOldThin hOldAffine hOldPos build hε
  exact ⟨R,N,h.exists⟩

end

end ABG5
