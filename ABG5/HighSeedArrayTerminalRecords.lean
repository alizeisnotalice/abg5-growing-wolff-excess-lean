module

public import ABG5.HighSeedArrayTerminalPacking

/-! Actual physical recording data for a saturated initial seed atlas. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

private def terminalCutSimilarity (Q : TerminalAffineCut 3) (a : Ambient 3)
    {s : ℝ} (hs : 0 < s) (O : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) : TerminalAffineCut 3 :=
  Q.map (O.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ (Ambient 3) s hs.ne')) a

private theorem terminalCutSimilarity_points (Q : TerminalAffineCut 3) (a : Ambient 3)
    {s : ℝ} (hs : 0 < s) (O : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) :
    (terminalCutSimilarity Q a hs O).points = exitSimilarity a hs O '' Q.points :=
  TerminalAffineCut.points_map _ _ _

private theorem initialNativeCenter_norm_lt (B : GeneratorBounds t) (hl : 0 < l)
    (hl₁ : l ≤ 1) (hc : 0 ≤ c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (k : ℕ) (u : InitialNativeWord B l c k) :
    ‖initialNativeCenter B hl σ flip u‖ < 20 := by
  let w := u.2.1
  let p := (motion B).wordMap () w 0
  let O := sweepSignedOrientation (σ u.1) (flip u.1)
  let z := initialCenter u.1
  have hBall : p ∈ ball p ((motion B).siteWidth () w*(1/20)) :=
    mem_ball_self (mul_pos ((motion B).positive_word_width () (nativeClippedMotion_ratio_pos B) w)
      (by norm_num))
  have hR := native_word_ball_in_unit_support B w hBall
  have hp : dist p 0 < 5 := by
    have h := closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ) ≤ 1/5)
      (unitResetDoublePyramid_subset_closedThin (by norm_num) hR)
    have h' := mem_ball.mp h
    linarith
  have hz : dist z 0 < 15 := initialCenter_enclosing hl hl₁ hc u.1 (mem_ball_self (by positivity))
  have h : dist (exitSimilarity z hl O p) z < 5 := by
    nth_rw 2 [show z = exitSimilarity z hl O 0 by simp]
    rw [dist_exitSimilarity]
    exact (mul_lt_mul_of_pos_left hp hl).trans_le (by linarith)
  rw [← dist_zero_right]
  have hc' := dist_triangle (exitSimilarity z hl O p) z (0 : Ambient 3)
  change dist (exitSimilarity z hl O p) 0 < 20
  linarith

private theorem terminalBlockSide_le_zero {L : ℝ} (hL : 0 < L) (k : ℕ) :
    terminalBlockSide L⁻¹ k ≤ L⁻¹ := by
  unfold terminalBlockSide
  exact mul_le_of_le_one_right (inv_nonneg.mpr hL.le)
    (pow_le_one₀ (by norm_num) (by norm_num))

/-- All proper-depth sites of a saturated signed atlas admit the same
physical-width terminal records. This includes closure of their actual
placed first-letter supports. -/
theorem exists_initialArray_nativeCutFamily
    (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    {r L A b η : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hL : 0 < L) (hA : 0 < A) (hb : 0 < b) (hη : 0 ≤ η) (hηR : η < 1/4)
    (hWitnessAffine : FiniteAffineSet (tunableCollarWitness c r))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ N : InitialNativeCutFamily L J,
      ∀ {C : Type*} {m minLevel : ℕ} {chart : C → TiltedTerminalChart 2},
        (∀ i, (chart i).physicalPatch ⊆
          frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ∩ closedThinPyramid 0 1 η) →
        (∀ i z, z ∈ frontier (chart i).patch →
          (chart i).pose (resetFrameBasePoint z) ∈ initialRootAperture →
          ¬ HasFlatGerm (initialArray B hl (tunableCollarWitness c r) σ flip m)
            ((chart i).pose (resetFrameBasePoint z))) →
        ∀ s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel,
          minLevel < s.1.2.1 → s.width ≤ terminalBlockSide L⁻¹ m →
          s.support b ⊆ initialRootAperture →
          ∀ x ∈ closure (s.support b), ∃ k ≤ m, ∃ u e,
            x ∈ entryTube (N.cut m k u e).points (N.cutFactor*s.width) ∧
            x ∈ ball (N.center m k u) (N.radiusFactor*terminalBlockSide L⁻¹ k) := by
  classical
  obtain ⟨J₀,J,hJ₀,hJ,fixed,cut,D,E,hD,hE,hCover⟩ :=
    exists_initialArray_properDepth_cut_cover B hl hc hc₁ hr hrc hL hA hb hη hηR hWitnessAffine σ flip
  let far : Ambient 3 := EuclideanSpace.single (Fin.last 2) 40
  have hFar : ‖far‖ = 40 := by simp [far,EuclideanSpace.single,PiLp.norm_single]
  let g := (l*L)/160
  let R := 2*(E+45*L)
  have hR : 0 < R := by dsimp [R]; positivity
  let M := 40+R*L⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  let Q (k : ℕ) := Option (InitialNativeWord B l c k)
  let center (k : ℕ) (u : Q k) : Ambient 3 :=
    u.elim far (initialNativeCenter B hl σ flip)
  let nativeCut (k : ℕ) (u : InitialNativeWord B l c k) (j : J) : TerminalAffineCut 3 :=
    let H := nativeClippedMotion B
    let w := u.2.1
    let V := terminalCutSimilarity (cut j) (H.wordMap () w 0)
      (H.positive_word_width () (nativeClippedMotion_ratio_pos B) w) (H.wordTurn w)
    terminalCutSimilarity V (initialCenter u.1) hl (sweepSignedOrientation (σ u.1) (flip u.1))
  have hNativeCut (k : ℕ) (u : InitialNativeWord B l c k) (j : J) :
      (nativeCut k u j).points = initialPlacement hl u.1 (σ u.1) (flip u.1) ''
        ((nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) u.2.1 ''
          (cut j).points) := by
    simp only [nativeCut,terminalCutSimilarity_points]
    rfl
  let recordCut (k : ℕ) (u : Q k) (j : J₀ ⊕ J) : TerminalAffineCut 3 :=
    match u,j with
    | none,.inl e => fixed e
    | some v,.inr e => nativeCut k v e
    | _,_ => initialTerminalRimCut (0,false)
  let N : InitialNativeCutFamily L (J₀ ⊕ J) := by
    refine {
      rootCenter := 0
      rootRadius := M
      rootRadius_pos := hM
      centerDist := g
      centerDist_pos := by dsimp [g]; positivity
      radiusFactor := R
      radiusFactor_pos := hR
      cutFactor := 2*D
      cutFactor_pos := by positivity
      Carrier := fun _ k => Q k
      finiteCarrier := fun _ k => Fintype.ofFinite (Q k)
      center := fun _ k => center k
      cut := fun _ k => recordCut k
      separated := ?_
      enclosed := ?_ }
    · intro m k u v hne
      have hgEq : g*terminalBlockSide L⁻¹ k = (l/160)*resetOctadicSide k := by
        dsimp [g,terminalBlockSide]
        field_simp
      rw [hgEq]
      have hFarAway (w : InitialNativeWord B l c k) :
          (l/160)*resetOctadicSide k ≤ dist far (initialNativeCenter B hl σ flip w) := by
        have hw := initialNativeCenter_norm_lt B hl hl₁ hc.le σ flip k w
        have hTriangle := dist_triangle far (initialNativeCenter B hl σ flip w) (0 : Ambient 3)
        rw [dist_zero_right,hFar,dist_zero_right] at hTriangle
        have hSide : resetOctadicSide k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hBound := mul_le_mul_of_nonneg_left hSide (show 0 ≤ l/160 by positivity)
        linarith
      cases u with
      | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v => exact hFarAway v
      | some u =>
        cases v with
        | none =>
          change _ ≤ dist (initialNativeCenter B hl σ flip u) far
          rw [dist_comm]
          exact hFarAway u
        | some v => exact initialNativeCenter_separated B hl σ flip u v (fun e => hne (congrArg some e))
    · intro m k u x hx
      have hCenter : ‖center k u‖ ≤ 40 := by
        cases u with
        | none => exact hFar.le
        | some u =>
          exact (initialNativeCenter_norm_lt B hl hl₁ hc.le σ flip k u).le.trans (by norm_num)
      have hTriangle := dist_triangle x (center k u) (0 : Ambient 3)
      simp only [dist_zero_right] at hTriangle
      have hBound := mul_le_mul_of_nonneg_left (terminalBlockSide_le_zero hL k)
        (show 0 ≤ 2*R by positivity)
      have hx' : dist x (center k u) < 2*(R*terminalBlockSide L⁻¹ k) := hx
      change dist x 0 < 2*M
      rw [dist_zero_right]
      dsimp [M]
      linarith
  refine ⟨J₀ ⊕ J,inferInstance,N,?_⟩
  intro C m minLevel chart hPatch hNo s hDepth hs hSup
  apply N.nearCut_on_closure m hL (resetOctadicSide_pos _)
  intro x hx
  rcases hCover hPatch hNo s hDepth hs x hx (hSup hx) with hFixed | hNative
  · obtain ⟨j,hTube,hBall⟩ := hFixed
    refine ⟨0,Nat.zero_le _,none,.inl j,?_,?_⟩
    · change x ∈ entryTube (fixed j).points (2*D*s.width/2)
      rwa [show 2*D*s.width/2 = D*s.width by ring]
    · change dist x far < R*terminalBlockSide L⁻¹ 0/2
      have hNear := dist_triangle x 0 far
      rw [dist_zero_left,hFar] at hNear
      have hdist : dist x 0 < 5 := hBall
      have hLarge : R*terminalBlockSide L⁻¹ 0/2 = E*L⁻¹ + 45 := by
        dsimp [R,terminalBlockSide,resetOctadicSide]
        field_simp
      rw [hLarge]
      linarith [mul_pos hE (inv_pos.mpr hL)]
  · obtain ⟨k,u,hk,hBall,j,hTube⟩ := hNative
    refine ⟨k,hk,some u,.inr j,?_,?_⟩
    · change x ∈ entryTube (nativeCut k u j).points (2*D*s.width/2)
      rwa [hNativeCut,show 2*D*s.width/2 = D*s.width by ring]
    · change dist x (initialNativeCenter B hl σ flip u) < R*terminalBlockSide L⁻¹ k/2
      have hSide := terminalBlockSide_pos (inv_pos.mpr hL) k
      exact hBall.trans_le (by dsimp [R]; nlinarith [mul_pos hL hSide])

end

end ABG5.HighSeedReference
