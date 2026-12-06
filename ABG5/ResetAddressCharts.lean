module

public import ABG5.PhysicalEntryPower
public import ABG5.SimilarityReturnWindows
public import ABG5.ResetMotionGeometry
import ABG5.PhaseFluxDoubling
import Mathlib.Probability.ConditionalProbability
import Mathlib.Data.List.OfFn

/-!
# Tilted reset aperture and address charts

The fluxes are defined in the two original outward frames. Only the local
return windows and the restricted measures are identified by the reset chart.
-/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal

/-- Local control of a boundary-supported flux in its working coordinates.
These properties make sense for the pullback of an outward planar flux even
when the pulled-back domain is tilted. -/
structure ApertureFluxControl {n : ℕ} (D : Set (Ambient (n+1)))
    (m : Measure (Ambient (n+1))) (a B : ℝ) : Prop where
  finite_ball : ∀ x r, m (ball x r) ≠ ∞
  support_frontier : m (frontier D)ᶜ = 0
  corkscrew : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y : Ambient (n+1),
    ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4)
  ball_pos : ∀ z ∈ frontier D, ∀ r > 0, 0 < m (ball z r)
  doubling : ∀ z ∈ frontier D, ∀ r > 0,
    m (ball z (2*r)) ≤ ENNReal.ofReal B * m (ball z r)

set_option maxHeartbeats 2000000 in
private theorem uniform_aperture_power_of_common_ball_returns (n : ℕ) (hn : 0 < n)
    {a B b b' c₀ L Cret θ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 1 ≤ B)
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀)
    (hL : 1 < L) (hCret : 0 ≤ Cret) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ {D₁ D₂ : Set (Ambient (n+1))} (_hD₁ : IsOpen D₁) (_hD₂ : IsOpen D₂)
        {m₁ m₂ : Measure (Ambient (n+1))},
        ApertureFluxControl D₁ m₁ a B → ApertureFluxControl D₂ m₂ a B →
        ∀ o : Ambient (n+1),
          D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b →
          doublePyramidRoot D₂ o 1 b ⊆ closedThinPyramid o 1 b' →
          (∃ x ∈ doublePyramidRoot D₂ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) →
          (∀ s, 0 < s → s < 1 → ∀ y ∈ retainedWallPatch D₂ o 1 b' s,
            let U := ball y (rootWallWindowRadius b b' L s / 2)
            let ν₁ := normalizeOn m₁ (D₁ᶜ ∩ U)
            let ν₂ := normalizeOn m₂ (D₂ᶜ ∩ U)
            MeasurePowerBound ν₁ ν₂ Cret θ ∧ MeasurePowerBound ν₂ ν₁ Cret θ) →
          let F := doublePyramidRoot D₂ o 1 b
          let μ₁ := normalizeOn m₁ F
          let μ₂ := normalizeOn m₂ F
          MeasurePowerBound μ₁ μ₂ C η ∧ MeasurePowerBound μ₂ μ₁ C η := by
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨Cedge, β, hCedge, hβ, hWall⟩ :=
    uniform_normalized_doublePyramid_wall_strip_decay n hn ha ha₁ hB₀
  let R := (n+2 : ℝ)*((1+b')*1)
  let d := (b-b')/(1+b)
  let rc := min (d*c₀) R
  let k := (d/(L+1))/2
  let t := Real.logb 2 B
  let c := B⁻¹ * (k/(2*R))^t
  let A := 1+t*θ
  let Q := Cret*c⁻¹^θ
  let W := (2*(n : ℝ))*Cedge*((1+b')/R)^β*(B*((3*R)/rc)^t)
  have hb := hb'.trans_lt hbb
  have hd : 0 < d := div_pos (sub_pos.mpr hbb) (by positivity)
  have hd₁ : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : 1 ≤ R := by
    have hn₂ : (1 : ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [R, mul_one, one_mul] using
      mul_le_mul hn₂ (show (1:ℝ) ≤ 1+b' by linarith) (by norm_num : (0:ℝ) ≤ 1)
        (by positivity : 0 ≤ (n:ℝ)+2)
  have hrc : 0 < rc := lt_min (mul_pos hd hc₀) hR
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1 := by
    apply (div_le_one (by norm_num : 0 < (2:ℝ))).mpr
    exact ((div_le_one (by linarith : 0 < L+1)).mpr (by linarith : d ≤ L+1)).trans (by norm_num)
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) hB
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hWbase : 0 ≤ (2*(n : ℝ))*Cedge*((1+b')/R)^β := by positivity
  have hWindow (s : ℝ) : rootWallWindowRadius b b' L s / 2 = k*s := by
    dsimp [rootWallWindowRadius, k, d]; ring
  obtain ⟨C, η, hC, hη, hη₁, hGlue⟩ :=
    uniform_retained_root_power n hn hb' hbb (zero_lt_one.trans hL).le hθ hθ₁ hQ hA hβ (W := W)
  refine ⟨C, η, hC, hη, hη₁, ?_⟩
  have hMass {D : Set (Ambient (n+1))} (hD : IsOpen D) {m : Measure (Ambient (n+1))}
      (data : ApertureFluxControl D m a B) (o : Ambient (n+1))
      (thin : doublePyramidRoot D o 1 b ⊆ closedThinPyramid o 1 b')
      {x : Ambient (n+1)} (hx : x ∈ doublePyramidRoot D o 1 b)
      (gap : ∀ i, c₀ ≤ pyramidWallGap o 1 i x) :
      let F := doublePyramidRoot D o 1 b
      let μ := normalizeOn m F
      0 < m F ∧ m F < ∞ ∧
      (∀ s, 0 < s → s < 1 → μ.real (doublePyramidBadWall D o 1 b s) ≤ W*s^β) ∧
      (∀ s, 0 < s → s < 1 → ∀ y ∈ F, ball y (k*s) ⊆ rootDoublePyramid o 1 b →
        c*s^t ≤ μ.real (ball y (k*s)) ∧
        normalizeOn μ (ball y (k*s)) = normalizeOn m (Dᶜ ∩ ball y (k*s))) := by
    let F := doublePyramidRoot D o 1 b
    have hF : F ⊆ ball o R := thin.trans (closedThinPyramid_subset_ball hn one_pos hb')
    have hfin : m F < ∞ := (measure_ne_top_of_subset hF (data.finite_ball o R)).lt_top
    have hpos : 0 < m F := (data.ball_pos x hx.1 (d*c₀) (mul_pos hd hc₀)).trans_le
      (doublePyramidRoot_mass_bracket hn data.support_frontier one_pos hb' hbb thin (thin hx) gap).1
    refine ⟨hpos, hfin, ?_, ?_⟩
    · intro s hs hs₁
      have hball : ball x rc ⊆ rootDoublePyramid o 1 b :=
        (ball_subset_ball (min_le_left (d*c₀) R)).trans
          (ball_subset_rootDoublePyramid_of_clearance hb' hbb (thin hx) gap)
      have hRatio := doublePyramid_enclosing_ball_ratio_le_of_central_ball data.finite_ball
        data.support_frontier hB hrc ((min_le_right _ _).trans (by linarith))
        (hF hx) hF hpos hball (data.doubling x hx.1)
      have hsR : (1+b')*s < R := by
        dsimp [R]
        rw [mul_one, mul_comm (1+b') s]
        exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      exact (hWall m D data.finite_ball data.support_frontier data.corkscrew data.doubling
        o one_pos hb' thin hpos hs hsR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hWbase) (Real.rpow_nonneg hs.le _))
    · intro s hs hs₁ y hy hBall
      have hrR : k*s ≤ 2*R := by
        have hks := mul_le_mul hk₁ hs₁.le hs.le (by norm_num : (0:ℝ) ≤ 1)
        linarith
      exact ⟨normalized_doublePyramid_relative_ball_mass_lower data.finite_ball data.support_frontier
        hB hk hs hrR hy hF hpos hBall (data.doubling y hy.1),
        normalizeOn_root_inner_eq_return_target hD data.support_frontier hBall hpos hfin
          (data.ball_pos y hy.1 _ (mul_pos hk hs)) (data.finite_ball y _).lt_top⟩
  intro D₁ D₂ hD₁ hD₂ m₁ m₂ data₁ data₂ o hAgree thin₂ hCenter hLocal
  obtain ⟨x, hx₂, gap⟩ := hCenter
  let F := doublePyramidRoot D₂ o 1 b
  let μ₁ := normalizeOn m₁ F
  let μ₂ := normalizeOn m₂ F
  have hEq : doublePyramidRoot D₁ o 1 b = F := doublePyramidRoot_eq_of_agree hAgree
  have hBad (s : ℝ) : doublePyramidBadWall D₁ o 1 b s = doublePyramidBadWall D₂ o 1 b s := by
    unfold doublePyramidBadWall
    rw [hEq]
  obtain ⟨pos₁, fin₁, wall₁, lower₁⟩ :=
    hMass hD₁ data₁ o (hEq.symm ▸ thin₂) (hEq.symm ▸ hx₂) gap
  obtain ⟨pos₂, fin₂, wall₂, lower₂⟩ := hMass hD₂ data₂ o thin₂ hx₂ gap
  let _ : IsProbabilityMeasure μ₁ :=
    normalizeOn_isProbabilityMeasure m₁ F (hEq ▸ pos₁) (hEq ▸ fin₁)
  let _ : IsProbabilityMeasure μ₂ := normalizeOn_isProbabilityMeasure m₂ F pos₂ fin₂
  have hPair (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) (y : Ambient (n+1))
      (hy : y ∈ retainedWallPatch D₂ o 1 b' s) :
      let U := ball y (rootWallWindowRadius b b' L s / 2)
      c*s^t ≤ μ₁.real U ∧ c*s^t ≤ μ₂.real U ∧
      MeasurePowerBound (normalizeOn μ₁ U) (normalizeOn μ₂ U) Cret θ ∧
      MeasurePowerBound (normalizeOn μ₂ U) (normalizeOn μ₁ U) Cret θ := by
    intro U
    have hBall : ball y (k*s) ⊆ rootDoublePyramid o 1 b := by
      refine (ball_subset_ball ?_).trans
        (ball_subset_rootDoublePyramid_of_clearance hb' hbb hy.1.2 hy.2)
      change d/(L+1)/2*s ≤ d*s
      have hfrac : d/(L+1) ≤ d := (div_le_iff₀ (by linarith : 0 < L+1)).mpr
        (by nlinarith [mul_pos hd (zero_lt_one.trans hL)])
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le
    have hy₂ : y ∈ F := ⟨hy.1.1, hBall (mem_ball_self (mul_pos hk hs))⟩
    obtain ⟨bound₁, norm₁⟩ := lower₁ s hs hs₁ y (hEq.symm ▸ hy₂) hBall
    obtain ⟨bound₂, norm₂⟩ := lower₂ s hs hs₁ y hy₂ hBall
    rw [hEq] at bound₁ norm₁
    have hU : U = ball y (k*s) := by dsimp [U]; rw [hWindow]
    have hCmp : MeasurePowerBound (normalizeOn m₁ (D₁ᶜ ∩ U)) (normalizeOn m₂ (D₂ᶜ ∩ U)) Cret θ ∧
        MeasurePowerBound (normalizeOn m₂ (D₂ᶜ ∩ U)) (normalizeOn m₁ (D₁ᶜ ∩ U)) Cret θ :=
      hLocal s hs hs₁ y hy
    change c*s^t ≤ μ₁.real U ∧ c*s^t ≤ μ₂.real U ∧
      MeasurePowerBound (normalizeOn (normalizeOn m₁ F) U) (normalizeOn (normalizeOn m₂ F) U) Cret θ ∧
      MeasurePowerBound (normalizeOn (normalizeOn m₂ F) U) (normalizeOn (normalizeOn m₁ F) U) Cret θ
    rw [hU, norm₁, norm₂]
    rw [hU] at hCmp
    exact ⟨bound₁, bound₂, hCmp.1, hCmp.2⟩
  have hApply {μ ν : Measure (Ambient (n+1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (wall : ∀ s, 0 < s → s < 1 → μ.real (doublePyramidBadWall D₂ o 1 b s) ≤ W*s^β)
      (pair : ∀ s, 0 < s → s < 1 → ∀ y ∈ retainedWallPatch D₂ o 1 b' s,
        let U := ball y (rootWallWindowRadius b b' L s / 2)
        c*s^t ≤ μ.real U ∧ c*s^t ≤ ν.real U ∧
        MeasurePowerBound (normalizeOn μ U) (normalizeOn ν U) Cret θ) :
      MeasurePowerBound μ ν C η := by
    apply hGlue D₂ o μ ν thin₂ wall
    intro s hs hs₁ y hy E hE hEsub
    obtain ⟨massμ, massν, cmp⟩ := pair s hs hs₁ y hy
    have hPos := ENNReal.toReal_pos_iff.mp
      ((mul_pos hc (Real.rpow_pos_of_pos hs t)).trans_le massμ) |>.1
    have hBound := local_power_coefficient_of_target_mass hE hEsub hPos hc hs hCret hθ.le massν cmp
    exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs₁.le (by dsimp [A]; linarith)) hQ)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  refine ⟨hApply (μ := μ₁) (ν := μ₂) ?_ ?_, hApply (μ := μ₂) (ν := μ₁) wall₂ ?_⟩
  · intro s hs hs₁
    have h := wall₁ s hs hs₁
    rwa [hEq, hBad] at h
  · intro s hs hs₁ y hy
    obtain ⟨h₁, h₂, h₁₂, _⟩ := hPair s hs hs₁ y hy
    exact ⟨h₁, h₂, h₁₂⟩
  · intro s hs hs₁ y hy
    obtain ⟨h₁, h₂, _, h₂₁⟩ := hPair s hs hs₁ y hy
    exact ⟨h₂, h₁, h₂₁⟩


private theorem uniform_outward_apertureFluxControl (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ B ≥ 1, ∀ {D : Set (Ambient (n+1))} (hD : IsOpen D),
      OutwardPhaseModels n K M ε D →
      ApertureFluxControl D (planarEntranceMeasure hD) ((1/(4*K))/4) B := by
  obtain ⟨B₀, _, hPhaseDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models n hK hM hε hεK
  obtain ⟨_, _, _, _, _, _, hPhaseCork⟩ :=
    exists_localized_log_harnackChains_of_bilateral_phase_models (n := n+1) hK hM hε hεK
  let B := max 1 B₀
  refine ⟨B, le_max_left _ _, ?_⟩
  intro D hD hModel
  obtain ⟨floor, hFloor⟩ := hModel.lower
  have hLow : ∀ z ∈ D, -(-floor) ≤ planarHeight z := by simpa only [neg_neg] using hFloor
  let _ := (planarEntranceMeasure_distributionalFlux hD hModel.upper hLow).1
  have hDouble := hPhaseDouble hD hModel.connected hModel.upper hLow hModel.localModels
  refine ⟨fun x r => measure_ne_top_of_subset ball_subset_closedBall
    (isCompact_closedBall x r).measure_lt_top.ne,
    planarEntranceMeasure_frontier_compl_of_outward hD hModel.upper, ?_, ?_, ?_⟩
  · intro z hz r hr
    obtain ⟨x, y, hx, hy⟩ := (hPhaseCork hD hModel.localModels).1 z hz (r/4) (by positivity)
    have he : (1/(4*K))*(r/4) = ((1/(4*K))/4)*r := by ring
    rw [he] at hx hy
    exact ⟨x, y, hx, hy.trans (inter_subset_inter_left _ (compl_subset_compl.mpr subset_closure))⟩
  · exact fun x hx r hr => (hDouble x hx r hr).1
  · intro x hx r hr
    refine (hDouble x hx r hr).2.trans ?_
    gcongr
    exact le_max_right _ _

private theorem preimage_ball_exitSimilarity_symm {d : ℕ} (a y : Ambient d) {s : ℝ}
    (hs : 0 < s) (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) (r : ℝ) :
    (exitSimilarity a hs A).symm ⁻¹' ball y r =
      ball (exitSimilarity a hs A y) (s * r) := by
  let e := exitSimilarity a hs A
  have hpre : e.symm ⁻¹' ball y r = e '' ball y r := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  rw [hpre, image_ball_exitSimilarity]

/-- A global similarity pullback transports the measure-theoretic local
inputs used by the root-wall argument.  No outwardness is imposed on the
pullback domain `e ⁻¹' D`; the domain is literally the global preimage. -/
private theorem similarity_pullback_flux_inputs {n : ℕ}
    (a : Ambient (n+1)) {s : ℝ} (hs : 0 < s)
    (A : Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1))
    {D : Set (Ambient (n+1))} (μ : Measure (Ambient (n+1)))
    (hsupp : μ (frontier D)ᶜ = 0)
    (hfin : ∀ x r, μ (ball x r) ≠ ∞)
    (hpos : ∀ x ∈ frontier D, ∀ r > 0, 0 < μ (ball x r))
    {B α : ℝ}
    (hdoub : ∀ x ∈ frontier D, ∀ r > 0,
      μ (ball x (2*r)) ≤ ENNReal.ofReal B * μ (ball x r))
    (hcork : ∀ x ∈ frontier D, ∀ r > 0, ∃ u v,
      ball u (α*r) ⊆ D ∩ ball x (r/4) ∧
      ball v (α*r) ⊆ Dᶜ ∩ ball x (r/4)) :
    let e := exitSimilarity a hs A
    let D' := e ⁻¹' D
    let ν := μ.map e.symm
    ν (frontier D')ᶜ = 0 ∧
      (∀ x r, ν (ball x r) ≠ ∞) ∧
      (∀ x ∈ frontier D', ∀ r > 0, 0 < ν (ball x r)) ∧
      (∀ x ∈ frontier D', ∀ r > 0,
        ν (ball x (2*r)) ≤ ENNReal.ofReal B * ν (ball x r)) ∧
      (∀ x ∈ frontier D', ∀ r > 0, ∃ u v,
        ball u (α*r) ⊆ D' ∩ ball x (r/4) ∧
        ball v (α*r) ⊆ D'ᶜ ∩ ball x (r/4)) := by
  let e := exitSimilarity a hs A
  let D' := e ⁻¹' D
  let ν := μ.map e.symm
  have hfront : e.symm ⁻¹' frontier D' = frontier D := by
    rw [show frontier D' = e ⁻¹' frontier D from (e.preimage_frontier D).symm]
    ext x
    simp
  have hBall (y : Ambient (n+1)) (r : ℝ) :
      ν (ball y r) = μ (ball (e y) (s*r)) := by
    change (μ.map e.symm) (ball y r) = μ (ball (e y) (s*r))
    rw [Measure.map_apply e.symm.measurable measurableSet_ball, preimage_ball_exitSimilarity_symm]
  have hFrontMem {y : Ambient (n+1)} (hy : y ∈ frontier D') : e y ∈ frontier D := by
    have : y ∈ e ⁻¹' frontier D := by rwa [e.preimage_frontier D]
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (μ.map e.symm) (frontier D')ᶜ = 0
    rw [Measure.map_apply e.symm.measurable isClosed_frontier.measurableSet.compl,
      preimage_compl, hfront]
    exact hsupp
  · intro y r
    rw [hBall]
    exact hfin _ _
  · intro y hy r hr
    rw [hBall]
    exact hpos _ (hFrontMem hy) _ (mul_pos hs hr)
  · intro y hy r hr
    rw [hBall, hBall, show s*(2*r) = 2*(s*r) by ring]
    exact hdoub _ (hFrontMem hy) _ (mul_pos hs hr)
  · intro y hy r hr
    obtain ⟨u, v, hu, hv⟩ := hcork (e y) (hFrontMem hy) (s*r) (mul_pos hs hr)
    have hPull {p : Ambient (n+1)} {V : Set (Ambient (n+1))}
        (hSub : ball p (α*(s*r)) ⊆ V ∩ ball (e y) (s*r/4)) :
        ball (e.symm p) (α*r) ⊆ e ⁻¹' V ∩ ball y (r/4) := by
      intro z hz
      have hImage : e '' ball (e.symm p) (α*r) = ball p (α*(s*r)) := by
        change exitSimilarity a hs A '' ball (e.symm p) (α*r) = _
        rw [image_ball_exitSimilarity, show e (e.symm p) = p from e.apply_symm_apply p,
          mul_left_comm s α r]
      have hMem := hSub (hImage ▸ mem_image_of_mem e hz)
      refine ⟨hMem.1, e.injective.mem_set_image.mp ?_⟩
      change e z ∈ exitSimilarity a hs A '' ball y (r/4)
      rw [image_ball_exitSimilarity, ← mul_div_assoc]
      exact hMem.2
    exact ⟨e.symm u, e.symm v, hPull hu, hPull hv⟩

/-- The physical aperture of a chart is the original frontier in the
image of the prototype pyramid. -/
def chartDoublePyramidRoot {n : ℕ} (D : Set (Ambient (n+1)))
    (e : Ambient (n+1) ≃ₜ Ambient (n+1)) (o : Ambient (n+1)) (b : ℝ) : Set (Ambient (n+1)) :=
  frontier D ∩ e '' rootDoublePyramid o 1 b

theorem image_doublePyramidRoot_of_preimage {n : ℕ} (D : Set (Ambient (n+1)))
    (e : Ambient (n+1) ≃ₜ Ambient (n+1)) (o : Ambient (n+1)) (b : ℝ) :
    e '' doublePyramidRoot (e ⁻¹' D) o 1 b = chartDoublePyramidRoot D e o b := by
  rw [doublePyramidRoot, chartDoublePyramidRoot, Set.image_inter e.injective, ← e.preimage_frontier,
    image_preimage_eq _ e.surjective]

/-- Restriction and normalization commute with pulling back by a chart. -/
theorem normalizeOn_map_homeomorph_symm {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (m : Measure Y) (e : Y ≃ₜ Y) {F : Set Y} (hF : MeasurableSet F) :
    normalizeOn (m.map e.symm) F = (normalizeOn m (e '' F)).map e.symm := by
  have hImage : e.symm ⁻¹' F = e '' F := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [normalizeOn, normalizeOn, Measure.map_smul _ e.symm.measurable.aemeasurable,
    Measure.restrict_map e.symm.measurable hF, Measure.map_apply e.symm.measurable hF, hImage]

/-- A geometric child aperture contained in the physical root gives the
same conditional law as an almost-everywhere equal coding cell. -/
theorem normalizeOn_cell_eq_aperture_of_ae {Y : Type*} [MeasurableSpace Y]
    {m : Measure Y} {R F S : Set Y}
    (hR : MeasurableSet R) (hF : MeasurableSet F) (hFin : m R ≠ ∞) (hSub : F ⊆ R)
    (hCell : S =ᵐ[normalizeOn m R] F) :
    normalizeOn (normalizeOn m R) S = normalizeOn m F := by
  let ν := normalizeOn m R
  change S =ᵐ[ν] F at hCell
  have hN : normalizeOn ν S = normalizeOn ν F := by
    change (ν S)⁻¹ • ν.restrict S = (ν F)⁻¹ • ν.restrict F
    rw [measure_congr hCell, Measure.restrict_congr_set hCell]
  refine hN.trans ?_
  change ProbabilityTheory.cond (ProbabilityTheory.cond m R) F = ProbabilityTheory.cond m F
  rw [ProbabilityTheory.cond_cond_eq_cond_inter' hR hF hFin, inter_eq_right.mpr hSub]

set_option maxHeartbeats 2000000 in
/-- The actual planar fluxes have a uniform two-way power comparison across
a tilted reset aperture. Domain agreement is required just in the prototype
pyramid. The physical flux uses the enclosing domain in its own outward
coordinates and is pulled back only after restriction and normalization. -/
theorem uniform_phase_aperture_power_comparison_similarity (n : ℕ) (hn : 0 < n)
    {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ {D₁ D₂ : Set (Ambient (n+1))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂),
        OutwardPhaseModels n K M ε D₁ → OutwardPhaseModels n K M ε D₂ →
        ∀ (o z : Ambient (n+1)) {q : ℝ} (hq : 0 < q) (A : Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)),
          let e := exitSimilarity z hq A
          e ⁻¹' D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b →
          doublePyramidRoot D₂ o 1 b ⊆ closedThinPyramid o 1 b' →
          (∃ x ∈ doublePyramidRoot D₂ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) →
          let μ₁ := (normalizeOn (planarEntranceMeasure hD₁) (chartDoublePyramidRoot D₁ e o b)).map e.symm
          let μ₂ := normalizeOn (planarEntranceMeasure hD₂) (doublePyramidRoot D₂ o 1 b)
          MeasurePowerBound μ₁ μ₂ C η ∧ MeasurePowerBound μ₂ μ₁ C η := by
  let a := (1/(4*K))/4
  have hK₀ := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1/4 := by
    dsimp [a]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨B, hB, hFlux⟩ := uniform_outward_apertureFluxControl n hK hM hε hεK
  obtain ⟨L, Cr, θ, hL, hCr, hθ, hθ₁, hReturn⟩ :=
    uniform_phase_return_power_comparison_similarity_local n hK hM hε hεK
  obtain ⟨C, η, hC, hη, hη₁, hCover⟩ :=
    uniform_aperture_power_of_common_ball_returns n hn ha ha₁ hB hb' hbb hc₀ hL hCr hθ hθ₁
  refine ⟨C, η, hC, hη, hη₁, ?_⟩
  intro D₁ D₂ hD₁ hD₂ shape₁ shape₂ o z q hq A e hAgreement hThin hCenter
  let D' := e ⁻¹' D₁
  let m₁ := planarEntranceMeasure hD₁
  let m₁' := m₁.map e.symm
  let m₂ := planarEntranceMeasure hD₂
  let F := doublePyramidRoot D₂ o 1 b
  have hD' : IsOpen D' := hD₁.preimage e.continuous
  have data := hFlux hD₁ shape₁
  obtain ⟨supp, fin, pos, dbl, cork⟩ := similarity_pullback_flux_inputs z hq A m₁
    data.support_frontier data.finite_ball data.ball_pos data.doubling data.corkscrew
  have hData : ApertureFluxControl D' m₁' a B := ⟨fin, supp, cork, pos, dbl⟩
  have hRootEq : doublePyramidRoot D' o 1 b = F := doublePyramidRoot_eq_of_agree hAgreement
  have hRootImage : e '' F = chartDoublePyramidRoot D₁ e o b := by
    rw [← hRootEq]
    exact image_doublePyramidRoot_of_preimage D₁ e o b
  have hN := normalizeOn_map_homeomorph_symm m₁ e (measurableSet_doublePyramidRoot D₂ o 1 b)
  rw [hRootImage] at hN
  change MeasurePowerBound ((normalizeOn m₁ (chartDoublePyramidRoot D₁ e o b)).map e.symm)
      (normalizeOn m₂ F) C η ∧ MeasurePowerBound (normalizeOn m₂ F)
      ((normalizeOn m₁ (chartDoublePyramidRoot D₁ e o b)).map e.symm) C η
  rw [← hN]
  refine hCover hD' hD₂ hData (hFlux hD₂ shape₂) o hAgreement hThin hCenter ?_
  intro s hs _ x hx U
  let r := rootWallWindowRadius b b' L s
  have hg : 0 < (b-b')/(1+b)*s := by positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  have hr : 0 < r := by dsimp [r, rootWallWindowRadius]; positivity
  have hLarge : ball x (L*r) ⊆ rootDoublePyramid o 1 b := by
    refine (ball_subset_ball ?_).trans
      (ball_subset_rootDoublePyramid_of_clearance hb' hbb hx.1.2 hx.2)
    dsimp [r, rootWallWindowRadius]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < L+1)]
    nlinarith
  have hAgreeBall : D' ∩ ball x (L*r) = D₂ ∩ ball x (L*r) := by
    have he := congrArg (fun T => T ∩ ball x (L*r)) hAgreement
    simpa only [inter_assoc, inter_eq_right.mpr hLarge] using he
  have hMap : e '' (D₂ ∩ ball x (L*r)) = D₁ ∩ ball (e x) (L*(q*r)) := by
    rw [← hAgreeBall, Set.image_inter e.injective, show D' = e ⁻¹' D₁ from rfl,
      image_preimage_eq _ e.surjective]
    change D₁ ∩ (exitSimilarity z hq A '' ball x (L*r)) = _
    rw [image_ball_exitSimilarity, mul_left_comm q L r]
  have hRaw := hReturn hD₁ hD₂ shape₁ shape₂ x hx.1.1 r hr z hq A hMap
  let U₁ := D₁ᶜ ∩ ball (e x) (q*r/2)
  let U₂ := D₂ᶜ ∩ ball x (r/2)
  have hImage : e '' (D'ᶜ ∩ U) = U₁ := by
    rw [Set.image_inter e.injective, show D'ᶜ = e ⁻¹' D₁ᶜ from rfl, image_preimage_eq _ e.surjective]
    change D₁ᶜ ∩ (exitSimilarity z hq A '' ball x (r/2)) = _
    rw [image_ball_exitSimilarity, ← mul_div_assoc]
  have hNorm := normalizeOn_map_homeomorph_symm m₁ e (hD'.measurableSet.compl.inter
    (show MeasurableSet U from measurableSet_ball))
  rw [hImage] at hNorm
  change MeasurePowerBound (normalizeOn m₁' (D'ᶜ ∩ U)) (normalizeOn m₂ U₂) Cr θ ∧
    MeasurePowerBound (normalizeOn m₂ U₂) (normalizeOn m₁' (D'ᶜ ∩ U)) Cr θ
  rw [hNorm]
  have hRoundtrip : ((normalizeOn m₂ U₂).map e).map e.symm = normalizeOn m₂ U₂ := by
    rw [Measure.map_map e.symm.measurable e.measurable,
      show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
  have hForward := hRaw.1.map e.symm.measurable
  have hBack := hRaw.2.map e.symm.measurable
  change MeasurePowerBound ((normalizeOn m₁ U₁).map e.symm)
      (((normalizeOn m₂ U₂).map e).map e.symm) Cr θ at hForward
  change MeasurePowerBound (((normalizeOn m₂ U₂).map e).map e.symm)
      ((normalizeOn m₁ U₁).map e.symm) Cr θ at hBack
  rw [hRoundtrip] at hForward hBack
  exact ⟨hForward, hBack⟩

namespace ResetMotion

variable {d : ℕ} {X ι : Type*} [TopologicalSpace X] (G : ResetMotion d X ι)

/-- A positive-width reset word has the actual affine similarity given by
its recursively determined center, width and accumulated orientation. -/
def wordSimilarity (t : X) (w : List ι) (hw : 0 < G.siteWidth t w) : Ambient d ≃ₜ Ambient d :=
  exitSimilarity (G.wordMap t w 0) hw (G.wordTurn w)

theorem wordSimilarity_apply (t : X) (w : List ι) (hw : 0 < G.siteWidth t w) (z : Ambient d) :
    G.wordSimilarity t w hw z = G.wordMap t w z := by
  rw [wordSimilarity, exitSimilarity_apply, G.wordMap_eq t w z]

/-- In prefix coordinates each actual descendant cap is the cap with the
same suffix label in the prototype construction. -/
theorem image_piece_wordSimilarity (t : X) (w v : List ι) (hw : 0 < G.siteWidth t w) :
    G.wordSimilarity t w hw '' G.piece t v = G.piece t (w ++ v) := by
  ext y
  have hWidth : G.physicalWidth t (w ++ v) = G.siteWidth t w * G.physicalWidth t v := by
    simp only [physicalWidth, siteWidth_append, mul_assoc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hPos, x, hx, rfl⟩ := (G.mem_piece_iff t v z).mp hz
    refine (G.mem_piece_iff t (w ++ v) _).mpr ⟨hWidth ▸ mul_pos hw hPos, x, hx, ?_⟩
    rw [G.wordMap_append, G.wordSimilarity_apply]
  · intro hy
    obtain ⟨hPos, x, hx, rfl⟩ := (G.mem_piece_iff t (w ++ v) y).mp hy
    rw [hWidth, mul_pos_iff_of_pos_left hw] at hPos
    exact ⟨G.wordMap t v (G.amplitude t • x), (G.mem_piece_iff t v _).mpr ⟨hPos, x, hx, rfl⟩,
      by rw [G.wordSimilarity_apply, G.wordMap_append]⟩

/-- Local old-fluid agreement and exclusion of unrelated caps suffice for
exact agreement of the actual infinite fluid with its prototype in a word
window. The descendant part follows from the actual reset motion. -/
theorem fluid_agrees_of_oldFluid_and_unrelated_caps (t : X) (w : List ι)
    (hw : 0 < G.siteWidth t w) (P : Set (Ambient d))
    (hOld : (G.wordSimilarity t w hw) ⁻¹' G.ancestorFluid t w ∩ P = G.base ∩ P)
    (hAway : ∀ v : List ι, ¬ StrictResetPrefix v w → (¬ ∃ s, v = w ++ s) →
      Disjoint (G.piece t v) (G.wordSimilarity t w hw '' P)) :
    (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P := by
  let e := G.wordSimilarity t w hw
  have hFluid (y : Ambient d) : y ∈ G.fluid t ↔ y ∈ G.base ∨ ∃ v, y ∈ G.piece t v := by
    rw [G.fluid_eq_motionDomain]
    simp only [motionDomain, mem_union, mem_iUnion, piece]
  have hAncestor (y : Ambient d) (hy : y ∈ G.ancestorFluid t w) : y ∈ G.fluid t := by
    rcases hy with hy | hy
    · exact (hFluid y).mpr (Or.inl hy)
    · obtain ⟨v, _, hv⟩ := mem_iUnion₂.mp hy
      exact (hFluid y).mpr (Or.inr ⟨v, hv⟩)
  ext x
  constructor
  · rintro ⟨hx, hxP⟩
    refine ⟨?_, hxP⟩
    have hBase (h : e x ∈ G.ancestorFluid t w) : x ∈ G.fluid t :=
      (hFluid x).mpr (Or.inl ((hOld ▸ (show x ∈ e ⁻¹' G.ancestorFluid t w ∩ P from ⟨h,hxP⟩)) :
        x ∈ G.base ∩ P).1)
    rcases (hFluid (e x)).mp hx with h | ⟨v, hv⟩
    · exact hBase (Or.inl h)
    by_cases hPrefix : StrictResetPrefix v w
    · exact hBase (Or.inr (mem_iUnion₂.mpr ⟨v, hPrefix, hv⟩))
    by_cases hDesc : ∃ s, v = w ++ s
    · obtain ⟨s, rfl⟩ := hDesc
      rw [← G.image_piece_wordSimilarity t w s hw] at hv
      exact (hFluid x).mpr (Or.inr ⟨s, (e.injective.mem_set_image.mp hv)⟩)
    · exact False.elim (Set.disjoint_left.mp (hAway v hPrefix hDesc) hv ⟨x, hxP, rfl⟩)
  · rintro ⟨hx, hxP⟩
    refine ⟨?_, hxP⟩
    change e x ∈ G.fluid t
    rcases (hFluid x).mp hx with h | ⟨v, hv⟩
    · exact hAncestor (e x) (show x ∈ e ⁻¹' G.ancestorFluid t w ∩ P from hOld.symm ▸ ⟨h,hxP⟩).1
    · refine (hFluid _).mpr (Or.inr ⟨w ++ v, ?_⟩)
      rw [← G.image_piece_wordSimilarity t w v hw]
      exact ⟨x, hv, rfl⟩

end ResetMotion


private theorem addressPrefix_add_shift {ι : Type*} (n k : ℕ) (x : ℕ → ι) :
    addressPrefix (n + k) x =
      Fin.addCases (addressPrefix n x) (addressPrefix k (addressShift n x)) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [addressPrefix]
  · intro j
    simp [addressPrefix, addressShift]

namespace NestedAddressCells

variable {ι Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
  (cells : NestedAddressCells ι Y μ)
variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The full future label is preserved by a single prefix chart whenever
the descendant cells agree almost everywhere with the chart images of the
suffix cells. The normalized prefix law itself supplies coverage and
membership in the prefix cell. -/
theorem ae_addressShift_encode_eq_encode_chartSymm
    {n : ℕ} (a₀ : ι) (w : Fin n → ι) (e : Y ≃ᵐ Y)
    (hcells : ∀ k (v : Fin k → ι),
      cells.cell (n+k) (Fin.addCases w v) =ᵐ[normalizeOn μ (cells.cell n w)] e '' cells.cell k v) :
    addressShift n ∘ cells.encode a₀ =ᵐ[normalizeOn μ (cells.cell n w)] cells.encode a₀ ∘ e.symm := by
  let ν := normalizeOn μ (cells.cell n w)
  have hAC : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hNull => ?_
    change ((μ (cells.cell n w))⁻¹ • μ.restrict (cells.cell n w)) A = 0
    rw [smul_apply, Measure.restrict_apply hA, measure_mono_null inter_subset_left hNull]
    simp
  have hMem : ∀ᵐ x ∂ν, x ∈ cells.cell n w := by
    apply ae_iff.mpr
    change ((μ (cells.cell n w))⁻¹ • μ.restrict (cells.cell n w)) (cells.cell n w)ᶜ = 0
    rw [smul_apply, Measure.restrict_apply (cells.measurable_cell n w).compl]
    simp
  have hCells : ∀ᵐ x ∂ν, ∀ k (v : Fin k → ι),
      x ∈ cells.cell (n+k) (Fin.addCases w v) ↔ x ∈ e '' cells.cell k v :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hcells k)
  filter_upwards [hAC.ae_le cells.ae_covered, hMem, hCells] with x hxcover hxmem hxCells
  have hprefix : addressPrefix n (cells.encode a₀ x) = w :=
    (cells.encode_mem_cylinder_iff_mem_cell hxcover a₀ w).mpr hxmem
  have hsuffix (k : ℕ) :
      e.symm x ∈ cells.cell k (addressPrefix k (addressShift n (cells.encode a₀ x))) := by
    let v := addressPrefix k (addressShift n (cells.encode a₀ x))
    have hglobal : x ∈ cells.cell (n+k) (Fin.addCases w v) := by
      apply (cells.encode_mem_cylinder_iff_mem_cell hxcover a₀ (Fin.addCases w v)).mp
      change addressPrefix (n+k) (cells.encode a₀ x) = Fin.addCases w v
      rw [addressPrefix_add_shift, hprefix]
    obtain ⟨y, hy, hey⟩ := (hxCells k v).mp hglobal
    have hsymm : e.symm x = y := by rw [← hey, e.symm_apply_apply]
    simpa only [v, hsymm] using hy
  have hCover : e.symm x ∈ cells.covered := fun k =>
    ⟨addressPrefix k (addressShift n (cells.encode a₀ x)), hsuffix k⟩
  funext j
  have hTail : addressPrefix (j+1) (cells.encode a₀ (e.symm x)) =
      addressPrefix (j+1) (addressShift n (cells.encode a₀ x)) :=
    (cells.encode_mem_cylinder_iff_mem_cell hCover a₀ _).mpr (hsuffix (j+1))
  simpa [Function.comp_apply, addressPrefix, addressShift] using
    (congrFun hTail (Fin.last j)).symm

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- When each cell is realized as the placed image of the same prototype
patch, the exact descendant-cell identity follows from append of reset words. -/
theorem image_descendant_cell_of_word_images
    {X : Type*} [TopologicalSpace X] {d : ℕ} {μ : Measure (Ambient d)}
    (C : NestedAddressCells ι (Ambient d) μ) (G : ResetMotion d X ι) (t : X)
    (F : Set (Ambient d))
    (hCells : ∀ n (w : Fin n → ι), C.cell n w = G.wordMap t (List.ofFn w) '' F)
    {n k : ℕ} (w : Fin n → ι) (v : Fin k → ι) (hw : 0 < G.siteWidth t (List.ofFn w)) :
    C.cell (n+k) (Fin.append w v) = G.wordSimilarity t (List.ofFn w) hw '' C.cell k v := by
  rw [hCells (n+k), hCells k, List.ofFn_fin_append, Set.image_image]
  congr 1
  funext x
  rw [G.wordMap_append, G.wordSimilarity_apply]

/-- Tilted phase charts for all positive prefixes yield a single two-sided
power comparison of their actual conditional address laws. The chart
identities specify the physical encoding and the isolated reference law. -/
theorem uniform_addressPowerComparison_of_similarity_apertures
    (d : ℕ) (hd : 0 < d) {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K)
    (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ (a₀ : ι) (ν : Measure (ℕ → ι)),
      (∀ n (w : Fin n → ι), cells.addressLaw a₀ (addressCylinder w) ≠ 0 →
        ∃ (D₁ D₂ : Set (Ambient (d+1))) (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
          (o z : Ambient (d+1)) (q : ℝ) (hq : 0 < q) (A : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)),
          let e := exitSimilarity z hq A
          OutwardPhaseModels d K M ε D₁ ∧ OutwardPhaseModels d K M ε D₂ ∧
          e ⁻¹' D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b ∧
          doublePyramidRoot D₂ o 1 b ⊆ closedThinPyramid o 1 b' ∧
          (∃ x ∈ doublePyramidRoot D₂ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) ∧
          ∃ coding : Ambient (d+1) → (ℕ → ι), Measurable coding ∧
            (normalizeOn μ (cells.cell n w)).map (addressShift n ∘ cells.encode a₀) =
              ((normalizeOn (planarEntranceMeasure hD₁) (chartDoublePyramidRoot D₁ e o b)).map
                e.symm).map coding ∧
            ν = (normalizeOn (planarEntranceMeasure hD₂) (doublePyramidRoot D₂ o 1 b)).map coding) →
      AddressPowerComparison (cells.addressLaw a₀) ν C η := by
  obtain ⟨C, η, hC, hη, hη₁, hCompare⟩ :=
    uniform_phase_aperture_power_comparison_similarity d hd hK hM hε hεK hb' hbb hc₀
  refine ⟨C, η, hC, hη, hη₁, ?_⟩
  intro a₀ ν hChart
  apply cells.addressPowerComparison_of_aperture_charts (Y := Ambient (d+1)) a₀ ν
  intro n w hw
  obtain ⟨D₁, D₂, hD₁, hD₂, o, z, q, hq, A, shape₁, shape₂, agreement,
    thin, center, coding, measurableCoding, physical, reference⟩ := hChart n w hw
  obtain ⟨hForward, hBack⟩ := hCompare hD₁ hD₂ shape₁ shape₂ o z hq A agreement thin center
  exact ⟨_, _, coding, measurableCoding, hForward, hBack, physical, reference⟩

/-- For the recurrent reset construction it suffices to verify the old-fluid
match and exclusion of unrelated caps, identify the normalized child cell
with its physical aperture, and identify the descendant cells as images
of suffix cells. Actual infinite-domain agreement and label invariance
then follow in the same chart. -/
theorem uniform_addressPowerComparison_of_reset_words
    {X : Type*} [TopologicalSpace X] (d : ℕ) (hd : 0 < d)
    (G : ResetMotion (d+1) X ι) (t : X) (o : Ambient (d+1))
    {μ : Measure (Ambient (d+1))} (C : NestedAddressCells ι (Ambient (d+1)) μ)
    {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀)
    (shape : OutwardPhaseModels d K M ε (G.fluid t))
    (thin : doublePyramidRoot (G.fluid t) o 1 b ⊆ closedThinPyramid o 1 b')
    (center : ∃ x ∈ doublePyramidRoot (G.fluid t) o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x)
    (root : μ = normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (doublePyramidRoot (G.fluid t) o 1 b)) :
    ∃ K₀ η : ℝ, 0 ≤ K₀ ∧ 0 < η ∧ η < 1 ∧ ∀ a₀ : ι,
      (∀ n (w : Fin n → ι), C.addressLaw a₀ (addressCylinder w) ≠ 0 →
        ∃ hw : 0 < G.siteWidth t (List.ofFn w),
          let e := G.wordSimilarity t (List.ofFn w) hw
          let P := rootDoublePyramid o 1 b
          e ⁻¹' G.ancestorFluid t (List.ofFn w) ∩ P = G.base ∩ P ∧
          (∀ v : List ι, ¬ ResetMotion.StrictResetPrefix v (List.ofFn w) →
            (¬ ∃ s, v = List.ofFn w ++ s) → Disjoint (G.piece t v) (e '' P)) ∧
          let F := chartDoublePyramidRoot (G.fluid t) e o b
          F ⊆ doublePyramidRoot (G.fluid t) o 1 b ∧ C.cell n w =ᵐ[μ] F ∧
          (∀ k (v : Fin k → ι), C.cell (n+k) (Fin.addCases w v) =ᵐ[
            normalizeOn (planarEntranceMeasure (G.open_fluid t)) F] e '' C.cell k v)) →
      AddressPowerComparison (C.addressLaw a₀) (C.addressLaw a₀) K₀ η := by
  obtain ⟨K₀, η, hK₀, hη, hη₁, hCompare⟩ :=
    C.uniform_addressPowerComparison_of_similarity_apertures d hd hK hM hε hεK hb' hbb hc₀
  refine ⟨K₀, η, hK₀, hη, hη₁, ?_⟩
  intro a₀ hChart
  apply hCompare a₀ (C.addressLaw a₀)
  obtain ⟨_, _, hFlux⟩ := uniform_outward_apertureFluxControl d hK hM hε hεK
  have hRootFin : planarEntranceMeasure (G.open_fluid t) (doublePyramidRoot (G.fluid t) o 1 b) ≠ ∞ :=
    measure_ne_top_of_subset (thin.trans (closedThinPyramid_subset_ball hd one_pos hb'))
      ((hFlux (G.open_fluid t) shape).finite_ball _ _)
  intro n w hw
  obtain ⟨hWidth, hOld, hAway, hSub, hCellAE, hDescendants⟩ := hChart n w hw
  let e := G.wordSimilarity t (List.ofFn w) hWidth
  let F := chartDoublePyramidRoot (G.fluid t) e o b
  have hMeas : MeasurableSet F := isClosed_frontier.measurableSet.inter
    (e.isOpenMap _ (isOpen_rootDoublePyramid o 1 b)).measurableSet
  have hCell : normalizeOn μ (C.cell n w) =
      normalizeOn (planarEntranceMeasure (G.open_fluid t)) F := by
    refine (congrArg (fun ν => normalizeOn ν (C.cell n w)) root).trans ?_
    exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot (G.fluid t) o 1 b)
      hMeas hRootFin hSub
      (Eq.mp (congrArg (fun ν => C.cell n w =ᵐ[ν] F) root) hCellAE)
  refine ⟨G.fluid t, G.fluid t, G.open_fluid t, G.open_fluid t, o,
    G.wordMap t (List.ofFn w) 0, G.siteWidth t (List.ofFn w), hWidth, G.wordTurn (List.ofFn w),
    shape, shape, G.fluid_agrees_of_oldFluid_and_unrelated_caps t (List.ofFn w)
      hWidth (rootDoublePyramid o 1 b) hOld hAway,
    thin, center, C.encode a₀, C.measurable_encode a₀, ?_, ?_⟩
  · change (normalizeOn μ (C.cell n w)).map (addressShift n ∘ C.encode a₀) =
      ((normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (chartDoublePyramidRoot (G.fluid t) e o b)).map e.symm).map (C.encode a₀)
    have hLabel := C.ae_addressShift_encode_eq_encode_chartSymm a₀ w e.toMeasurableEquiv
      (fun k v => by rw [hCell]; exact hDescendants k v)
    rw [hCell] at hLabel
    rw [hCell, Measure.map_map (C.measurable_encode a₀) e.symm.measurable]
    exact Measure.map_congr hLabel
  · unfold addressLaw
    rw [← root]

end NestedAddressCells

end

end ABG5
