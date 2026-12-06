module

public import ABG5.G26AffinePrototype
public import ABG5.OctadicMarkedTerminal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Polynomial terminal counts from disjoint physical apertures. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal Pointwise

noncomputable section

private theorem real_volume_ball_scale {d : ℕ} (x : Ambient d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r^d * volume.real (ball (0 : Ambient d) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

/-- Disjoint ambient balls of a common positive radius consume a fixed
volume each. The count needs no bound on the number of chart names. -/
theorem finite_and_card_le_of_terminal_ball_packing {d : ℕ} {I : Type*}
    (large : Set I) (center : I → Ambient d) (o : Ambient d) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hIn : ∀ i ∈ large, ball (center i) r ⊆ ball o R)
    (hDis : large.PairwiseDisjoint fun i ↦ ball (center i) r) :
    large.Finite ∧ (large.ncard : ℝ) ≤ R^d/r^d := by
  classical
  let v := volume.real (ball (0 : Ambient d) 1)
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hSub (T : Finset I) (hT : (T : Set I) ⊆ large) : (T.card : ℝ) ≤ R^d/r^d := by
    have hh : (⋃ i ∈ T, ball (center i) r) ⊆ ball o R :=
      iUnion₂_subset fun i hi ↦ hIn i (hT hi)
    have hVol : (∑ i ∈ T, volume.real (ball (center i) r)) =
        volume.real (⋃ i ∈ T, ball (center i) r) := by
      symm
      exact measureReal_biUnion_finset (fun _ hi _ hj hne ↦ hDis (hT hi) (hT hj) hne)
        (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ measure_ball_lt_top.ne)
    have hSum : (T.card : ℝ)*(r^d*v) ≤ R^d*v := by
      calc
        _ = ∑ i ∈ T, volume.real (ball (center i) r) := by
          simp_rw [real_volume_ball_scale _ hr]
          rw [Finset.sum_const,nsmul_eq_mul]
        _ = _ := hVol
        _ ≤ volume.real (ball o R) := measureReal_mono hh measure_ball_lt_top.ne
        _ = _ := real_volume_ball_scale o hR
    exact (le_div_iff₀ (pow_pos hr d)).mpr
      (le_of_mul_le_mul_right (by simpa only [mul_assoc] using hSum) hv)
  have hFin : large.Finite := by
    by_contra hInf
    obtain ⟨N,hN⟩ := exists_nat_gt (R^d/r^d)
    obtain ⟨S,hS,hSF,hSN⟩ := Set.Infinite.exists_subset_ncard_eq hInf N
    have h := hSub hSF.toFinset (by simpa using hS)
    rw [← Set.ncard_eq_toFinset_card S hSF,hSN] at h
    exact hN.not_ge h
  exact ⟨hFin, by simpa only [Set.ncard_eq_toFinset_card _ hFin] using hSub hFin.toFinset (by simp)⟩

/-- The normalized aperture has a ball centered at its marked foot. -/
theorem centered_terminal_unit_ball {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    ball (0 : Ambient (d+1)) (min 1 b/4) ⊆ resetDoublePyramid (sweepUnitBase d) b := by
  intro z hz
  have hNorm : ‖z‖ < min 1 b/4 := by simpa only [mem_ball,dist_zero_right] using hz
  have hAbs (j : Fin (d+1)) : |z j| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hHeight : |z (Fin.last d)| < b/4 := (hAbs _).trans_lt
    (hNorm.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  apply (sweepUnitPyramid_mem_iff hd hb z).mpr
  intro j
  have hc : |z j.castSucc| < 1/4 := (hAbs _).trans_lt
    (hNorm.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  exact hHeight.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hc.le hb.le])

/-- An actual selected cube's complete physical support contains an
ambient ball centered at its marked foot, of radius proportional to its side. -/
theorem TiltedTerminalSite.ball_centeredPose_subset_support
    {d : ℕ} {C : Type*} {chart : C → TiltedTerminalChart d} {Q : Set (Ambient d)}
    {parent : Ambient (d+1) ≃ᵢ Ambient (d+1)} {A : ℝ} {minLevel : ℕ}
    (s : TiltedTerminalSite chart Q parent A minLevel) (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    ball (s.centeredPose 0) (s.width * (min 1 b/4)) ⊆ s.support b := by
  have hWidth : 0 < s.width := resetOctadicSide_pos _
  let P := resetDoublePyramid (sweepUnitBase d) b
  let E := exitSimilarity (s.centeredPose 0) hWidth
    s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hE : E '' P = s.support b := by
    have hExpr : ∀ z, E z = s.centeredPose (s.width • z) := by
      intro z
      have hm := s.centeredPose.toRealAffineIsometryEquiv.map_vadd (0 : Ambient (d+1))
        (s.width • z)
      change s.centeredPose 0 + s.width •
        s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv z = s.centeredPose (s.width • z)
      simpa only [vadd_eq_add,add_zero,map_smul,add_comm,
        IsometryEquiv.coeFn_toRealAffineIsometryEquiv] using hm.symm
    have hScale : (fun z : Ambient (d+1) ↦ s.width • z) '' P =
        resetDoublePyramid (s.width • sweepUnitBase d) b := by
      have hZero : resetFrameBasePoint (0 : Ambient d) = 0 := by
        apply WithLp.ofLp_injective 2
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [resetFrameBasePoint]
      simpa only [P,hZero,zero_add,Set.image_smul] using
        image_resetDoublePyramid_affineScale (0 : Ambient d) hWidth (sweepUnitBase d) b
    change (fun z ↦ E z) '' P = _
    rw [funext hExpr, ← image_image, hScale]
    exact resetOctadicCentered_pyramid_image _ _ _ _
  have hBall := image_mono (f := E) (centered_terminal_unit_ball hd hb)
  rw [hE,image_ball_exitSimilarity] at hBall
  simpa only [E,exitSimilarity_apply,map_zero,smul_zero,add_zero] using hBall

/-- For every actual cut, the number of terminal apertures of width at
least `u` grows at most as `u⁻ᵈ⁻¹`. The constant does not see the atlas size. -/
theorem TiltedTerminalSite.uniform_width_count
    {d : ℕ} {C : Type*} {chart : C → TiltedTerminalChart d} {Q : Set (Ambient d)}
    {parent : Ambient (d+1) ≃ᵢ Ambient (d+1)} {A : ℝ} {minLevel : ℕ}
    (hd : 0 < d) {b R u : ℝ} (hb : 0 < b) (hR : 0 < R) (hu : 0 < u)
    (o : Ambient (d+1))
    (hIn : ∀ s : TiltedTerminalSite chart Q parent A minLevel, s.support b ⊆ ball o R)
    (hDis : Pairwise fun s t : TiltedTerminalSite chart Q parent A minLevel ↦
      Disjoint (s.support b) (t.support b)) :
    let I := TiltedTerminalSite chart Q parent A minLevel
    let P := {s : I | u ≤ s.width}
    P.Finite ∧ (P.ncard : ℝ) ≤ R^(d+1)/(u*(min 1 b/4))^(d+1) := by
  intro I P
  have hγ : 0 < min 1 b/4 := div_pos (lt_min zero_lt_one hb) (by norm_num)
  have hs (s : I) (huS : s ∈ P) : ball (s.centeredPose 0) (u*(min 1 b/4)) ⊆ s.support b :=
    (ball_subset_ball (mul_le_mul_of_nonneg_right huS hγ.le)).trans
      (s.ball_centeredPose_subset_support hd hb)
  exact finite_and_card_le_of_terminal_ball_packing P (fun s ↦ s.centeredPose 0) o
    (mul_pos hu hγ) hR (fun s hS ↦ (hs s hS).trans (hIn s))
    (fun s hS t hT hst ↦ (hDis hst).mono (hs s hS) (hs t hT))

end

end ABG5
