module

public import ABG5.G26FrozenPrototype
public import ABG5.PhysicalFrozenGain
public import ABG5.OutwardReferenceVertical

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

/-- Planar entrance flux of a sufficiently small ball is uniformly small
when the center and lower depth are bounded and the base dimension exceeds one. -/
theorem exists_uniform_planar_entrance_small_ball {d : ℕ} (hd : 1 < d)
    {H R ε : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {D : Set (Ambient (d+1))} (hD : IsOpen D)
      (hUpper : upperHalfSpace d ⊆ D) (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
      (x : Ambient (d+1)), ‖x‖ ≤ R → planarEntranceMeasure hD (ball x r) ≤ ENNReal.ofReal ε := by
  obtain ⟨C,hC,hUpperBound⟩ := planarFlux_upper_of_profile d
  let M := 2*(2+R)+H
  have hM : 0 < M := by dsimp [M]; linarith
  let r := min 1 (ε/(C*M))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε (mul_pos hC hM))
  have hr₁ : r ≤ 1 := min_le_left ..
  have hBudget : r*(C*M) ≤ ε :=
    (le_div_iff₀ (mul_pos hC hM)).mp (min_le_right ..)
  refine ⟨r,hr,fun {D} hD hUpper hLower x hx ↦ ?_⟩
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux hD hUpper hLower).1
  have hProfile (y : Ambient (d+1)) (hy : y ∈ ball x (2*r)) :
      |planarFluxPotential D y| ≤ M := by
    have hyNorm : ‖y‖ ≤ 2+R := by
      have h := dist_triangle y x 0
      rw [dist_zero_right,dist_zero_right] at h
      linarith only [h,hx,mem_ball.mp hy,hr₁]
    have hHeight : |planarHeight y| ≤ ‖y‖ := by
      simpa only [planarHeight, Real.norm_eq_abs] using PiLp.norm_apply_le y (Fin.last d)
    have hMean : |meanExitHeight D y| ≤ max H ‖y‖ := by
      simpa only [Real.norm_eq_abs] using norm_meanExitHeight_le hD hUpper hLower y
    have hMax : max H ‖y‖ ≤ (2+R)+H := max_le (by linarith) (by linarith)
    exact (abs_sub _ _).trans (by
      dsimp [M]
      linarith only [hHeight,hMean,hMax,hyNorm])
  have hPow : r^(d+1)/r^2 ≤ r := by
    have he : d+1 = (d-1)+2 := by omega
    rw [he,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr₁ (show 1 ≤ d-1 by omega)
  have hBound := hUpperBound hD hUpper hLower x hr hProfile
  have hFin : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  refine (ofReal_measureReal hFin).symm.trans_le (ENNReal.ofReal_le_ofReal (hBound.trans ?_))
  calc
    _ ≤ C*r*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC.le) hM.le
    _ = r*(C*M) := by ring
    _ ≤ ε := hBudget

/-- The same coordinate interchange is used by the cap and finite-pole score. -/
theorem capVerticalSwap_eq_outwardVerticalSwap (n : ℕ) :
    capVerticalSwap n = ⇑(outwardVerticalSwap (Fin.last n).castSucc) := by
  funext x
  rfl

private theorem g26_witness_center_norm_le_one {n : ℕ} {c : ℝ}
    (hc : c ∈ Icc (0:ℝ) (1/4)) :
    ‖resetFrameBasePoint (g26WitnessCenter n c)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_castSucc]
  simp only [resetFrameBasePoint,WithLp.ofLp_toLp,Fin.snoc_castSucc,Fin.snoc_last,norm_zero,pow_two,
    mul_zero,add_zero,g26WitnessCenter]
  rw [Fin.sum_univ_castSucc]
  simp [horizontalLayer]
  have hlo : 0 ≤ 1+(-(2:ℝ)⁻¹+c/2) := by linarith [hc.1]
  have hhi : 0 ≤ 1-(-(2:ℝ)⁻¹+c/2) := by linarith [hc.2]
  nlinarith only [mul_nonneg hlo hhi]

/-- Before the microscopic cutoff is chosen, the pitch-sized collar tent
fits in a bounded ball outside of which there is a fixed buffer. -/
theorem g26_witness_difference_subset_ball {n : ℕ} {ι : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C) (hl : 0 < l) :
    F.withG26Witness l c \ (capVerticalSwap n ⁻¹' F.domain) ⊆
      closedBall (resetFrameBasePoint (g26WitnessCenter n c)) ((n+2:ℝ)*(l/16)) := by
  let z := g26WitnessCenter n c
  let o := resetFrameBasePoint z
  rintro x ⟨hx,hxF⟩
  have hFloor : x (Fin.last (n+1)) ≤ 0 :=
    le_of_not_gt (fun h ↦ hxF (F.upperHalfSpace_subset_swept h))
  have hxW := hx.resolve_left hxF
  rw [← g26WitnessShear_epigraph_eq_witness] at hxW
  change -g26WitnessShear z (1/2) (l/16) (dropLast x) < x (Fin.last (n+1)) at hxW
  have hSup : ‖(dropLast x-z).ofLp‖ < l/16 := by
    by_contra! h
    rw [g26WitnessShear,max_eq_right (sub_nonpos.mpr h),mul_zero,neg_zero] at hxW
    exact hFloor.not_gt hxW
  have hHeight : |x (Fin.last (n+1))| ≤ l/16 := by
    rw [abs_of_nonpos hFloor]
    have hBound : g26WitnessShear z (1/2) (l/16) (dropLast x) ≤ l/16 := by
      rw [g26WitnessShear,max_eq_left (sub_nonneg.mpr hSup.le)]
      linarith [norm_nonneg (dropLast x-z).ofLp]
    linarith
  have hFoot : resetFrameFoot o = o := by
    rw [← resetFrameBasePoint_drop_eq_foot]
    exact congrArg resetFrameBasePoint (resetFrameBasePoint_drop z)
  have hDistBase : dist (dropLast x) z ≤ ((n+1:ℕ):ℝ)*(l/16) := by
    rw [EuclideanSpace.dist_eq,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hCoord (j : Fin (n+1)) : dist (dropLast x j) (z j) ≤ l/16 := by
      rw [Real.dist_eq]
      exact ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (dropLast x-z).ofLp j).trans hSup.le)
    calc
      _ ≤ ∑ _ : Fin (n+1), (l/16)^2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) _
      _ = ((n+1:ℕ):ℝ)*(l/16)^2 := by simp
      _ ≤ (((n+1:ℕ):ℝ)*(l/16))^2 := by
        have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith only [mul_nonneg (sub_nonneg.mpr hN)
          (mul_nonneg (show 0 ≤ ((n+1:ℕ):ℝ) by positivity) (sq_nonneg (l/16)))]
  have hNorm : dist x (resetFrameFoot x) ≤ l/16 := by
    rw [dist_comm,resetFrameFoot,resetFrame_normal_dist]
    exact hHeight
  have hHoriz : dist (resetFrameFoot x) o ≤ ((n+1:ℕ):ℝ)*(l/16) := by
    calc
      _ = dist (resetFrameFoot x) (resetFrameFoot o) := congrArg _ hFoot.symm
      _ = dist (dropLast x) z := by rw [resetFrameFoot_dist_eq_horizontal,resetFrameBasePoint_drop]
      _ ≤ _ := hDistBase
  apply mem_closedBall.mpr
  push_cast at hHoriz
  linarith only [dist_triangle x (resetFrameFoot x) o,hNorm,hHoriz]

private theorem capVerticalSwap_dist (n : ℕ) (x y : Ambient (n+1+1)) :
    dist (capVerticalSwap n x) (capVerticalSwap n y) = dist x y := by
  rw [capVerticalSwap_eq_outwardVerticalSwap]
  exact (outwardVerticalSwap _).isometry.dist_eq x y

/-- A collar tent contributes an exceptional region with arbitrarily small
frozen flux. The observation radius is fixed before the pitch and cutoff. -/
theorem exists_g26_collar_witness_flux_bound {n : ℕ} (hn : 0 < n) {H ε : ℝ}
    (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ι : Type*} {a C l c : ℝ} (F : FrozenCapArray n ι a C)
      (hFloor : ∀ x ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight x)
      (hc : c ∈ Icc (0:ℝ) (1/4)) (hl : 0 < l) (hlFit : (n+2:ℝ)*(l/16) ≤ r/2),
      let o := capVerticalSwap n (resetFrameBasePoint (g26WitnessCenter n c))
      let W := closedBall o (r/2)
      let E := ball o r
      IsClosed W ∧ MeasurableSet E ∧
        (capVerticalSwap n ⁻¹' F.withG26Witness l c) \ F.domain ⊆ W ∧
        (∀ x ∉ E, ∀ z ∈ W, r/2 ≤ dist z x) ∧
        capPlanarEntranceMeasure F.isOpen_domain E ≤ ENNReal.ofReal ε := by
  obtain ⟨r,hr,hMass⟩ := exists_uniform_planar_entrance_small_ball
    (d := n+1) (by omega) hH (R := 1) zero_le_one hε
  refine ⟨r,hr,?_⟩
  intro ι a C l c F hFloor hc hl hlFit o W E
  let v := capVerticalSwap n
  let p := resetFrameBasePoint (g26WitnessCenter n c)
  have ho : v p = o := rfl
  have hvdist (x : Ambient (n+1+1)) : dist (v x) p = dist x o := by
    calc
      _ = dist (v x) (v (v p)) := congrArg (dist (v x)) (capVerticalSwap_involutive n p).symm
      _ = dist x (v p) := capVerticalSwap_dist n x (v p)
      _ = _ := congrArg (dist x) ho
  refine ⟨isClosed_closedBall,measurableSet_ball,?_,?_,?_⟩
  · rintro x ⟨hx,hxF⟩
    have hxF' : v x ∉ v ⁻¹' F.domain := by
      change capVerticalSwap n (capVerticalSwap n x) ∉ F.domain
      rwa [capVerticalSwap_involutive]
    have h := g26_witness_difference_subset_ball F hl ⟨hx,hxF'⟩
    apply mem_closedBall.mpr
    rw [← hvdist]
    exact (mem_closedBall.mp h).trans hlFit
  · intro x hx z hz
    have hxD : r ≤ dist x o := le_of_not_gt hx
    linarith only [hxD,mem_closedBall.mp hz,dist_triangle x z o,dist_comm x z]
  · have hE : v ⁻¹' E = ball p r := by
      ext x
      change dist (v x) o < r ↔ dist x p < r
      rw [← ho,capVerticalSwap_dist]
    rw [capPlanarEntranceMeasure,Measure.map_apply (continuous_capVerticalSwap n).measurable
      measurableSet_ball,hE]
    exact hMass _ F.upperHalfSpace_subset_swept hFloor p (g26_witness_center_norm_le_one hc)

end

end ABG5
