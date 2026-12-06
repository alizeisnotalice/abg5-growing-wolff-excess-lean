module

public import ABG5.G26AffinePrototype
public import ABG5.RootApertureCenter
public import ABG5.PhysicalFrozenGain

/-! The enclosing recording mass is controlled by the actual repeated root. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal NNReal

noncomputable section

variable {n : ℕ}

private theorem depth_of_thin_unit_root {D : Set (Ambient (n+1+1))} {η : ℝ} (hη : 0 < η)
    (hThin : D \ upperHalfSpace (n+1) ⊆ resetDoublePyramid (sweepUnitBase (n+1)) η) :
    ∀ z ∈ D, -η ≤ planarHeight z := by
  intro z hz
  by_cases h : z ∈ upperHalfSpace (n+1)
  · exact (neg_nonpos.mpr hη.le).trans (show 0 < planarHeight z from h).le
  · have hThin' := (sweepUnitPyramid_mem_iff (Nat.succ_pos n) hη z).mp (hThin ⟨hz,h⟩)
      (Fin.last n)
    change -η ≤ z (Fin.last (n+1))
    nlinarith [abs_nonneg (z (Fin.last n).castSucc), neg_abs_le (z (Fin.last (n+1))),
      mul_nonneg hη.le (abs_nonneg (z (Fin.last n).castSucc))]

private theorem actual_unit_root_frontier_thin {D : Set (Ambient (n+1+1))} {η b : ℝ}
    (hOpen : IsOpen D) (hUp : upperHalfSpace (n+1) ⊆ D) (hη : 0 < η) (hb : 0 < b)
    (hThin : D \ upperHalfSpace (n+1) ⊆ resetDoublePyramid (sweepUnitBase (n+1)) η) :
    doublePyramidRoot D 0 1 b ⊆ closedThinPyramid 0 1 η := by
  intro z hz i
  have hP : z ∈ resetDoublePyramid (sweepUnitBase (n+1)) b := by
    apply (sweepUnitPyramid_mem_iff (Nat.succ_pos n) hb z).mpr
    intro j
    simpa [pyramidHeight,pyramidWallGap] using hz.2 j
  have hCoord := (sweepUnitPyramid_mem_iff (Nat.succ_pos n) hb z).mp hP
  have hBase : dropLast z ∈ sweepUnitBase (n+1) := by
    intro j
    have hj := pos_of_mul_pos_right ((abs_nonneg _).trans_lt (hCoord j)) hb.le
    change |z j.castSucc| < 1/2
    linarith
  have hH := frontier_thin_of_resetDoublePyramid hη.le hOpen hUp hThin hz.1
  have hW : resetWall (sweepUnitBase (n+1)) z ≤ 1/2-|z i.castSucc| := sweepUnitBase_wall_le hBase i
  have hg' : 0 ≤ 1/2-|z i.castSucc| := sub_nonneg.mpr (show |z i.castSucc| < 1/2 from hBase i).le
  simpa [pyramidWallGap,pyramidHeight] using
    And.intro hg' (hH.trans (mul_le_mul_of_nonneg_left hW hη.le))

/-- The `mass_bound` and positive finite denominator for terminal records
hold in the actual full-depth repeated phase at each cutoff. The constant
depends on the uniform phase parameters and enclosing radius, with no
finite-truncation mass comparison input. -/
theorem exists_actual_g26_recording_mass_bound
    {U : ℕ → Set (Ambient (n+1+1))} (hU : ∀ m, IsOpen (U m))
    {K M τ η b R : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 < η) (hηb : η < b) (hR : 0 < R)
    (hShape : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' U m))
    (hThin : ∀ m, (capVerticalSwap n ⁻¹' U m) \ upperHalfSpace (n+1) ⊆
      resetDoublePyramid (sweepUnitBase (n+1)) η) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ m,
      let B := capVerticalSwap n ⁻¹' rootDoublePyramid 0 1 b
      let μ := planarEntranceMeasure ((hU m).preimage (continuous_capVerticalSwap n))
      0 < capPlanarEntranceMeasure (hU m) B ∧ capPlanarEntranceMeasure (hU m) B < ∞ ∧
        μ.real (ball 0 (2*R)) ≤ N * μ.real (capVerticalSwap n ⁻¹' B) := by
  let r := ((b-η)/(1+b))*(1/2)
  have hb := hη.trans hηb
  have hr : 0 < r := by dsimp [r]; positivity [sub_pos.mpr hηb]
  let R₀ := ((n+1:ℕ)+2:ℝ)*(1+η)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨lo,hlo,hLower⟩ := uniform_phase_planar_ball_mass_lower (n := n) (R := R₀)
    hK hM hτ hτK hη hr
  obtain ⟨hi,hUpper⟩ := uniform_planar_ball_mass_upper (n := n) (R := 0) hη.le le_rfl
    (show 0 < 2*R by positivity)
  obtain ⟨rhi,hRootUpper⟩ := uniform_planar_ball_mass_upper (n := n) (R := 0) hη.le le_rfl hR₀
  let N := (hi:ℝ)/(lo:ℝ)
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro m B μ
  let D := capVerticalSwap n ⁻¹' U m
  let P := rootDoublePyramid (0 : Ambient (n+1+1)) 1 b
  let hD := (hU m).preimage (continuous_capVerticalSwap n)
  have hUp := (hShape m).upper
  have hFloor := depth_of_thin_unit_root hη (hThin m)
  have hClosed := (hThin m).trans (unitResetDoublePyramid_subset_closedThin hη)
  have hFront := actual_unit_root_frontier_thin hD hUp hη hb (hThin m)
  obtain ⟨x,hx,hWall⟩ := exists_centralRoot_point_of_thin_lowerFluid (Nat.succ_pos n) hD hUp
    (PiLp.zero_apply ..) (by norm_num : 0 < (1:ℝ)) hη.le hηb hClosed
  have hNorm : ‖x‖ ≤ R₀ := by
    have hx' := closedThinPyramid_subset_ball (Nat.succ_pos n) (by norm_num) hη.le (hFront hx)
    simpa only [mem_ball,dist_zero_right,mul_one] using (show dist x 0 < _ from hx').le
  have hBall : ball x r ⊆ P := ball_subset_rootDoublePyramid_of_clearance hη.le hηb
    (hFront hx) (fun i ↦ (hWall i).le)
  have hLo : (lo:ENNReal) ≤ μ P := (hLower hD (hShape m) hFloor x hx.1 hNorm).trans (measure_mono hBall)
  have hHi : μ (ball 0 (2*R)) ≤ (hi:ENNReal) :=
    hUpper hD hUp hFloor 0 (by simp)
  have hPFront : μ P = μ (doublePyramidRoot D 0 1 b) := by
    apply measure_congr
    exact (planarEntranceMeasure_ae_frontier hD hUp hFloor).mono
      (fun z hz ↦ ⟨fun hp ↦ ⟨hz,hp⟩,And.right⟩)
  have hPBound : μ P ≤ (rhi:ENNReal) := by
    rw [hPFront]
    have hContain : closedThinPyramid (0 : Ambient (n+1+1)) 1 η ⊆ ball 0 R₀ := by
      simpa only [mul_one] using (closedThinPyramid_subset_ball (o := (0 : Ambient (n+1+1)))
        (Nat.succ_pos n) (show 0 < (1:ℝ) by norm_num) hη.le)
    exact (measure_mono (hFront.trans hContain)).trans (hRootUpper hD hUp hFloor 0 (by simp))
  have hSwap : capVerticalSwap n ⁻¹' B = P := by
    change capVerticalSwap n ⁻¹' (capVerticalSwap n ⁻¹' P) = P
    ext z
    change capVerticalSwap n (capVerticalSwap n z) ∈ P ↔ z ∈ P
    rw [capVerticalSwap_involutive]
  have hEq : capPlanarEntranceMeasure (hU m) B = μ P := by
    rw [capPlanarEntranceMeasure,Measure.map_apply (continuous_capVerticalSwap n).measurable
      ((isOpen_rootDoublePyramid (0 : Ambient (n+1+1)) 1 b).measurableSet.preimage
        (continuous_capVerticalSwap n).measurable),hSwap]
  rw [hEq,hSwap]
  refine ⟨(ENNReal.coe_pos.mpr hlo).trans_le hLo,hPBound.trans_lt ENNReal.coe_lt_top,?_⟩
  have hLreal : (lo:ℝ) ≤ μ.real P := by
    simpa only [ENNReal.coe_toReal,measureReal_def] using
      ENNReal.toReal_mono ((hPBound.trans_lt ENNReal.coe_lt_top).ne) hLo
  have hHreal : μ.real (ball 0 (2*R)) ≤ (hi:ℝ) := by
    simpa only [ENNReal.coe_toReal,measureReal_def] using ENNReal.toReal_mono ENNReal.coe_ne_top hHi
  exact hHreal.trans (by
    calc
      (hi:ℝ) = N * (lo:ℝ) := by dsimp [N]; rw [div_mul_cancel₀ _ (show (lo:ℝ) ≠ 0 by positivity)]
      _ ≤ N * μ.real P := mul_le_mul_of_nonneg_left hLreal (by dsimp [N]; positivity))

end

end ABG5
