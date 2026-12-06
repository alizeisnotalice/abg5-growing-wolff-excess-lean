module

public import ABG5.HighSeedRepeatedFlux

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- The central normal fibre has a uniform positive radius inside the
root aperture as long as the outward floor stays strictly above its
lower tip. -/
theorem initialRootAperture_anchor {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUp : upperHalfSpace 2 ⊆ D) {η : ℝ} (hη : 0 ≤ η) (hηb : η < 1/4)
    (hFloor : ∀ z ∈ D, -(η/2) ≤ planarHeight z) :
    ∃ x ∈ frontier D, ‖x‖ ≤ 1 ∧
      ball x ((1/8-η/2)/4) ⊆ initialRootAperture := by
  let p := horizontalLayer 1 (0 : Ambient 2)
  let q := horizontalLayer (-1) (0 : Ambient 2)
  have hp : p ∈ D := hUp (by
    change 0 < (horizontalLayer 1 (0 : Ambient 2)) (Fin.last 2)
    rw [horizontalLayer_height]
    norm_num)
  have hq : q ∉ D := by
    intro h
    have hh := hFloor q h
    simp only [q,planarHeight,horizontalLayer_height] at hh
    linarith
  obtain ⟨x,hx,hxF⟩ := frontier_in_segment hD hp hq
  obtain ⟨a,b,_,_,hs,rfl⟩ := hx
  let x := a • p+b • q
  have hxBase (k : Fin 2) : x k.castSucc = 0 := by
    simp [x,p,q,horizontalLayer,Fin.snoc_castSucc]
  have hxFloor : -(η/2) ≤ planarHeight x := by
    have hs' : D ⊆ {y | -(η/2) ≤ planarHeight y} := fun _ hy => hFloor _ hy
    exact closure_minimal hs' (isClosed_le continuous_const continuous_planarHeight)
      (frontier_subset_closure hxF)
  have hxTop : planarHeight x ≤ 0 := le_of_not_gt fun h =>
    hxF.2 (hD.interior_eq.symm ▸ hUp h)
  have hxNorm : ‖x‖ ≤ 1 := by
    have he : ‖x‖ = |planarHeight x| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
      simp [hxBase, planarHeight, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [he, abs_of_nonpos hxTop]
    linarith
  refine ⟨x,hxF,hxNorm,?_⟩
  intro y hy k
  have hxy := mem_ball.mp hy
  have hTan := (PiLp.dist_apply_le y x k.castSucc).trans_lt hxy
  rw [Real.dist_eq,hxBase k,sub_zero] at hTan
  have hVert := (PiLp.dist_apply_le y x (Fin.last 2)).trans_lt hxy
  rw [Real.dist_eq] at hVert
  have hTop : |y (Fin.last 2)| ≤ |y (Fin.last 2)-x (Fin.last 2)| + |x (Fin.last 2)| := by
    simpa only [sub_zero] using abs_sub_le (y (Fin.last 2)) (x (Fin.last 2)) 0
  rw [show |x (Fin.last 2)| = -planarHeight x from abs_of_nonpos hxTop] at hTop
  simp only [pyramidHeight,pyramidWallGap,PiLp.zero_apply,sub_zero]
  linarith

/-- Uniform absolute lower and upper mass bounds on the actual root
aperture and on a fixed enclosing ball in the same coordinate system. -/
theorem uniform_initialRoot_aperture_and_ball_mass {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hηb : η < 1/4) (o : Ambient 3) {R : ℝ} (hR : 0 < R) :
    ∃ q c : ℝ≥0, 0 < q ∧ 0 < c ∧
      ∀ {D : Set (Ambient 3)} (hD : IsOpen D),
        OutwardPhaseModels 2 K M τ D → (∀ z ∈ D, -(η/2) ≤ planarHeight z) →
        let μ := planarEntranceMeasure hD
        (q : ENNReal) ≤ μ initialRootAperture ∧ μ initialRootAperture ≤ c ∧ μ (ball o R) ≤ c := by
  let r := (1/8-η/2)/4
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨q,hq,hLower⟩ := uniform_phase_planar_ball_mass_lower (n := 1) (H := 1)
    (R := 1) (r := r) hK hM hτ hτK (by norm_num) hr
  obtain ⟨c₁,hUpperRoot⟩ := uniform_planar_ball_mass_upper (n := 1) (H := 1)
    (R := 0) (r := 5) (by norm_num) le_rfl (by norm_num)
  obtain ⟨c₂,hUpperBall⟩ := uniform_planar_ball_mass_upper (n := 1) (H := 1)
    (R := ‖o‖) (r := R) (by norm_num) (norm_nonneg _) hR
  let c := max (max c₁ c₂) 1
  refine ⟨q,c,hq,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro D hD hShape hFloor μ
  have hLow z (hz : z ∈ D) : -1 ≤ planarHeight z := by linarith [hFloor z hz]
  obtain ⟨x,hx,hxNorm,hA⟩ := initialRootAperture_anchor hD hShape.upper hη hηb hFloor
  refine ⟨(hLower hD hShape hLow x hx hxNorm).trans (measure_mono hA),?_,?_⟩
  · have h := (measure_mono (μ := μ) initialRootAperture_bounded).trans
      (hUpperRoot hD hShape.upper hLow 0 (by simp))
    exact h.trans (ENNReal.coe_le_coe.mpr
      ((le_max_left c₁ c₂).trans (le_max_left _ _)))
  · exact (hUpperBall hD hShape.upper hLow o le_rfl).trans (ENNReal.coe_le_coe.mpr
      ((le_max_right c₁ c₂).trans (le_max_left _ _)))

end
end ABG5.HighSeedReference
