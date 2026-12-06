module

public import ABG5.OctadicResetDisplacement

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The pure sweep supplies exterior holes and the initial flux. The actual
marked phase can include a collar witness inside a buffered exception. -/
theorem exists_cap_planar_octadic_displacement_off_exception {n : ℕ} {ι : Type*}
    {a C b L : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hL : 0 < L) :
    ∃ e : ℕ → ENNReal, Tendsto e atTop (𝓝 0) ∧
      ∀ {I : ℕ → Type*} (F : ℕ → FrozenCapArray n ι a C)
        (V U W E : ℕ → Set (Ambient ((n+1)+1))) (hU : ∀ m, IsOpen (U m))
        (hFinite : ∀ m, FiniteExits (U m)) (hClosed : ∀ m, IsClosed (W m))
        (hExceptional : ∀ m, V m \ (F m).domain ⊆ W m)
        {gap : ℝ} (hGap : 0 < gap)
        (hBuffer : ∀ m x, x ∉ E m → ∀ z ∈ W m, gap ≤ dist z x)
        (Q : ∀ m, I m → Set (Ambient (n+1)))
        (pose : ∀ m, I m → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1))
        (side clearance : ∀ m, I m → ℝ)
        (hClear : ∀ m i, 0 < clearance m i)
        (hSide : ∀ m i, side m i ≤ L⁻¹ * resetOctadicSide m)
        (hMark : ∀ m i, MarkedResetFace (V m) (Q m i) (pose m i) (side m i) (clearance m i))
        (hCover : ∀ m, U m \ V m ⊆ ⋃ i, pose m i '' resetDoublePyramid (Q m i) b),
        ∀ᶠ m in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F m).isOpen_domain,
          x ∉ E m → harmonicMeasure (U m) x {y | octadicCoarseSide L m < dist y x} ≤ e m := by
  let β := min a (2/9)/(1+C)
  have hβ : 0 < β := div_pos (lt_min ha (by norm_num)) (by positivity)
  have hβ₁ : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+C)).mpr
    linarith only [min_le_left a (2/9:ℝ),ha₁,hC]
  obtain ⟨G, hG, θ, _, hθ, hShell⟩ := exteriorBall_exit_displacement_of_ae_finite
    (n := (n+1)+1) (by omega) (show 0 < β/2 by positivity)
  let A := 1+2*b/β
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨count, hcount, hMesh⟩ := exists_octadic_shell_counts (A := A) hL hG
  refine ⟨fun m ↦ θ^count m, (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hcount, ?_⟩
  intro I F V U W E hU hFinite hClosed hExceptional gap hGap hBuffer
    Q pose side clearance hClear hSide hMark hCover
  have hClosure (m : ℕ) : closure (V m) ⊆ closure (F m).domain ∪ W m := by
    rw [← (hClosed m).closure_eq, ← closure_union]
    apply closure_mono
    intro z hz
    by_cases hf : z ∈ (F m).domain
    · exact Or.inl hf
    · exact Or.inr (hExceptional m ⟨hz,hf⟩)
  filter_upwards [hMesh, (tendsto_octadicCoarseSide_zero hL).eventually_lt_const
    (show 0 < gap/3 by positivity)] with m hMesh' hGap'
  let s := octadicCoarseSide L m
  let r₀ := L⁻¹ * resetOctadicSide m
  let r := A*r₀
  have hs : 0 < s := octadicCoarseSide_pos hL m
  have hr₀ : 0 < r₀ := mul_pos (inv_pos.mpr hL) (resetOctadicSide_pos m)
  have hr : 0 < r := mul_pos hA hr₀
  have hr_le : r ≤ s := calc
    r ≤ r*G^count m := le_mul_of_one_le_right hr.le (one_le_pow₀ hG.le)
    _ ≤ s := hMesh'
  have hsmall : b*r₀ ≤ β*r/2 := by
    have hEq : β*A = β+2*b := by dsimp [A]; field_simp
    calc
      _ ≤ (β/2+b)*r₀ := mul_le_mul_of_nonneg_right (by linarith) hr₀.le
      _ = _ := by dsimp [r]; nlinarith only [congrArg (fun t : ℝ ↦ t*r₀) hEq]
  have hshadow := frontier_shadow_of_marked_reset_cover (Q m) (pose m) (side m) (clearance m)
    hb hr₀.le (hClear m) (hSide m) (hMark m) (hCover m)
  filter_upwards [capPlanarEntranceMeasure_ae_frontier (F m).isOpen_domain
    (fun _ hx ↦ Or.inl hx) (F m).lower_coordinate] with x hx hxe
  by_cases hxU : x ∈ U m
  · have hLocalShadow : ∀ y ∈ U m ∩ ball x (2*s),
        ∃ z ∈ closure (F m).domain, dist z y ≤ b*r₀ := by
      rintro y ⟨hyU,hynear⟩
      obtain ⟨z,hz,hd⟩ := hshadow y hyU
      have hd' : dist z y ≤ s/2 := hd.trans (hsmall.trans (by
        have := mul_le_mul_of_nonneg_right hβ₁ hr.le
        linarith))
      have hzDist : dist z x < gap := by
        have hTri := dist_triangle z y x
        have hyDist := mem_ball.mp hynear
        change s < gap/3 at hGap'
        linarith
      exact ⟨z,(hClosure m hz).resolve_right
        (fun hzW ↦ (hBuffer m x hxe z hzW).not_gt hzDist),hd⟩
    have hLocalHoles : HoleScales (U m ∩ ball x (2*s)) x (β/2) r G (count m) :=
      hole_scales_of_shadow hβ.le hr.le hG.le _ ((F m).hole_scales ha.le ha₁ x hx hr hG.le _)
        hsmall hLocalShadow
    have holes : HoleScales (U m) x (β/2) r G (count m) := by
      intro j hj
      obtain ⟨z,hz,hzBall⟩ := hLocalHoles j hj
      have hjScale : r*G^j ≤ s :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG.le hj.le) hr.le).trans hMesh'
      refine ⟨z,hz,fun y hy hyU ↦ hzBall hy ⟨hyU,mem_ball.mpr ?_⟩⟩
      have hy' := mem_ball.mp hy
      have hRadius : (β/2)*(r*G^j) ≤ s/2 := by
        have h := mul_le_mul_of_nonneg_right hβ₁ (show 0 ≤ r*G^j by positivity)
        nlinarith only [h,hjScale]
      linarith only [dist_triangle y z x,hy',hz,hjScale,hRadius,hs]
    apply (measure_mono (t := (closedBall x (r*G^count m))ᶜ) ?_).trans
      (hShell (hU m) (hFinite m) hr ⟨hxU,mem_ball_self hr⟩ _ holes)
    intro y hy hy'
    exact (show s < dist y x from hy).not_ge ((mem_closedBall.mp hy').trans hMesh')
  · have hset : MeasurableSet {y : Ambient ((n+1)+1) | octadicCoarseSide L m < dist y x} :=
      measurableSet_lt measurable_const (measurable_id.dist measurable_const)
    rw [harmonicMeasure_of_notMem (hU m) hxU, Measure.dirac_apply' _ hset]
    simp [(octadicCoarseSide_pos hL m).le.not_gt]

end

end ABG5
