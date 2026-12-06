module

public import ABG5.PhysicalFrozenGain
public import ABG5.PhysicalTerminalTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
First-generation physical reset supports bound the displacement from a frozen
phase to its repeated phase. The retained exterior balls give a vanishing
Brownian continuation error at the octadic coarse mesh.
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- A point of a marked reset support projects to its actual frozen
frontier disk, by at most the aperture times the physical cube side. -/
theorem MarkedResetFace.pyramid_frontier_shadow {d : ℕ}
    {F : Set (Ambient (d+1))} {Q : Set (Ambient d)}
    {pose : Ambient (d+1) ≃ᵢ Ambient (d+1)} {s A b : ℝ}
    (mark : MarkedResetFace F Q pose s A) (hA : 0 < A) (hb : 0 ≤ b)
    {y : Ambient (d+1)} (hy : y ∈ pose '' resetDoublePyramid Q b) :
    ∃ x ∈ frontier F, dist x y ≤ b*s := by
  obtain ⟨u, hu, rfl⟩ := hy
  have ht : |u (Fin.last d)| < b*resetWall Q u := hu
  have hQ : dropLast u ∈ Q := by
    by_contra h
    have hw : resetWall Q u = 0 := infDist_zero_of_mem h
    rw [hw, mul_zero] at ht
    exact (abs_nonneg _).not_gt ht
  refine ⟨pose (resetFrameFoot u),
    mark.disk u hQ _ (mem_ball_self (mul_pos hA mark.scale_pos)) (by simp), ?_⟩
  rw [pose.dist_eq]
  change dist (down u (u (Fin.last d))) u ≤ b*s
  rw [resetFrame_normal_dist]
  exact ht.le.trans (mul_le_mul_of_nonneg_left (mark.wall_le u hQ) hb)

/-- All descendants in the first-level support have the same bound. The
support need not be traversed generation by generation. -/
theorem frontier_shadow_of_marked_reset_cover {d : ℕ} {I : Type*}
    {F U : Set (Ambient (d+1))} (Q : I → Set (Ambient d))
    (pose : I → Ambient (d+1) ≃ᵢ Ambient (d+1)) (side clearance : I → ℝ)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hclear : ∀ i, 0 < clearance i) (hside : ∀ i, side i ≤ r)
    (hmark : ∀ i, MarkedResetFace F (Q i) (pose i) (side i) (clearance i))
    (hcover : U \ F ⊆ ⋃ i, pose i '' resetDoublePyramid (Q i) b) :
    ∀ y ∈ U, ∃ x ∈ closure F, dist x y ≤ b*r := by
  intro y hy
  by_cases hyF : y ∈ F
  · exact ⟨y, subset_closure hyF, by rw [dist_self]; positivity⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hy,hyF⟩)
  obtain ⟨x,hx,hd⟩ := (hmark i).pyramid_frontier_shadow (hclear i) hb hi
  exact ⟨x, frontier_subset_closure hx, hd.trans (mul_le_mul_of_nonneg_left (hside i) hb)⟩

theorem octadicCoarseSide_eq_resetSide (L : ℝ) (m : ℕ) :
    octadicCoarseSide L m =
      (L⁻¹ * resetOctadicSide m) * (8:ℝ)^⌊Real.sqrt (m : ℝ)⌋₊ := by
  rw [octadicCoarseSide, Real.rpow_add (by norm_num : (0:ℝ) < 8), Real.rpow_neg (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast, resetOctadicSide, inv_pow, mul_assoc]

theorem octadicCoarseSide_pos {L : ℝ} (hL : 0 < L) (m : ℕ) :
    0 < octadicCoarseSide L m := by
  rw [octadicCoarseSide_eq_resetSide]
  exact mul_pos (mul_pos (inv_pos.mpr hL) (resetOctadicSide_pos m)) (by positivity)

theorem tendsto_octadicCoarseSide_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (octadicCoarseSide L) atTop (𝓝 0) := by
  have hcast : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun m : ℕ ↦ (8:ℝ) ^ (-(m:ℝ)/2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun m : ℕ ↦ (m:ℝ)/2) atTop atTop := hcast.atTop_div_const (by norm_num)
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_atBot_of_base_gt_one 8 (by norm_num)).comp (tendsto_neg_atTop_atBot.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using he.const_mul L⁻¹)
    (Eventually.of_forall fun m ↦ (octadicCoarseSide_pos hL m).le) ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt (m:ℝ) ≤ (m:ℝ)/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m)]
  rw [octadicCoarseSide]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
  linarith [Nat.floor_le (Real.sqrt_nonneg (m:ℝ))]

/-- Any fixed shell expansion and initial multiplier fit inside the
coarse octadic enlargement, with an unbounded number of shells. -/
theorem exists_octadic_shell_counts {L G A : ℝ} (hL : 0 < L) (hG : 1 < G) :
    ∃ count : ℕ → ℕ, Tendsto count atTop atTop ∧
      ∀ᶠ m in atTop, (A * (L⁻¹ * resetOctadicSide m))*G^count m ≤ octadicCoarseSide L m := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)
  obtain ⟨J₀, hJ₀⟩ := (tendsto_atTop.mp hp (max A G)).exists
  let J := J₀+1
  have hJ : 0 < J := Nat.succ_pos _
  have hJ' : max A G ≤ (8:ℝ)^J :=
    hJ₀.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (Nat.le_succ _))
  let f (m : ℕ) := ⌊Real.sqrt (m : ℝ)⌋₊
  have hf : Tendsto f atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let count (m : ℕ) := (f m - J) / J
  refine ⟨count, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [(tendsto_atTop.mp hf (J*k+J))] with m hm
    apply (Nat.le_div_iff_mul_le hJ).mpr
    apply Nat.le_sub_of_add_le
    simpa [mul_comm] using hm
  filter_upwards [(tendsto_atTop.mp hf J)] with m hm
  have hcount : J * count m + J ≤ f m :=
    (Nat.add_le_add_right (Nat.mul_comm J (count m) ▸ Nat.div_mul_le_self (f m-J) J) J).trans
      (Nat.sub_add_cancel hm).le
  have hpow : A * G ^ count m ≤ (8:ℝ)^f m := calc
    _ ≤ (8:ℝ)^J * ((8:ℝ)^J)^count m := mul_le_mul
      ((le_max_left A G).trans hJ') (pow_le_pow_left₀ (by linarith) ((le_max_right A G).trans hJ') _)
      (by positivity) (by positivity)
    _ = (8:ℝ)^(J*count m+J) := by
      rw [pow_add (8:ℝ) (J*count m) J, pow_mul (8:ℝ) J (count m), mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcount
  rw [octadicCoarseSide_eq_resetSide, mul_comm A, mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by positivity [ (resetOctadicSide_pos m) ])

/-- The cap's frozen slice holes survive in the repeated open phase on
each tested shell. Brownian continuation from its actual frozen flux
has vanishing error at the octadic coarse mesh. -/
theorem exists_cap_planar_octadic_indexed_reset_displacement {n : ℕ} {ι : Type*} {I : ℕ → Type*}
    {a C b L : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hL : 0 < L) :
    ∃ e : ℕ → ENNReal, Tendsto e atTop (𝓝 0) ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (_hU : ∀ m, IsOpen (U m))
        (Q : ∀ m, I m → Set (Ambient (n+1)))
        (pose : ∀ m, I m → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1))
        (side clearance : ∀ m, I m → ℝ)
        (_hclear : ∀ m i, 0 < clearance m i)
        (_hside : ∀ m i, side m i ≤ L⁻¹ * resetOctadicSide m)
        (_hmark : ∀ m i, MarkedResetFace (F m).domain (Q m i) (pose m i)
          (side m i) (clearance m i))
        (_hcover : ∀ m, U m \ (F m).domain ⊆ ⋃ i, pose m i '' resetDoublePyramid (Q m i) b),
        ∀ᶠ m in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F m).isOpen_domain,
          harmonicMeasure (U m) x {y | octadicCoarseSide L m < dist y x} ≤ e m := by
  let β := min a (2/9)/(1+C)
  have hβ : 0 < β := div_pos (lt_min ha (by norm_num)) (by positivity)
  obtain ⟨G, hG, θ, _, hθ, hShell⟩ := exteriorBall_exit_displacement_of_ae_finite
    (n := (n+1)+1) (by omega) (show 0 < β/2 by positivity)
  let A := 1+2*b/β
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨count, hcount, hMesh⟩ := exists_octadic_shell_counts (A := A) hL hG
  refine ⟨fun m ↦ θ^count m, (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hcount, ?_⟩
  intro F U hU Q pose side clearance hclear hside hmark hcover
  filter_upwards [hMesh] with m hMesh'
  let r₀ := L⁻¹ * resetOctadicSide m
  let r := A*r₀
  have hr₀ : 0 < r₀ := mul_pos (inv_pos.mpr hL) (resetOctadicSide_pos m)
  have hr : 0 < r := mul_pos hA hr₀
  have hsmall : b*r₀ ≤ β*r/2 := by
    have hEq : β*A = β+2*b := by dsimp [A]; field_simp
    calc
      _ ≤ (β/2+b)*r₀ := mul_le_mul_of_nonneg_right (by linarith) hr₀.le
      _ = _ := by dsimp [r]; nlinarith only [congrArg (fun t : ℝ ↦ t*r₀) hEq]
  have hshadow := frontier_shadow_of_marked_reset_cover (Q m) (pose m) (side m) (clearance m)
    hb hr₀.le (hclear m) (hside m) (hmark m) (hcover m)
  let i := (Fin.last n).castSucc
  have hfin : FiniteExits (U m) := by
    apply finiteExits_of_lower_coordinate i (a := -(F m).radius-b*r₀)
    have hclosed : closure (F m).domain ⊆ {x | -(F m).radius ≤ x i} :=
      closure_minimal (F m).lower_coordinate
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
    intro y hy
    obtain ⟨z,hz,hd⟩ := hshadow y hy
    have hcoord : |z i-y i| ≤ dist z y := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le z y i
    have hz' : -(F m).radius ≤ z i := hclosed hz
    linarith [hz', (le_abs_self (z i-y i)).trans (hcoord.trans hd)]
  filter_upwards [capPlanarEntranceMeasure_ae_frontier (F m).isOpen_domain
    (fun _ hx ↦ Or.inl hx) (F m).lower_coordinate] with x hx
  by_cases hxU : x ∈ U m
  · have holes : HoleScales (U m) x (β/2) r G (count m) :=
      hole_scales_of_shadow hβ.le hr.le hG.le _ ((F m).hole_scales ha.le ha₁ x hx hr hG.le _) hsmall hshadow
    apply (measure_mono (t := (closedBall x (r*G^count m))ᶜ) ?_).trans
      (hShell (hU m) hfin hr ⟨hxU,mem_ball_self hr⟩ _ holes)
    intro y hy hy'
    exact (show octadicCoarseSide L m < dist y x from hy).not_ge
      ((mem_closedBall.mp hy').trans hMesh')
  · have hset : MeasurableSet {y : Ambient ((n+1)+1) | octadicCoarseSide L m < dist y x} :=
      measurableSet_lt measurable_const (measurable_id.dist measurable_const)
    rw [harmonicMeasure_of_notMem (hU m) hxU, Measure.dirac_apply' _ hset]
    simp [(octadicCoarseSide_pos hL m).le.not_gt]

/-- Fixed-alphabet specialization of the physical displacement estimate. -/
theorem exists_cap_planar_octadic_reset_displacement {n : ℕ} {ι I : Type*}
    {a C b L : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hL : 0 < L) :
    ∃ e : ℕ → ENNReal, Tendsto e atTop (𝓝 0) ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (_hU : ∀ m, IsOpen (U m))
        (Q : ℕ → I → Set (Ambient (n+1)))
        (pose : ℕ → I → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1))
        (side clearance : ℕ → I → ℝ)
        (_hclear : ∀ m i, 0 < clearance m i)
        (_hside : ∀ m i, side m i ≤ L⁻¹ * resetOctadicSide m)
        (_hmark : ∀ m i, MarkedResetFace (F m).domain (Q m i) (pose m i)
          (side m i) (clearance m i))
        (_hcover : ∀ m, U m \ (F m).domain ⊆ ⋃ i, pose m i '' resetDoublePyramid (Q m i) b),
        ∀ᶠ m in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F m).isOpen_domain,
          harmonicMeasure (U m) x {y | octadicCoarseSide L m < dist y x} ≤ e m :=
  exists_cap_planar_octadic_indexed_reset_displacement (ι := ι) (I := fun _ ↦ I)
    ha ha₁ hC hb hL

/-- Transfer frozen grid concentration to the normalized repeated root.
The continuation hypothesis is discharged by the actual marked terminal
supports at the octadic mesh. -/
theorem uniform_capDoublePyramid_octadic_reset_root_lists {n : ℕ} {ι I : Type*}
    {a C bReset L K M τ H R r : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset) (hL : 0 < L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (hU : ∀ m, IsOpen (U m)) (_hsub : ∀ m, (F m).domain ⊆ U m)
        (_hShape : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain))
        (_hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last n).castSucc)
        (_hThin : ∀ m, doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ⊆
          closedThinPyramid o ell b')
        (_hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b),
      let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
      ∀ (Q : ℕ → I → Set (Ambient (n+1)))
        (pose : ℕ → I → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1))
        (side clearance : ℕ → I → ℝ)
        (_hclear : ∀ m i, 0 < clearance m i)
        (_hside : ∀ m i, side m i ≤ L⁻¹ * resetOctadicSide m)
        (_hmark : ∀ m i, MarkedResetFace (F m).domain (Q m i) (pose m i)
          (side m i) (clearance m i))
        (_hcover : ∀ m, U m \ (F m).domain ⊆ ⋃ i, pose m i '' resetDoublePyramid (Q m i) bReset)
        (_hparent : ∀ m i, pose m i '' resetDoublePyramid (Q m i) bReset ⊆ B)
        (k : ℕ → ℕ)
        {δ ε : ENNReal} (_hε : δ < ε * ((c/2 : ℝ≥0) : ENNReal))
        (_hOld : ∀ᶠ m in atTop, ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k m * 3^((n+1)+1) →
          capPlanarEntranceMeasure (F m).isOpen_domain (B ∩ cellEvent (octadicCoarseSide L m) T) ≤ δ),
      ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
        capPlanarEntranceMeasure (hU m) (B ∩ cellEvent (octadicCoarseSide L m) S) /
          capPlanarEntranceMeasure (hU m) B < ε := by
  obtain ⟨c, hc, hLists⟩ := uniform_capDoublePyramid_repeated_root_lists
    (n := n) (ι := ι) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr o hell hb' hbb
  obtain ⟨e, he, hMove⟩ := exists_cap_planar_octadic_reset_displacement
    (n := n) (ι := ι) (I := I) ha ha₁ hC hbReset hL
  refine ⟨c, hc, ?_⟩
  intro F U hU hsub hShape hLower hThin hAnchor B Q pose side clearance hclear hside hmark hcover
    hparent k δ ε hε hOld
  have hFoot (m : ℕ) : U m \ (F m).domain ⊆ B := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover m hy)
    exact hparent m i hi
  exact hLists F U hU hsub hShape hLower hThin hAnchor hFoot (octadicCoarseSide L)
    (octadicCoarseSide_pos hL) (tendsto_octadicCoarseSide_zero hL) k e he
    (hMove F U hU Q pose side clearance hclear hside hmark hcover) hε hOld

end

end ABG5
