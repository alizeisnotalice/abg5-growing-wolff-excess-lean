module

public import ABG5.InitialAttenuationFrame
public import ABG5.ActualFrameWhitneyTail

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}


private theorem initialMass_frameFullCenter_mem {b : Box (Fin d)} {s : ℝ} (hs : 0 < s)
    (hFull : ∀ i, b.width i = s) :
    (frameFullCenter b s).ofLp ∈ frameInterior b := by
  intro i
  change b.corner i < b.corner i + s/2 ∧
    b.corner i + s/2 < b.corner i + b.width i
  rw [hFull i]
  constructor <;> linarith

private theorem initialMass_ball_subset_frameCylinder {b : Box (Fin d)} {s : ℝ}
    (hFull : ∀ i, b.width i = s) {z : Ambient (d+1)}
    (hz : dropLast z = frameFullCenter b s) :
    ball z (s/4) ⊆ frameCylinder b := by
  intro x hx i
  have hs : dist x z < s/4 := hx
  have hcoord : z i.castSucc = b.corner i + s/2 :=
    congrArg (fun p : Ambient d => p i) hz
  have hd := (PiLp.dist_apply_le x z i.castSucc).trans_lt hs
  rw [Real.dist_eq, hcoord, abs_lt] at hd
  change b.corner i < x i.castSucc ∧ x i.castSucc < b.corner i + b.width i
  rw [hFull i]
  have hs' := dist_nonneg.trans_lt hs
  constructor <;> linarith

private theorem initialMass_dist_le_horizontal_add_height (x y : Ambient (d+1)) :
    dist x y ≤ dist (dropLast x) (dropLast y) + |planarHeight x - planarHeight y| := by
  have hs : dist x y ^ 2 =
      dist (dropLast x) (dropLast y) ^ 2 + |planarHeight x - planarHeight y| ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, planarHeight]
    rfl
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := dropLast x) (y := dropLast y),
    abs_nonneg (planarHeight x - planarHeight y),
    mul_nonneg (dist_nonneg (x := dropLast x) (y := dropLast y))
      (abs_nonneg (planarHeight x - planarHeight y))]

private def initialMass_WallOrigin (i : Fin d) (wall : ℝ) : Ambient (d+1) :=
  horizontalLayer 0 (EuclideanSpace.single i wall)

/-- A horizontal wall strip and its height bound give one literal
codimension-two affine tube in the ambient Euclidean metric. -/
private theorem initialMass_infDist_frameWall_le (x : Ambient (d+1)) (i : Fin d) (wall : ℝ) :
    infDist x (pyramidWallEdge (initialMass_WallOrigin i wall) 0 i true) ≤
      |x i.castSucc - wall| + |planarHeight x| := by
  let a := x i.castSucc - wall
  let t := planarHeight x
  let y := x - (EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last d) t)
  have hine : i.castSucc ≠ Fin.last d := by
    intro he
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  have hLast : (initialMass_WallOrigin i wall) (Fin.last d) = 0 := horizontalLayer_height _ _
  have hCoord : (initialMass_WallOrigin i wall) i.castSucc = wall := by
    simp [initialMass_WallOrigin, horizontalLayer, EuclideanSpace.single, Fin.snoc_castSucc]
  have hy : y ∈ pyramidWallEdge (initialMass_WallOrigin i wall) 0 i true := by
    rw [mem_pyramidWallEdge_iff, hLast, hCoord]
    constructor <;> simp [y, a, t, planarHeight, PiLp.sub_apply, PiLp.add_apply,
      EuclideanSpace.single, hine, hine.symm]
  calc
    _ ≤ dist x y := infDist_le_dist_of_mem hy
    _ = ‖EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last d) t‖ := by
      rw [dist_eq_norm, show x-y = EuclideanSpace.single i.castSucc a +
        EuclideanSpace.single (Fin.last d) t by simp [y]]
    _ ≤ _ := by
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, a, t] using
        norm_add_le (EuclideanSpace.single i.castSucc a) (EuclideanSpace.single (Fin.last d) t)

private theorem initialMass_horizontal_dist_le {b : Box (Fin d)} {s : ℝ} (hs : 0 < s)
    (hWidth : ∀ i, b.width i = s) {x z : Ambient (d+1)}
    (hx : x ∈ frameCylinder b) (hz : z ∈ frameCylinder b) :
    dist (dropLast x) (dropLast z) ≤ s*Real.sqrt d := by
  have hd (i : Fin d) : dist ((dropLast x) i) ((dropLast z) i) ≤ s := by
    have hxi := hx i
    have hzi := hz i
    change b.corner i < (dropLast x) i ∧ (dropLast x) i < b.corner i+b.width i at hxi
    change b.corner i < (dropLast z) i ∧ (dropLast z) i < b.corner i+b.width i at hzi
    rw [hWidth i] at hxi hzi
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hxi.1, hxi.2, hzi.1, hzi.2]
  rw [PiLp.dist_eq_of_L2]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, s^2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hd i) _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs.le]
      ring

variable {n : ℕ}


variable {n : ℕ}

theorem initialRootBox_pitch : pitch (initialRootBox (n+1)) = 1 :=
  Finset.inf'_eq_of_forall _ _ (by intros; rfl)

theorem initialRoot_planar_flux_pos_finite {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (shape : OutwardPhaseModels (n+1) K M τ D) :
    let mass := planarEntranceMeasure hD (frameCylinder (initialRootBox (n+1)))
    0 < mass ∧ mass < ∞ := by
  obtain ⟨floor, hFloor⟩ := shape.lower
  have hLower : ∀ z ∈ D, -(-floor) ≤ planarHeight z := by simpa only [neg_neg] using hFloor
  let b := initialRootBox (n+1)
  obtain ⟨z, hz, hCenter⟩ := exists_frontier_on_frame_vertical hD shape.upper hFloor
    (frameFullCenter b 1)
  have hInner : ball z (1/4) ⊆ frameCylinder b :=
    initialMass_ball_subset_frameCylinder (fun _ => rfl) hCenter
  obtain ⟨_, _, hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  exact ⟨((hDouble hD shape.connected shape.upper hLower shape.localModels z hz
    (1/4) (by positivity)).1).trans_le (measure_mono hInner),
    frameCylinder_planarFlux_lt_top hD shape.upper hLower b⟩

theorem initialFrameCylinder_subset_root {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (m : InitialFrameMask d) :
    frameCylinder (initialFrameBox x m) ⊆ frameCylinder (initialRootBox d) := by
  intro z hz
  have hi : (dropLast z).ofLp ∈ ⋃ m : InitialFrameMask d,
      frameInterior (initialFrameBox x m) := mem_iUnion.mpr ⟨m, hz⟩
  rw [initialFrameBox_cover hx] at hi
  exact hi.1

theorem initialFrameBox_pitch_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (m : InitialFrameMask (n+1)) : pitch (initialFrameBox x m) ≤ 1 := by
  let i : Fin (n+1) := 0
  refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
  rw [initialFrameBox_width]
  split_ifs
  · exact hx.2
  · dsimp [initialFrameOffset]
    linarith [hx.1]

theorem initialFrameCylinder_eq_empty_of_pitch_zero {x : ℝ} (m : InitialFrameMask (n+1))
    (h : ¬ 0 < pitch (initialFrameBox x m)) : frameCylinder (initialFrameBox x m) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hz => h (initialFrameBox_positive_of_interior hz)

/-- Uniform root mass control for an initial thin rectangular box. One
coordinate attaining the pitch gives a literal affine strip and the
height envelope turns it into an ambient codimension-two tube. -/
theorem uniform_initialFrameBox_planar_flux {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (_hRoot : FrameHeightEnvelope D η (initialRootBox (n+1)))
        {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) (m : InitialFrameMask (n+1))
        (_hHeight : FrameHeightEnvelope D η (initialFrameBox x m)),
        planarEntranceMeasure hD (frameCylinder (initialFrameBox x m)) ≤
          ENNReal.ofReal (C*(pitch (initialFrameBox x m))^γ) *
            planarEntranceMeasure hD (frameCylinder (initialRootBox (n+1))) := by
  obtain ⟨T, γ, hT, hγ, hTube⟩ :=
    uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨Q, hQ, hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  let R := Real.sqrt (n+1 : ℕ)+2*η+2
  have hR : 0 < R := by dsimp [R]; positivity
  have hηR : 1+η < R := by dsimp [R]; linarith [Real.sqrt_nonneg (n+1 : ℕ)]
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8*R) (show (1:ℝ) < 2 by norm_num)
  let B := Q^J
  have hB : 0 < B := pow_pos hQ J
  refine ⟨T*B, γ, mul_pos hT hB, hγ, ?_⟩
  intro D hD shape hRoot x hx m hHeight
  let c := initialFrameBox x m
  let s := pitch c
  let b := initialRootBox (n+1)
  let μ := planarEntranceMeasure hD
  by_cases hs : 0 < s
  swap
  · rw [initialFrameCylinder_eq_empty_of_pitch_zero m hs, measure_empty]
    exact zero_le
  have hs₁ : s ≤ 1 := initialFrameBox_pitch_le_one hx m
  let δ := (1+η)*s/R
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ ≤ s := by
    rw [show δ = ((1+η)/R)*s by dsimp [δ]; ring]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hR).mpr hηR.le) hs.le
  have hδ₁ : δ < 1 := by
    apply (div_lt_one hR).mpr
    exact (mul_le_of_le_one_right (by positivity) hs₁).trans_lt hηR
  obtain ⟨floor, hFloor⟩ := shape.lower
  obtain ⟨z, hz, hCenter⟩ := exists_frontier_on_frame_vertical hD shape.upper hFloor
    (frameFullCenter b 1)
  have hWidth (i : Fin (n+1)) : b.width i = 1 := rfl
  have hzB : z ∈ frameCylinder b := by
    change (dropLast z).ofLp ∈ frameInterior b
    rw [hCenter]
    exact initialMass_frameFullCenter_mem zero_lt_one hWidth
  have hInner : ball z (1/4) ⊆ frameCylinder b :=
    initialMass_ball_subset_frameCylinder hWidth hCenter
  have hLower : ∀ y ∈ D, -(-floor) ≤ planarHeight y := by simpa only [neg_neg] using hFloor
  let _ := (planarEntranceMeasure_distributionalFlux hD shape.upper hLower).1
  have hIter (l : ℕ) :
      μ (ball z ((2:ℝ)^l*(1/4))) ≤ (ENNReal.ofReal Q)^l * μ (ball z (1/4)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ', mul_assoc (2:ℝ), mul_assoc]
      exact ((hDouble hD shape.connected shape.upper hLower shape.localModels z hz
        ((2:ℝ)^l*(1/4)) (by positivity)).2).trans (mul_le_mul_right ih _)
  have hBigRadius : 2*R ≤ (2:ℝ)^J*(1/4) := by linarith
  have hBound : μ (ball z (2*R)) ≤ ENNReal.ofReal B * μ (frameCylinder b) := by
    rw [show B = Q^J from rfl, ENNReal.ofReal_pow hQ.le]
    exact ((measure_mono (ball_subset_ball hBigRadius)).trans (hIter J)).trans
      (mul_le_mul_right (measure_mono hInner) _)
  obtain ⟨i, w, hStrip⟩ := initialFrameBox_subset_pitch_strip x m
  let edge : Set (Ambient ((n+1)+1)) := pyramidWallEdge (initialMass_WallOrigin i w) 0 i true
  have hCover : frameCylinder c ∩ frontier D ⊆ entryTube edge (δ*R) ∩ ball z R := by
    intro y hy
    have hyB := initialFrameCylinder_subset_root hx m hy.1
    have hVertY := hRoot y ⟨hy.2, hyB⟩
    have hVertZ := hRoot z ⟨hz, hzB⟩
    rw [initialRootBox_pitch] at hVertY hVertZ
    have hDist := initialMass_dist_le_horizontal_add_height y z
    have hProj := initialMass_horizontal_dist_le zero_lt_one hWidth hyB hzB
    have hAbs := abs_sub (planarHeight y) (planarHeight z)
    refine ⟨?_, ?_⟩
    · change infDist y edge < δ*R
      rw [show δ*R = (1+η)*s from div_mul_cancel₀ _ hR.ne']
      have hStrip' : |y i.castSucc-w| < s := hStrip hy.1
      have hHeight' : |planarHeight y| ≤ η*s := hHeight y ⟨hy.2, hy.1⟩
      exact (initialMass_infDist_frameWall_le y i w).trans_lt
        (by linarith)
    · change dist y z < R
      dsimp [R]
      linarith
  have hFin : μ (entryTube edge (δ*R) ∩ ball z R) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have he : pyramidWallOrigin (initialMass_WallOrigin i w) 0 i true = initialMass_WallOrigin i w := by
    simp [pyramidWallOrigin, EuclideanSpace.single]
  have hReal : μ.real (entryTube edge (δ*R) ∩ ball z R) ≤ T*δ^γ*μ.real (ball z (2*R)) := by
    simpa only [edge, pyramidWallEdge, he] using
      hTube hD shape (pyramidWallDirection i) (pyramidWallDirection_codim i)
        (initialMass_WallOrigin i w) z R hR δ hδ hδ₁
  have hFlux := ENNReal.ofReal_le_ofReal hReal
  rw [ofReal_measureReal hFin, ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ),
    ofReal_measureReal measure_ball_lt_top.ne] at hFlux
  have hSupport : μ (frameCylinder c) = μ (frameCylinder c ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD shape.upper hLower).mono
      (fun _ hy => ⟨fun h => ⟨h, hy⟩, And.left⟩))
  change μ (frameCylinder c) ≤ ENNReal.ofReal ((T*B)*s^γ) * μ (frameCylinder b)
  rw [hSupport]
  refine ((measure_mono hCover).trans hFlux).trans ((mul_le_mul_right hBound _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hpow := Real.rpow_le_rpow hδ.le hδs hγ.le
  nlinarith [mul_le_mul_of_nonneg_right hpow (mul_nonneg hT.le hB.le)]

/-- A finite set of affine edges controls the actual flux of any small
piece inside the full cube, uniformly in the affine anchors and the side. -/
theorem uniform_frameCylinder_affine_tail {K M τ η L : ℝ} (I : Type*) [Fintype I]
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hL : 0 < L) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) {s : ℝ} (_hs : 0 < s) (_hWidth : ∀ i, b.width i = s)
        (_hHeight : FrameHeightEnvelope D η b)
        {u : ℝ} (S : Set (Ambient ((n+1)+1))) (_hu : 0 < u) (_hContain : S ⊆ frameCylinder b)
        (V : I → Submodule ℝ (Ambient ((n+1)+1))) (o : I → Ambient ((n+1)+1))
        (_hCodim : ∀ j, 2 ≤ Module.finrank ℝ (V j)ᗮ)
        (_hClose : ∀ y ∈ S, ∃ j, infDist y {p | p-o j ∈ V j} < L*u),
        planarEntranceMeasure hD S ≤
          ENNReal.ofReal (C*(u/s)^γ)*planarEntranceMeasure hD (frameCylinder b) := by
  obtain ⟨T, γ, hT, hγ, hTube⟩ :=
    uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨Q, hQ, hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  let E := L + Real.sqrt (n+1 : ℕ) + 2*η + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hLE : L ≤ E := by dsimp [E]; linarith [Real.sqrt_nonneg (n+1 : ℕ)]
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8*E) (show (1:ℝ) < 2 by norm_num)
  let B : ℝ := Q^J
  have hB : 0 < B := pow_pos hQ J
  let C : ℝ := (Fintype.card I : ℝ)*T*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1, γ, by linarith, hγ, ?_⟩
  intro D hD hShape b s hs hWidth hHeight u S hu hContain V o hCodim hClose
  let μ := planarEntranceMeasure hD
  by_cases huSide : u < s
  swap
  · apply (measure_mono hContain).trans
    have hh : 1 ≤ (C+1)*(u/s)^γ := by
      have hp := Real.one_le_rpow ((one_le_div hs).mpr (le_of_not_gt huSide)) hγ.le
      nlinarith
    simpa only [ENNReal.ofReal_one, one_mul] using
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hh) (μ (frameCylinder b))
  let R := E*s
  let r := L*u
  let δ := r/R
  have hR : 0 < R := mul_pos hE hs
  have hδ : 0 < δ := div_pos (mul_pos hL hu) hR
  have hδBound : δ ≤ u/s := by
    change L*u/(E*s) ≤ u/s
    rw [mul_div_mul_comm]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hE).mpr hLE)
      (div_nonneg hu.le hs.le)
  have hδ₁ : δ < 1 := hδBound.trans_lt ((div_lt_one hs).mpr huSide)
  obtain ⟨floor, hFloor⟩ := hShape.lower
  obtain ⟨z, hz, hCenter⟩ := exists_frontier_on_frame_vertical hD hShape.upper hFloor
    (frameFullCenter b s)
  have hzB : z ∈ frameCylinder b := by
    change (dropLast z).ofLp ∈ frameInterior b
    rw [hCenter]
    exact initialMass_frameFullCenter_mem hs hWidth
  have hPitch : pitch b = s := by
    unfold pitch
    exact Finset.inf'_eq_of_forall _ _ (fun i _ => hWidth i)
  have hInner : ball z (s/4) ⊆ frameCylinder b :=
    initialMass_ball_subset_frameCylinder hWidth hCenter
  have hOuter : frameCylinder b ∩ frontier D ⊆ ball z R := by
    intro x hx
    have hHx := hHeight x ⟨hx.2, hx.1⟩
    have hHz := hHeight z ⟨hz, hzB⟩
    rw [hPitch] at hHx hHz
    change dist x z < E*s
    calc
      _ ≤ dist (dropLast x) (dropLast z) + |planarHeight x - planarHeight z| :=
        initialMass_dist_le_horizontal_add_height _ _
      _ ≤ s*Real.sqrt (n+1 : ℕ) + 2*η*s :=
        add_le_add (initialMass_horizontal_dist_le hs hWidth hx.1 hzB)
          (by linarith [abs_sub (planarHeight x) (planarHeight z)])
      _ < E*s := by dsimp [E]; nlinarith
  have hLower : ∀ x ∈ D, -(-floor) ≤ planarHeight x := by simpa only [neg_neg] using hFloor
  let _ := (planarEntranceMeasure_distributionalFlux hD hShape.upper hLower).1
  have hIter (l : ℕ) :
      μ (ball z ((2:ℝ)^l*(s/4))) ≤ (ENNReal.ofReal Q)^l * μ (ball z (s/4)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ', mul_assoc (2:ℝ), mul_assoc]
      exact ((hDouble hD hShape.connected hShape.upper hLower hShape.localModels z hz
        ((2:ℝ)^l*(s/4)) (by positivity)).2).trans (mul_le_mul_right ih _)
  have hBigRadius : 2*R ≤ (2:ℝ)^J*(s/4) := by
    have hh := mul_le_mul_of_nonneg_right hJ.le (show 0 ≤ s/4 by positivity)
    dsimp [R]
    linarith
  have hBound : μ (ball z (2*R)) ≤ ENNReal.ofReal B * μ (frameCylinder b) := by
    rw [show B = Q^J from rfl, ENNReal.ofReal_pow hQ.le]
    exact ((measure_mono (ball_subset_ball hBigRadius)).trans (hIter J)).trans
      (mul_le_mul_right (measure_mono hInner) _)
  let edge (j : I) : Set (Ambient ((n+1)+1)) := {y | y-o j ∈ V j}
  let region (j : I) := entryTube (edge j) (δ*R) ∩ ball z R
  have hRegion (j : I) :
      μ (region j) ≤ ENNReal.ofReal (T*(u/s)^γ*B) * μ (frameCylinder b) := by
    have hFin : μ (region j) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
    have hReal : μ.real (region j) ≤ T*δ^γ*μ.real (ball z (2*R)) :=
      hTube hD hShape (V j) (hCodim j) (o j) z R hR δ hδ hδ₁
    have hFlux := ENNReal.ofReal_le_ofReal hReal
    rw [ofReal_measureReal hFin, ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ),
      ofReal_measureReal measure_ball_lt_top.ne] at hFlux
    refine hFlux.trans ((mul_le_mul_right hBound _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le hδBound hγ.le) hT.le) hB.le)) _
  have hCover : S ∩ frontier D ⊆ ⋃ j : I, region j := by
    intro y hy
    obtain ⟨j, hNear⟩ := hClose y hy.1
    refine mem_iUnion.mpr ⟨j, ?_, hOuter ⟨hContain hy.1, hy.2⟩⟩
    change infDist y (edge j) < δ*R
    rw [show δ*R = r by exact div_mul_cancel₀ r hR.ne']
    exact hNear
  have hSupport : μ S = μ (S ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hLower).mono
      (fun _ hx ↦ ⟨fun hy ↦ ⟨hy, hx⟩, And.left⟩))
  change μ S ≤ ENNReal.ofReal ((C+1)*(u/s)^γ) * μ (frameCylinder b)
  rw [hSupport]
  calc
    _ ≤ μ (⋃ j : I, region j) := measure_mono hCover
    _ ≤ ∑' j : I, μ (region j) := measure_iUnion_le _
    _ ≤ ∑' _ : I, ENNReal.ofReal (T*(u/s)^γ*B)*μ (frameCylinder b) :=
      tsum_le_tsum hRegion
    _ = ENNReal.ofReal (C*(u/s)^γ) * μ (frameCylinder b) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 2
      dsimp [C]
      ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (div_nonneg hu.le hs.le) _))) _

end

end ABG5
