module

public import ABG5.FrameWhitneyGeometry
public import ABG5.FrameWhitneyMass

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem whitney_frameFullCenter_mem {b : Box (Fin d)} {s : ℝ} (hs : 0 < s)
    (hFull : ∀ i, b.width i = s) :
    (frameFullCenter b s).ofLp ∈ frameInterior b := by
  intro i
  change b.corner i < b.corner i + s/2 ∧
    b.corner i + s/2 < b.corner i + b.width i
  rw [hFull i]
  constructor <;> linarith

private theorem whitney_ball_subset_frameCylinder {b : Box (Fin d)} {s : ℝ}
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

private theorem whitney_dist_le_horizontal_add_height (x y : Ambient (d+1)) :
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

private def whitneyWallOrigin (i : Fin d) (wall : ℝ) : Ambient (d+1) :=
  horizontalLayer 0 (EuclideanSpace.single i wall)

/-- A horizontal wall strip and its height bound give one literal
codimension-two affine tube in the ambient Euclidean metric. -/
private theorem whitney_infDist_frameWall_le (x : Ambient (d+1)) (i : Fin d) (wall : ℝ) :
    infDist x (pyramidWallEdge (whitneyWallOrigin i wall) 0 i true) ≤
      |x i.castSucc - wall| + |planarHeight x| := by
  let a := x i.castSucc - wall
  let t := planarHeight x
  let y := x - (EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last d) t)
  have hine : i.castSucc ≠ Fin.last d := by
    intro he
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  have hLast : (whitneyWallOrigin i wall) (Fin.last d) = 0 := horizontalLayer_height _ _
  have hCoord : (whitneyWallOrigin i wall) i.castSucc = wall := by
    simp [whitneyWallOrigin, horizontalLayer, EuclideanSpace.single, Fin.snoc_castSucc]
  have hy : y ∈ pyramidWallEdge (whitneyWallOrigin i wall) 0 i true := by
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

private theorem whitney_horizontal_dist_le {b : Box (Fin d)} {s : ℝ} (hs : 0 < s)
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

/-- Given the actual height envelope in an open raw cube, the planar
entrance mass of the union of its smaller maximal relative Whitney
supports has a power bound in the ratio of sides. -/
theorem uniform_frameWhitney_support_flux {K M τ η A a : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hA : 0 < A) (ha : 0 < a) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) {s : ℝ} (_hs : 0 < s) (_hWidth : ∀ i, b.width i = s)
        (_hHeight : FrameHeightEnvelope D η b) (minLevel : ℕ) {u : ℝ}
        (_hu : 0 < u) (_hCap : u < s*resetOctadicSide minLevel),
        planarEntranceMeasure hD (⋃ ki : {ki : ℕ × Grid (n+1) //
            FrameWhitneyMaximal minLevel ki.1 ki.2 A ∧ s*resetOctadicSide ki.1 ≤ u},
          resetDoublePyramid (frameWhitneyBase b.corner s ki.val.1 ki.val.2) a) ≤
          ENNReal.ofReal (C*(u/s)^γ)*planarEntranceMeasure hD (frameCylinder b) := by
  obtain ⟨T, γ, hT, hγ, hTube⟩ :=
    uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨Q, hQ, hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  let L := 8*(A+Real.sqrt (n+1 : ℕ))+a
  let E := L + Real.sqrt (n+1 : ℕ) + 2*η + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hLE : L ≤ E := by dsimp [E]; linarith [Real.sqrt_nonneg (n+1 : ℕ)]
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8*E) (show (1:ℝ) < 2 by norm_num)
  let B : ℝ := Q^J
  have hB : 0 < B := pow_pos hQ J
  let Wall := Fin (n+1) × Bool
  let C : ℝ := (Fintype.card Wall : ℝ)*T*B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro D hD hShape b s hs hWidth hHeight minLevel u hu hCap
  let R := E*s
  let r := L*u
  let δ := r/R
  have hR : 0 < R := mul_pos hE hs
  have hδ : 0 < δ := div_pos (mul_pos hL hu) hR
  have huSide : u < s := hCap.trans_le (mul_le_of_le_one_right hs.le
    (pow_le_one₀ (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ ≤ 1)))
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
    exact whitney_frameFullCenter_mem hs hWidth
  have hPitch : pitch b = s := by
    unfold pitch
    exact Finset.inf'_eq_of_forall _ _ (fun i _ => hWidth i)
  have hInner : ball z (s/4) ⊆ frameCylinder b :=
    whitney_ball_subset_frameCylinder hWidth hCenter
  have hOuter : frameCylinder b ∩ frontier D ⊆ ball z R := by
    intro x hx
    have hHx := hHeight x ⟨hx.2, hx.1⟩
    have hHz := hHeight z ⟨hz, hzB⟩
    rw [hPitch] at hHx hHz
    change dist x z < E*s
    calc
      _ ≤ dist (dropLast x) (dropLast z) + |planarHeight x - planarHeight z| :=
        whitney_dist_le_horizontal_add_height _ _
      _ ≤ s*Real.sqrt (n+1 : ℕ) + 2*η*s :=
        add_le_add (whitney_horizontal_dist_le hs hWidth hx.1 hzB)
          (by linarith [abs_sub (planarHeight x) (planarHeight z)])
      _ < E*s := by dsimp [E]; nlinarith
  let μ := planarEntranceMeasure hD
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
  let wall (j : Wall) := if j.2 then b.corner j.1+s else b.corner j.1
  let edge (j : Wall) := pyramidWallEdge (whitneyWallOrigin j.1 (wall j)) 0 j.1 true
  let region (j : Wall) := entryTube (edge j) (δ*R) ∩ ball z R
  have hRegion (j : Wall) :
      μ (region j) ≤ ENNReal.ofReal (T*(u/s)^γ*B) * μ (frameCylinder b) := by
    have hFin : μ (region j) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
    have he : pyramidWallOrigin (whitneyWallOrigin j.1 (wall j)) 0 j.1 true =
        whitneyWallOrigin j.1 (wall j) := by simp [pyramidWallOrigin, EuclideanSpace.single]
    have hReal : μ.real (region j) ≤ T*δ^γ*μ.real (ball z (2*R)) := by
      simpa only [region, edge, pyramidWallEdge, he] using
        hTube hD hShape (pyramidWallDirection j.1) (pyramidWallDirection_codim j.1)
          (whitneyWallOrigin j.1 (wall j)) z R hR δ hδ hδ₁
    have hFlux := ENNReal.ofReal_le_ofReal hReal
    rw [ofReal_measureReal hFin, ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ),
      ofReal_measureReal measure_ball_lt_top.ne] at hFlux
    refine hFlux.trans ((mul_le_mul_right hBound _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ T*δ^γ)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le hδBound hγ.le) hT.le) hB.le)) _
  let S := ⋃ ki : {ki : ℕ × Grid (n+1) //
      FrameWhitneyMaximal minLevel ki.1 ki.2 A ∧ s*resetOctadicSide ki.1 ≤ u},
    resetDoublePyramid (frameWhitneyBase b.corner s ki.val.1 ki.val.2) a
  have hCover : S ∩ frontier D ⊆ ⋃ j : Wall, region j := by
    intro x hx
    obtain ⟨ki, hSite⟩ := mem_iUnion.mp hx.1
    have hxB : x ∈ frameCylinder b :=
      ki.property.1.support_subset_raw_cube hA hs b hWidth hSite
    obtain ⟨i, v, hv, hNear⟩ := ki.property.1.physical_support_near_wall
      hA ha hs ki.property.2 hCap b.corner hSite
    have hPick : ∃ j : Wall, j.1 = i ∧ wall j = v := by
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact ⟨(i,false), rfl, rfl⟩
      · have hv' : v = b.corner i+s := hv
        exact ⟨(i,true), rfl, hv'.symm⟩
    obtain ⟨j, hj, hv'⟩ := hPick
    refine mem_iUnion.mpr ⟨j, ?_, hOuter ⟨hxB, hx.2⟩⟩
    change infDist x (edge j) < δ*R
    rw [show δ*R = r by exact div_mul_cancel₀ r hR.ne']
    exact (whitney_infDist_frameWall_le x j.1 (wall j)).trans_lt (by rwa [hj, hv'])
  have hSupport : μ S = μ (S ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hLower).mono
      (fun _ hx ↦ ⟨fun hy ↦ ⟨hy, hx⟩, And.left⟩))
  change μ S ≤ ENNReal.ofReal (C*(u/s)^γ) * μ (frameCylinder b)
  rw [hSupport]
  calc
    _ ≤ μ (⋃ j : Wall, region j) := measure_mono hCover
    _ ≤ ∑' j : Wall, μ (region j) := measure_iUnion_le _
    _ ≤ ∑' _ : Wall, ENNReal.ofReal (T*(u/s)^γ*B)*μ (frameCylinder b) :=
      tsum_le_tsum hRegion
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 2
      dsimp [C]
      ring

end

end ABG5
