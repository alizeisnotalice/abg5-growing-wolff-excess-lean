module

public import ABG5.PhysicalResetCharts
public import ABG5.PhysicalFrozenGain
public import ABG5.TiltedTerminalCoverage

/-!
# Terminal scales in the physical long block

Rejected octadic parents force terminal sites into cut tubes. The finite
sum records the effective scales of affine sweeps and keeps the tip term
separate from the recorded coarse cuts.
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

variable {n : ℕ}

private theorem resetOctadicSide_succ_mul (k : ℕ) :
    resetOctadicSide k = 8 * resetOctadicSide (k+1) := by
  rw [resetOctadicSide, resetOctadicSide, pow_succ]
  ring_nf

/-- The immediate parent of a relative open octadic cube, including at
negative grid indices. -/
def resetOctadicParent (i : Grid n) : Grid n := fun j ↦ i j / 8

theorem resetOctadicCube_subset_parent (k : ℕ) (i : Grid n) :
    resetOctadicCube (k+1) i ⊆ resetOctadicCube k (resetOctadicParent i) := by
  intro x hx j
  obtain ⟨hlo, hhi⟩ := hx j
  let f := resetOctadicSide (k+1)
  have hf : 0 < f := resetOctadicSide_pos _
  have hL : (resetOctadicParent i j : ℝ) * 8 ≤ i j := by
    norm_cast
    exact Int.ediv_mul_le _ (by norm_num)
  have hR : (i j : ℝ) + 1 ≤ ((resetOctadicParent i j : ℝ)+1)*8 := by
    norm_cast
    have h1 := Int.ediv_mul_add_emod (i j) 8
    have h2 := Int.emod_lt_of_pos (i j) (by norm_num : (0 : ℤ) < 8)
    change i j + 1 ≤ (i j / 8 + 1)*8
    omega
  constructor
  · rw [resetOctadicSide_succ_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hL hf.le).trans_lt hlo
  · rw [resetOctadicSide_succ_mul, ← mul_assoc]
    exact hhi.trans_le (mul_le_mul_of_nonneg_right hR hf.le)

private theorem dist_resetFrameBasePoint (x y : Ambient n) :
    dist (resetFrameBasePoint x) (resetFrameBasePoint y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [resetFrameBasePoint]

private theorem physical_clearance_le_add_dist (bad P : Set (Ambient n))
    (pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)) (x y : Ambient n) :
    resetOctadicClearance bad P pose parent x ≤
      resetOctadicClearance bad P pose parent y + dist x y := by
  have hw (x y : Ambient n) : resetWall P (parent.symm (pose (resetFrameBasePoint x))) ≤
      resetWall P (parent.symm (pose (resetFrameBasePoint y))) + dist x y := by
    unfold resetWall
    let u := parent.symm (pose (resetFrameBasePoint x))
    let v := parent.symm (pose (resetFrameBasePoint y))
    refine (infDist_le_infDist_add_dist (x := dropLast u) (y := dropLast v)).trans (add_le_add le_rfl ?_)
    exact (dropLast_dist_le u v).trans_eq (by
      dsimp only [u, v]; rw [parent.symm.dist_eq, pose.dist_eq, dist_resetFrameBasePoint])
  unfold resetOctadicClearance
  rw [← min_add_add_right]
  exact min_le_min infDist_le_infDist_add_dist (hw x y)

/-- A proper-depth maximal cube has a rejected immediate parent. Thus
every one of its feet has physical clearance of order its own side. -/
theorem ResetOctadicMaximal.clearance_lt_of_rejected_parent
    {bad P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {A : ℝ} {minLevel k : ℕ} {i : Grid n}
    (h : ResetOctadicMaximal (resetOctadicClearance bad P pose parent) A minLevel (k+1) i)
    (hlevel : minLevel ≤ k) {x : Ambient n} (hx : x ∈ resetOctadicCube (k+1) i) :
    resetOctadicClearance bad P pose parent x <
      8*(A + Real.sqrt n)*resetOctadicSide (k+1) := by
  let p := resetOctadicParent i
  have hsubset := resetOctadicCube_subset_parent k i
  have hReject : ¬ ResetOctadicAdmissible
      (resetOctadicClearance bad P pose parent) A minLevel k p :=
    fun hPar ↦ h.2 k (Nat.lt_succ_self k) p hPar hsubset
  have hex : ∃ y ∈ resetOctadicCube k p,
      resetOctadicClearance bad P pose parent y < A*resetOctadicSide k := by
    by_contra! hh
    exact hReject ⟨hlevel, hh⟩
  obtain ⟨y, hy, hy'⟩ := hex
  have hd := resetOctadicCube_dist_le (hsubset hx) hy
  calc
    _ ≤ resetOctadicClearance bad P pose parent y + dist x y :=
      physical_clearance_le_add_dist bad P pose parent x y
    _ < A*resetOctadicSide k + Real.sqrt n*resetOctadicSide k :=
      add_lt_add_of_lt_of_le hy' hd
    _ = _ := by rw [resetOctadicSide_succ_mul k]; ring

private theorem monotone_resetOctadicSide : Antitone resetOctadicSide := by
  intro k l h
  have hl : l = k + (l-k) := by omega
  rw [hl, resetOctadicSide, resetOctadicSide, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- A terminal site strictly below the test side has a physically nearby
marked bad set or a nearby parent wall. For the bad-set alternative,
the asserted tube contains the full physical open terminal support. -/
theorem ResetOctadicMaximal.pyramid_near_bad_or_wall
    (hn : 0 < n) {bad P : Set (Ambient n)} (hbad : bad.Nonempty)
    {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)} {A b : ℝ}
    (hA : 0 < A) (hb : 0 < b) {minLevel k j : ℕ} {i : Grid n}
    (h : ResetOctadicMaximal (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hsmall : resetOctadicSide k < resetOctadicSide (minLevel+j))
    {x : Ambient (n+1)} (hx : x ∈ pose '' resetDoublePyramid (resetOctadicCube k i) b) :
    x ∈ entryTube ((pose ∘ resetFrameBasePoint) '' bad)
      ((b + 8*(A+Real.sqrt n))*resetOctadicSide (minLevel+j)) ∨
      ∃ u ∈ resetOctadicCube k i,
        resetWall P (parent.symm (pose (resetFrameBasePoint u))) <
          8*(A+Real.sqrt n)*resetOctadicSide (minLevel+j) ∧
        dist x (pose (resetFrameBasePoint u)) < b*resetOctadicSide (minLevel+j) := by
  have hk : minLevel+j < k :=
    lt_of_not_ge (fun hh ↦ hsmall.not_ge (monotone_resetOctadicSide hh))
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y, hy, rfl⟩ := hx
    let u := dropLast y
    have hu : u ∈ resetOctadicCube (k+1) i := by
      by_contra hu
      have hw : resetWall (resetOctadicCube (k+1) i) y = 0 := infDist_zero_of_mem hu
      have ht : |y (Fin.last n)| < b*resetWall (resetOctadicCube (k+1) i) y := hy
      rw [hw, mul_zero] at ht
      exact ht.not_ge (abs_nonneg _)
    have hCut := h.clearance_lt_of_rejected_parent (show minLevel ≤ k by omega) hu
    have hcoef : 0 < 8*(A+Real.sqrt n) := by positivity
    have hdist : dist (pose y) (pose (resetFrameBasePoint u)) <
        b*resetOctadicSide (minLevel+j) := by
      have ht : |y (Fin.last n)| < b*resetWall (resetOctadicCube (k+1) i) y := hy
      have ht' := resetOctadicCube_wall_le hn y hu
      rw [pose.dist_eq, show resetFrameBasePoint u = resetFrameFoot y from
        resetFrameBasePoint_drop_eq_foot y, dist_comm y (resetFrameFoot y)]
      change dist (down y (y (Fin.last n))) y < _
      rw [resetFrame_normal_dist]
      exact (ht.trans_le (mul_le_mul_of_nonneg_left ht' hb.le)).trans
        (mul_lt_mul_of_pos_left hsmall hb)
    have hCut' := hCut.trans (mul_lt_mul_of_pos_left hsmall hcoef)
    change min (infDist u bad) (resetWall P (parent.symm (pose (resetFrameBasePoint u)))) <
      8*(A+Real.sqrt n)*resetOctadicSide (minLevel+j) at hCut'
    rcases min_lt_iff.mp hCut' with hbad' | hwall
    · left
      obtain ⟨v, hv, hvDist⟩ := (infDist_lt_iff hbad).mp hbad'
      have hfootdist : dist (pose (resetFrameBasePoint u)) (pose (resetFrameBasePoint v)) = dist u v := by
        rw [pose.dist_eq, dist_resetFrameBasePoint]
      have hin := infDist_le_dist_of_mem (show pose (resetFrameBasePoint v) ∈
        (pose ∘ resetFrameBasePoint) '' bad from ⟨v, hv, rfl⟩) (x := pose y)
      change infDist (pose y) ((pose ∘ resetFrameBasePoint) '' bad) < _
      refine hin.trans_lt ((dist_triangle (pose y) (pose (resetFrameBasePoint u))
        (pose (resetFrameBasePoint v))).trans_lt ?_)
      rw [hfootdist, add_mul]
      exact add_lt_add hdist hvDist
    · exact Or.inr ⟨u, hu, hwall, hdist⟩


private theorem splitLinear_horizontalLayer {d : ℕ} (t : ℝ) (x : Ambient d) :
    splitLinear d (horizontalLayer t x) = (x,t) :=
  Prod.ext (dropLast_horizontalLayer t x) (horizontalLayer_height t x)

/-- Two independent old affine edge equations remain independent after
sweeping their right-hand sides by an affine amplitude. -/
def sweptCutLinear {d : ℕ} (L : Ambient d →ₗ[ℝ] (Fin 2 → ℝ))
    (v : Fin 2 → ℝ) (α : ℝ) : Ambient (d+1) →ₗ[ℝ] (Fin 2 → ℝ) :=
  let proj := (LinearMap.fst ℝ (Ambient d) ℝ).comp (splitLinear d).toLinearMap
  let read := (LinearMap.snd ℝ (Ambient d) ℝ).comp (splitLinear d).toLinearMap
  L.comp proj - read.smulRight (α • v)

private theorem sweptCutLinear_apply {d : ℕ} (L : Ambient d →ₗ[ℝ] (Fin 2 → ℝ))
    (v : Fin 2 → ℝ) (α t : ℝ) (x : Ambient d) :
    sweptCutLinear L v α (horizontalLayer t x) = L x - t • (α • v) := by
  unfold sweptCutLinear
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearEquiv.coe_coe, splitLinear_horizontalLayer, LinearMap.fst_apply, LinearMap.snd_apply]

private theorem sweptCutLinear_surjective {d : ℕ}
    {L : Ambient d →ₗ[ℝ] (Fin 2 → ℝ)} (hL : Function.Surjective L)
    (v : Fin 2 → ℝ) (α : ℝ) :
    Function.Surjective (sweptCutLinear L v α) := by
  intro b
  obtain ⟨x,hx⟩ := hL b
  exact ⟨horizontalLayer 0 x, by simp only [sweptCutLinear_apply, zero_smul, sub_zero, hx]⟩

private theorem codim_ker_eq_two_of_surjective {d : ℕ}
    {M : Ambient d →ₗ[ℝ] (Fin 2 → ℝ)} (hM : Function.Surjective M) :
    Module.finrank ℝ M.kerᗮ = 2 := by
  have h := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hM, finrank_top, Module.finrank_fin_fun] at h
  have h' := Submodule.finrank_add_finrank_orthogonal M.ker
  omega

/-- Affine ramp charts, including the constant-amplitude product, sweep
a codimension-two predecessor cut into one affine codimension-two plane. -/
theorem swept_cut_contained_in_affine_plane {d : ℕ}
    (L : Ambient d →ₗ[ℝ] (Fin 2 → ℝ)) (hL : Function.Surjective L)
    (b : Fin 2 → ℝ) (c : Ambient d) (α β : ℝ) :
    ∃ V : Submodule ℝ (Ambient (d+1)), ∃ o : Ambient (d+1),
      Module.finrank ℝ Vᗮ = 2 ∧
      ∀ t u, L u = b →
        horizontalLayer t (c + (α*t+β) • u) - o ∈ V := by
  let M := sweptCutLinear L b α
  have hM := sweptCutLinear_surjective hL b α
  obtain ⟨o, ho⟩ := hM (L c + β • b)
  refine ⟨M.ker, o, codim_ker_eq_two_of_surjective hM, ?_⟩
  intro t u hu
  rw [LinearMap.mem_ker, map_sub, ho]
  change sweptCutLinear L b α (horizontalLayer t (c + (α*t+β) • u)) - _ = 0
  rw [sweptCutLinear_apply, map_add, map_smul, hu]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring


/-- The effective physical side at chart depth plus cap-band depth. -/
def terminalBlockSide (l : ℝ) (k : ℕ) : ℝ := l * resetOctadicSide k

theorem terminalBlockSide_pos {l : ℝ} (hl : 0 < l) (k : ℕ) :
    0 < terminalBlockSide l k := mul_pos hl (resetOctadicSide_pos k)

private theorem terminalBlockSide_mul_reset (l : ℝ) (a b : ℕ) :
    l * resetOctadicSide a * resetOctadicSide b = terminalBlockSide l (a+b) := by
  rw [terminalBlockSide, resetOctadicSide, resetOctadicSide, resetOctadicSide, pow_add, mul_assoc]

private theorem dist_horizontalLayer_same {d : ℕ} (y : ℝ) (x z : Ambient d) :
    dist (horizontalLayer y x) (horizontalLayer y z) = dist x z := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [horizontalLayer]

private theorem dist_horizontalLayer_fixed {d : ℕ} (y t : ℝ) (x : Ambient d) :
    dist (horizontalLayer y x) (horizontalLayer t x) = |y-t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [horizontalLayer, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem dist_horizontalLayer_le {d : ℕ} (y t : ℝ) (x z : Ambient d) :
    dist (horizontalLayer y x) (horizontalLayer t z) ≤ dist x z + |y-t| := by
  have h := dist_triangle (horizontalLayer y x) (horizontalLayer y z) (horizontalLayer t z)
  rwa [dist_horizontalLayer_same, dist_horizontalLayer_fixed] at h

/-- On the rising cap ramp, one transverse segment of length at most a
fixed multiple of the effective side confines the swept cut to one
recording ball of that side, uniformly in both integer depths. -/
theorem affine_ramp_recording_ball {d : ℕ} {l W D R B : ℝ}
    (hl : 0 < l) (hW : 0 < W) (_hD : 0 ≤ D) (hR : 0 ≤ R) (_hB : 0 ≤ B)
    (a b : ℕ) (tip y t : ℝ) (c u v : Ambient d)
    (hu : ‖u‖ ≤ R) (hv : dist v u ≤ D*resetOctadicSide b)
    (hp : 0 ≤ (y-tip)/(W*l)) (hp' : (y-tip)/(W*l) ≤ resetOctadicSide a)
    (hy : |y-t| ≤ B*terminalBlockSide l (a+b)) :
    dist (horizontalLayer y (c + (l*((y-tip)/(W*l))) • v))
      (horizontalLayer t (c + (l*((t-tip)/(W*l))) • u)) ≤
        (D+(1+R/W)*B)*terminalBlockSide l (a+b) := by
  let p := (y-tip)/(W*l)
  let q := (t-tip)/(W*l)
  let s := terminalBlockSide l (a+b)
  have hMove : |l*p - l*q| = |y-t|/W := by
    have hh : l*p - l*q = (y-t)/W := by
      dsimp [p, q]
      field_simp
      ring
    rw [hh, abs_div, abs_of_pos hW]
  have hh : dist (c + (l*p) • v) (c + (l*q) • u) ≤
      (l*p)*dist v u + (|y-t|/W)*‖u‖ := by
    rw [dist_eq_norm]
    have he : c + (l*p) • v - (c + (l*q) • u) =
        (l*p) • (v-u) + (l*p-l*q) • u := by
      rw [smul_sub, sub_smul]
      abel
    rw [he]
    have h := norm_add_le ((l*p) • (v-u)) ((l*p-l*q) • u)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hl.le hp), hMove, ← dist_eq_norm] at h
    exact h
  calc
    _ ≤ dist (c + (l*p) • v) (c + (l*q) • u) + |y-t| := dist_horizontalLayer_le ..
    _ ≤ (l*p)*dist v u + (|y-t|/W)*‖u‖ + |y-t| := add_le_add hh le_rfl
    _ ≤ l*resetOctadicSide a * (D*resetOctadicSide b) + (|y-t|/W)*R + |y-t| := by
      apply add_le_add _ le_rfl
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hp' hl.le) hv dist_nonneg (mul_nonneg hl.le (resetOctadicSide_pos a).le)
      · exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = D*s + (1+R/W)*|y-t| := by
      dsimp only [s]
      rw [show l*resetOctadicSide a * (D*resetOctadicSide b) =
          D*(l*resetOctadicSide a*resetOctadicSide b) by ring, terminalBlockSide_mul_reset]
      ring
    _ ≤ D*s + (1+R/W)*(B*s) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = _ := by ring

/-- The rising physical ramp is the claimed affine formula throughout
its unsaturated interval. -/
theorem capAmplitude_eq_rising_ramp {lo hi width y : ℝ}
    (hw : 0 < width) (hspace : 2*width ≤ hi-lo)
    (hlo : lo ≤ y) (hy : y ≤ lo+width) :
    capAmplitude lo hi width y = (y-lo)/width := by
  unfold capAmplitude
  rw [min_eq_left (show y-lo ≤ hi-y by linarith),
    min_eq_left ((div_le_iff₀ hw).2 (by linarith)),
    max_eq_left (div_nonneg (sub_nonneg.mpr hlo) hw.le)]

/-- The cap tip plane is the codimension-two intersection of the tip slice
with the old reference plane. -/
def terminalCapTipPlane (tip : ℝ) : Set (Ambient ((n+1)+1)) :=
  pyramidWallEdge (horizontalLayer tip 0) 0 (Fin.last n) true

def terminalCapTipCut (tip : ℝ) : TerminalAffineCut ((n+1)+1) :=
  ⟨pyramidWallDirection (Fin.last n), pyramidWallOrigin (horizontalLayer tip 0) 0 (Fin.last n) true,
    pyramidWallDirection_codim _⟩

@[simp] theorem terminalCapTipCut_points (tip : ℝ) :
    (terminalCapTipCut (n := n) tip).points = terminalCapTipPlane (n := n) tip := rfl

theorem terminalCapTipPlane_codim (tip : ℝ) :
    ∃ V : Submodule ℝ (Ambient ((n+1)+1)), ∃ o : Ambient ((n+1)+1),
      2 ≤ Module.finrank ℝ Vᗮ ∧ terminalCapTipPlane (n := n) tip = {z | z-o ∈ V} :=
  ⟨pyramidWallDirection (Fin.last n), pyramidWallOrigin (horizontalLayer tip 0) 0 (Fin.last n) true,
    pyramidWallDirection_codim _, rfl⟩

/-- When the effective cut scale falls below the halfway depth, the
whole swept cut is confined to a tip tube at the halfway scale. -/
theorem fine_ramp_cut_near_tip {l W D : ℝ}
    (hl : 0 < l) (hW : 0 < W) (hD : 0 ≤ D)
    {m j a b : ℕ} (hb : b ≤ m) (hfine : m+j/2 < a+b)
    {tip y : ℝ} {c v : Ambient (n+1)}
    (hc : c.ofLp (Fin.last n) = 0) (hv : |v.ofLp (Fin.last n)| ≤ D)
    (hp : 0 ≤ (y-tip)/(W*l)) (hp' : (y-tip)/(W*l) ≤ resetOctadicSide a) :
    infDist (horizontalLayer y (c + (l*((y-tip)/(W*l))) • v))
      (terminalCapTipPlane (n := n) tip) ≤ (D+W)*terminalBlockSide l (j/2) := by
  let p := (y-tip)/(W*l)
  let z := c + (l*p) • v
  let foot := horizontalLayer tip (resetFrameFoot z)
  have hfoot : foot ∈ terminalCapTipPlane (n := n) tip := by
    rw [terminalCapTipPlane, mem_pyramidWallEdge_iff]
    constructor
    · simp [foot, horizontalLayer]
    · simp only [foot, horizontalLayer_height]
  have hOld : dist z (resetFrameFoot z) = |z.ofLp (Fin.last n)| := by
    rw [dist_comm]
    exact resetFrame_normal_dist z _
  have hheight : |z.ofLp (Fin.last n)| ≤ (l*p)*D := by
    change |c.ofLp (Fin.last n) + (l*p)*(v.ofLp (Fin.last n))| ≤ _
    rw [hc, zero_add, abs_mul, abs_of_nonneg (mul_nonneg hl.le hp)]
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg hl.le hp)
  have ht : |y-tip| = (l*p)*W := by
    have hp0 : 0 ≤ y-tip := by linarith [(le_div_iff₀ (mul_pos hW hl)).mp hp]
    rw [abs_of_nonneg hp0]
    dsimp [p]
    field_simp
  have hap : j/2 ≤ a := by omega
  have hpa := hp'.trans (monotone_resetOctadicSide hap)
  calc
    _ ≤ dist (horizontalLayer y z) foot := infDist_le_dist_of_mem hfoot
    _ ≤ dist z (resetFrameFoot z) + |y-tip| := dist_horizontalLayer_le ..
    _ ≤ (l*p)*D + (l*p)*W := by rw [hOld, ht]; gcongr
    _ ≤ (D+W)*terminalBlockSide l (j/2) := by
      rw [← mul_add, mul_comm (l*p)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpa hl.le) (by positivity)


private theorem resetOctadicSide_sub {k l : ℕ} (h : k ≤ l) :
    resetOctadicSide l / resetOctadicSide k = resetOctadicSide (l-k) := by
  conv_lhs => rw [show l = k+(l-k) by omega]
  rw [resetOctadicSide, resetOctadicSide, resetOctadicSide, pow_add]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

private theorem terminalBlockSide_div {l : ℝ} (hl : 0 < l) {k m : ℕ} (h : k ≤ m) :
    terminalBlockSide l m / terminalBlockSide l k = resetOctadicSide (m-k) := by
  rw [terminalBlockSide, terminalBlockSide, mul_div_mul_left _ _ hl.ne', resetOctadicSide_sub h]

private theorem resetOctadicSide_rpow (γ : ℝ) (k : ℕ) :
    resetOctadicSide k ^ γ = (((8:ℝ)⁻¹)^γ)^k := by
  rw [resetOctadicSide, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8⁻¹),
    mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8⁻¹), Real.rpow_natCast]

/-- The effective chart scales sum as one reverse geometric series. The
coarse mass bound loses half the terminal depth, independently of the
number of activated old chart scales. -/
theorem terminal_coarse_weight_sum {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) (m j : ℕ) :
    let q : ℝ := ((8:ℝ)⁻¹)^γ
    (∑ k ∈ Finset.range (m+j/2+1),
      (terminalBlockSide l (m+j) / terminalBlockSide l k)^γ) ≤ q^(j/2)/(1-q) := by
  intro q
  let h := m+j/2
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := by
    dsimp [q]
    exact (Real.rpow_lt_rpow (by norm_num) (by norm_num : (8:ℝ)⁻¹ < 1) hγ).trans_eq
      (Real.one_rpow _)
  have hsum : ∑ k ∈ Finset.range (h+1),
      (terminalBlockSide l (m+j) / terminalBlockSide l k)^γ =
      q^(j-j/2) * ∑ k ∈ Finset.range (h+1), q^k := by
    calc
      _ = ∑ k ∈ Finset.range (h+1), q^((j-j/2)+(h-k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ h := by have := Finset.mem_range.mp hk; omega
        rw [terminalBlockSide_div hl (by dsimp [h] at *; omega), resetOctadicSide_rpow]
        have he : m+j-k = (j-j/2)+(h-k) := by dsimp [h] at *; omega
        rw [he]
      _ = _ := by
        simp_rw [pow_add]
        rw [← Finset.mul_sum]
        have hh := Finset.sum_range_reflect (fun k ↦ q^k) (h+1)
        simpa only [Nat.add_sub_cancel] using congrArg (fun z : ℝ ↦ q^(j-j/2)*z) hh
  rw [hsum, div_eq_mul_inv]
  have hS : (∑ k ∈ Finset.range (h+1), q^k) ≤ (1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun k _ ↦ pow_nonneg hq0.le _)
  have hpow : q^(j-j/2) ≤ q^(j/2) := by
    conv_lhs => rw [show j-j/2 = j/2+(j-j/2-j/2) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le)
  exact (mul_le_mul_of_nonneg_right hpow
    (Finset.sum_nonneg (fun k _ ↦ pow_nonneg hq0.le k))).trans
    (mul_le_mul_of_nonneg_left hS (pow_nonneg hq0.le _))

/-- The floor in the halfway depth costs one fixed factor. The bound is
written as the paper's exponential in the original integer age. -/
theorem terminal_half_age_power {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    (((8:ℝ)⁻¹)^γ)^(j/2) ≤ (8:ℝ)^γ * (8:ℝ)^(-(γ/2)*(j:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (8:ℝ)⁻¹), Real.inv_rpow (by norm_num : 0 ≤ (8:ℝ)),
    ← Real.rpow_neg (by norm_num : 0 ≤ (8:ℝ)), ← Real.rpow_add (by norm_num : 0 < (8:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh : (j : ℝ) ≤ 2*(↑(j/2) : ℝ)+1 := by exact_mod_cast (show j ≤ 2*(j/2)+1 by omega)
  nlinarith


/-- If two recordings have distinct transverse segments, their midpoint
separation yields ambient separation. In a common segment the separation
is instead supplied by the old-coordinate chart centers. -/
theorem swept_recording_centers_separated {d : ℕ} {J I : Type*}
    (segment : I → J) (t : J → ℝ) (c : I → Ambient d) {s δ : ℝ}
    (hTrans : ∀ i j : J, i ≠ j → δ*s ≤ |t i-t j|)
    (hBase : ∀ i j : I, i ≠ j → segment i = segment j → δ*s ≤ dist (c i) (c j)) :
    ∀ i j : I, i ≠ j →
      δ*s ≤ dist (horizontalLayer (t (segment i)) (c i))
        (horizontalLayer (t (segment j)) (c j)) := by
  intro i j hij
  by_cases h : segment i = segment j
  · rw [h, dist_horizontalLayer_same]
    exact hBase i j hij h
  · refine (hTrans _ _ h).trans ?_
    simpa only [horizontalLayer_height, Real.dist_eq] using PiLp.dist_apply_le
      (horizontalLayer (t (segment i)) (c i)) (horizontalLayer (t (segment j)) (c j)) (Fin.last d)

/-- Scale-invariant overlap of enlarged recording balls. The fixed
(1/3)-cover is used at unit separation after normalizing by the
physical effective side. -/
theorem exists_recording_ball_overlap_bound (d : ℕ) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ Q : ℕ, ∀ {I : Type*} [Fintype I] (c : I → Ambient d) {s : ℝ} (_hs : 0 < s)
      (_hsep : ∀ i j, i ≠ j → δ*s ≤ dist (c i) (c j)) (x : Ambient d),
      ({i | x ∈ ball (c i) (R*s)} : Set I).ncard ≤ Q := by
  classical
  obtain ⟨U, _, hU, _⟩ := exists_counted_ball_cover (d := d) (o := 0)
    (K := closedBall (0 : Ambient d) (R/δ)) (R := R/δ) (r := 1/3)
    (div_nonneg hR hδ.le) (by norm_num) Subset.rfl
  refine ⟨U.card, ?_⟩
  intro I _ c s hs hsep x
  let A : Finset I := Finset.univ.filter (fun i ↦ x ∈ ball (c i) (R*s))
  let w (i : A) : Ambient d := (δ*s)⁻¹ • (c i-x)
  have hds : 0 < δ*s := mul_pos hδ hs
  have hmem (i : A) : w i ∈ closedBall (0 : Ambient d) (R/δ) := by
    have hi : dist (c i) x < R*s := by
      rw [dist_comm]
      exact (Finset.mem_filter.mp i.property).2
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hds),
      ← dist_eq_norm]
    have HH := mul_le_mul_of_nonneg_left hi.le (inv_nonneg.mpr hds.le)
    refine HH.trans_eq ?_
    field_simp
  have hex (i : A) : ∃ p : U, w i ∈ ball (p:Ambient d) (1/3) := by
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (hU (hmem i))
    exact ⟨⟨p,hp⟩,hq⟩
  choose u hu using hex
  have hInject : Function.Injective u := by
    intro i j hij
    by_contra! hne
    have hsIJ := hsep (i : I) (j : I) (Subtype.val_injective.ne hne)
    have hdist : 1 ≤ dist (w i) (w j) := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hds),
        sub_sub_sub_cancel_right, ← dist_eq_norm]
      have HH := mul_le_mul_of_nonneg_left hsIJ (inv_nonneg.mpr hds.le)
      simpa only [inv_mul_cancel₀ hds.ne'] using HH
    have hh := dist_triangle (w i) (u i : Ambient d) (w j)
    have hi : dist (w i) (u i) < 1/3 := hu i
    have hj : dist (u i : Ambient d) (w j) < 1/3 := by
      rw [hij, dist_comm]
      exact hu j
    linarith
  have hCard : A.card ≤ U.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective u hInject
  rwa [show ({i | x ∈ ball (c i) (R*s)} : Set I) = A by ext i; simp [A], Set.ncard_coe_finset]


/-- Recording balls of overlap multiplicity at most (Q) charge
the enclosing flux at most (Q) times, uniformly in the number
of chart edges recorded. -/
theorem recording_mass_sum_le_of_overlap {E I : Type*} [MeasurableSpace E] [Fintype I]
    (μ : Measure E) (B : I → Set E) (Z : Set E) (hZ : MeasurableSet Z) (hZf : μ Z ≠ ∞)
    (hB : ∀ i, MeasurableSet (B i)) (hsub : ∀ i, B i ⊆ Z)
    (Q : ℕ) (hQ : ∀ x, ({i | x ∈ B i} : Set I).ncard ≤ Q) :
    (∑ i, μ.real (B i)) ≤ (Q : ℝ) * μ.real Z := by
  classical
  let f (i : I) := (B i).indicator (1 : E → ENNReal)
  have hpoint (x : E) : (∑ i, f i x) ≤ Z.indicator (fun _ ↦ (Q : ENNReal)) x := by
    let A := Finset.univ.filter (fun i ↦ x ∈ B i)
    have hA : A.card ≤ Q := by
      convert hQ x using 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [A]
    have hcount : (∑ i, f i x) = (A.card : ENNReal) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp [A, f, Set.indicator_apply]
    rw [hcount]
    by_cases hx : x ∈ Z
    · simpa only [indicator_of_mem hx] using (Nat.cast_le (α := ENNReal)).mpr hA
    · have hA0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hi ↦ hx (hsub _ (Finset.mem_filter.mp hi).2))
      simp [hx, hA0]
  have hm : (∑ i, μ (B i)) ≤ (Q : ENNReal) * μ Z := by
    have h := lintegral_mono (μ := μ) hpoint
    rw [lintegral_finsetSum Finset.univ (fun i _ ↦ measurable_one.indicator (hB i)),
      lintegral_indicator hZ, lintegral_const, Measure.restrict_apply_univ] at h
    simpa only [f, lintegral_indicator_one (hB _)] using h
  have htop : (Q : ENNReal) * μ Z ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hZf
  have hh := ENNReal.toReal_mono htop hm
  rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top_of_subset (hsub i) hZf),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
  exact hh


/-- The physical long-block terminal tail. Coarse cuts charge the actual
boundary flux in their enlarged recording balls. Fine cuts charge the two
literal cap-tip planes. Provided the marked supports have the recorded
cover and bounded fixed-scale multiplicity, the normalized tail has
uniform octadic power decay. -/
theorem phase_planar_terminal_tail_of_affine_tip_records {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {l R G Gtip R₀ N : ℝ} (hl : 0 < l) (hR : 0 < R) (hG : 0 < G)
    (hGtip : 0 < Gtip) (hR₀ : 0 < R₀) (hN : 0 ≤ N) (Q : ℕ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (D : ℕ → Set (Ambient ((n+1)+1))) (hD : ∀ m, IsOpen (D m))
        (_hShape : ∀ m, OutwardPhaseModels (n+1) K M τ (D m))
        (root : ℕ → Set (Ambient ((n+1)+1))) (o : Ambient ((n+1)+1))
        (_hroot : ∀ m, 0 < (planarEntranceMeasure (hD m)).real (root m))
        (_hRatio : ∀ m, (planarEntranceMeasure (hD m)).real (ball o (2*R₀)) ≤
          N * (planarEntranceMeasure (hD m)).real (root m))
        (J : ℕ → ℕ → Type*) [∀ m k, Fintype (J m k)]
        (center : ∀ m k, J m k → Ambient ((n+1)+1))
        (direction : ∀ m k, J m k → Submodule ℝ (Ambient ((n+1)+1)))
        (anchor : ∀ m k, J m k → Ambient ((n+1)+1))
        (_hCodim : ∀ m k i, 2 ≤ Module.finrank ℝ (direction m k i)ᗮ)
        (_hEncl : ∀ m k i, ball (center m k i) (2*(R*terminalBlockSide l k)) ⊆ ball o (2*R₀))
        (_hOverlap : ∀ m k x, ({i : J m k | x ∈
          ball (center m k i) (2*(R*terminalBlockSide l k))} : Set (J m k)).ncard ≤ Q)
        (tip : Bool → TerminalAffineCut ((n+1)+1)) (tail : ℕ → ℕ → Set (Ambient ((n+1)+1)))
        (_hCover : ∀ m j, tail m j ⊆
          (⋃ k ∈ (Finset.range (m+j/2+1) : Finset ℕ), ⋃ i : J m k,
            entryTube {z | z-anchor m k i ∈ direction m k i}
              (G*terminalBlockSide l (m+j)) ∩ ball (center m k i) (R*terminalBlockSide l k)) ∪
          (⋃ i : Bool, entryTube (tip i).points
            (Gtip*terminalBlockSide l (j/2)) ∩ ball o R₀)),
      ∀ m j, (planarEntranceMeasure (hD m)).real (tail m j) /
        (planarEntranceMeasure (hD m)).real (root m) ≤ C * (8:ℝ)^(-γ*(j:ℝ)) := by
  classical
  obtain ⟨A, γ, hA, hγ, hTube⟩ := uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  let a := A+1
  let q : ℝ := ((8:ℝ)⁻¹)^γ
  have ha : 0 < a := by dsimp [a]; positivity
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := by
    dsimp [q]
    exact (Real.rpow_lt_rpow (by norm_num) (by norm_num : (8:ℝ)⁻¹ < 1) hγ).trans_eq (Real.one_rpow _)
  let B := a*(G/R)^γ*(Q:ℝ)/(1-q) + 2*(a*(Gtip*l/R₀)^γ)
  have hB : 0 < B := by
    dsimp [B]
    have hh : 0 ≤ a*(G/R)^γ*(Q:ℝ)/(1-q) := by positivity [sub_pos.mpr hq1]
    exact add_pos_of_nonneg_of_pos hh (by positivity)
  refine ⟨(B*N+1)*(8:ℝ)^γ, γ/2, by positivity, half_pos hγ, ?_⟩
  intro D hD hShape root o hroot hRatio J _ center direction anchor hCodim hEncl
    hOverlap tip tail hCover m j
  let μ := planarEntranceMeasure (hD m)
  let Z := ball o (2*R₀)
  let s := terminalBlockSide l (m+j)
  let t := terminalBlockSide l (j/2)
  have hs : 0 < s := terminalBlockSide_pos hl _
  obtain ⟨floor, hFloor⟩ := (hShape m).lower
  let _ := (planarEntranceMeasure_distributionalFlux (H := -floor) (hD m) (hShape m).upper
    (by simpa only [neg_neg] using hFloor)).1
  have hμ (V : Submodule ℝ (Ambient ((n+1)+1))) (hV : 2 ≤ Module.finrank ℝ Vᗮ)
      (p x : Ambient ((n+1)+1)) (S w : ℝ) (hS : 0 < S) (hw : 0 < w) :
      μ.real (entryTube {z | z-p ∈ V} w ∩ ball x S) ≤
        a * (w/S)^γ * μ.real (ball x (2*S)) := by
    have hw' := div_pos hw hS
    by_cases hh : w/S < 1
    · have h := hTube (hD m) (hShape m) V hV p x S hS (w/S) hw' hh
      rw [div_mul_cancel₀ _ hS.ne'] at h
      exact h.trans (by dsimp [a]; gcongr; linarith)
    · have hpow : 1 ≤ (w/S)^γ := Real.one_le_rpow (le_of_not_gt hh) hγ.le
      have hm : μ.real (entryTube {z | z-p ∈ V} w ∩ ball x S) ≤
          μ.real (ball x (2*S)) := measureReal_mono
            (inter_subset_right.trans (ball_subset_ball (by linarith))) measure_ball_lt_top.ne
      have haa : 1 ≤ a := by dsimp [a]; linarith
      exact hm.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
        (one_le_mul_of_one_le_of_one_le haa hpow))
  let E (k : ℕ) (i : J m k) :=
    entryTube {z | z-anchor m k i ∈ direction m k i} (G*s) ∩
      ball (center m k i) (R*terminalBlockSide l k)
  let F (i : Bool) := entryTube (tip i).points (Gtip*t) ∩ ball o R₀
  let U := ⋃ k ∈ (Finset.range (m+j/2+1) : Finset ℕ), ⋃ i, E k i
  let V := ⋃ i, F i
  have hE (k : ℕ) (i : J m k) : E k i ⊆ Z :=
    inter_subset_right.trans ((ball_subset_ball
      (by linarith [mul_pos hR (terminalBlockSide_pos hl k)])).trans (hEncl m k i))
  have hF (i : Bool) : F i ⊆ Z := inter_subset_right.trans (ball_subset_ball (by linarith))
  have hU : U ⊆ Z := iUnion₂_subset (fun k _ ↦ iUnion_subset (hE k))
  have hV : V ⊆ Z := iUnion_subset hF
  have hZf : μ Z ≠ ∞ := measure_ball_lt_top.ne
  have hEach (k : ℕ) (i : J m k) : μ.real (E k i) ≤
      (a * (G/R)^γ * (s/terminalBlockSide l k)^γ) *
        μ.real (ball (center m k i) (2*(R*terminalBlockSide l k))) := by
    have hh := hμ _ (hCodim m k i) (anchor m k i) (center m k i)
      (R*terminalBlockSide l k) (G*s) (mul_pos hR (terminalBlockSide_pos hl k))
      (mul_pos hG (terminalBlockSide_pos hl (m+j)))
    have he : G*s/(R*terminalBlockSide l k) = (G/R)*(s/terminalBlockSide l k) := by ring
    rwa [he, Real.mul_rpow (div_nonneg hG.le hR.le)
      (div_nonneg hs.le (terminalBlockSide_pos hl k).le), ← mul_assoc] at hh
  have hByScale (k : ℕ) :
      μ.real (⋃ i, E k i) ≤
        (a*(G/R)^γ*(Q:ℝ))*(s/terminalBlockSide l k)^γ*μ.real Z := by
    have hw : 0 ≤ a*(G/R)^γ*(s/terminalBlockSide l k)^γ :=
      mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (div_nonneg hG.le hR.le) _))
        (Real.rpow_nonneg (div_nonneg hs.le (terminalBlockSide_pos hl k).le) _)
    let L := fun i : J m k ↦ ball (center m k i) (2*(R*terminalBlockSide l k))
    have hp := recording_mass_sum_le_of_overlap μ L Z measurableSet_ball hZf
      (fun _ ↦ measurableSet_ball) (hEncl m k) Q (hOverlap m k)
    calc
      _ ≤ ∑ i, μ.real (E k i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, (a*(G/R)^γ*(s/terminalBlockSide l k)^γ)*μ.real (L i) :=
        Finset.sum_le_sum (fun i _ ↦ hEach k i)
      _ = (a*(G/R)^γ*(s/terminalBlockSide l k)^γ)*∑ i, μ.real (L i) := (Finset.mul_sum ..).symm
      _ ≤ (a*(G/R)^γ*(s/terminalBlockSide l k)^γ)*((Q:ℝ)*μ.real Z) :=
        mul_le_mul_of_nonneg_left hp hw
      _ = _ := by ring
  have hCoarse : μ.real U ≤ (a*(G/R)^γ*(Q:ℝ)/(1-q))*q^(j/2)*μ.real Z := by
    have hh := terminal_coarse_weight_sum hl hγ m j
    let J₀ := Finset.range (m+j/2+1)
    have hUnion := measureReal_biUnion_finset_le (μ := μ) J₀ (fun k ↦ ⋃ i, E k i)
    calc
      _ ≤ ∑ k ∈ J₀, μ.real (⋃ i, E k i) := hUnion
      _ ≤ ∑ k ∈ J₀, (a*(G/R)^γ*(Q:ℝ))*(s/terminalBlockSide l k)^γ*μ.real Z :=
        Finset.sum_le_sum (fun k _ ↦ hByScale k)
      _ = (a*(G/R)^γ*(Q:ℝ))*(∑ k ∈ J₀, (s/terminalBlockSide l k)^γ)*μ.real Z := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (a*(G/R)^γ*(Q:ℝ))*(q^(j/2)/(1-q))*μ.real Z := by gcongr
      _ = _ := by ring
  have hTip (i : Bool) : μ.real (F i) ≤ (a*(Gtip*l/R₀)^γ)*q^(j/2)*μ.real Z := by
    have hh := hμ (tip i).direction (tip i).codim (tip i).anchor o R₀ (Gtip*t) hR₀
      (mul_pos hGtip (terminalBlockSide_pos hl (j/2)))
    have he : Gtip*t/R₀ = (Gtip*l/R₀)*resetOctadicSide (j/2) := by dsimp [t, terminalBlockSide]; ring
    rw [he, Real.mul_rpow (by positivity) (resetOctadicSide_pos _).le,
      resetOctadicSide_rpow, ← mul_assoc] at hh
    simpa only [F, TerminalAffineCut.points, q, Z] using hh
  have hFine : μ.real V ≤ (2*(a*(Gtip*l/R₀)^γ))*q^(j/2)*μ.real Z := by
    calc
      _ ≤ ∑ i, μ.real (F i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Bool, (a*(Gtip*l/R₀)^γ)*q^(j/2)*μ.real Z :=
        Finset.sum_le_sum (fun i _ ↦ hTip i)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hTail : μ.real (tail m j) ≤ B*q^(j/2)*μ.real Z := by
    calc
      _ ≤ μ.real (U ∪ V) := measureReal_mono (hCover m j)
        (measure_ne_top_of_subset (union_subset hU hV) hZf)
      _ ≤ μ.real U + μ.real V := measureReal_union_le _ _
      _ ≤ _ := (add_le_add hCoarse hFine).trans_eq (by dsimp [B]; ring)
  calc
    _ ≤ (B*q^(j/2)*μ.real Z) / μ.real (root m) :=
      div_le_div_of_nonneg_right hTail (hroot m).le
    _ = (B*q^(j/2))*(μ.real Z / μ.real (root m)) := mul_div_assoc ..
    _ ≤ (B*q^(j/2))*N := by
      gcongr
      exact (div_le_iff₀ (hroot m)).2 (hRatio m)
    _ ≤ (B*N+1)*(8:ℝ)^γ*(8:ℝ)^(-(γ/2)*(j:ℝ)) := by
      have h0 := terminal_half_age_power hγ j
      calc
        _ = (B*N)*q^(j/2) := by ring
        _ ≤ (B*N+1)*((8:ℝ)^γ*(8:ℝ)^(-(γ/2)*(j:ℝ))) := by gcongr; linarith
        _ = _ := by ring

theorem phase_planar_terminal_tail_of_recorded_cuts {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {l R G Gtip R₀ N : ℝ} (hl : 0 < l) (hR : 0 < R) (hG : 0 < G)
    (hGtip : 0 < Gtip) (hR₀ : 0 < R₀) (hN : 0 ≤ N) (Q : ℕ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (D : ℕ → Set (Ambient ((n+1)+1))) (hD : ∀ m, IsOpen (D m))
        (_hShape : ∀ m, OutwardPhaseModels (n+1) K M τ (D m))
        (root : ℕ → Set (Ambient ((n+1)+1))) (o : Ambient ((n+1)+1))
        (_hroot : ∀ m, 0 < (planarEntranceMeasure (hD m)).real (root m))
        (_hRatio : ∀ m, (planarEntranceMeasure (hD m)).real (ball o (2*R₀)) ≤
          N * (planarEntranceMeasure (hD m)).real (root m))
        (J : ℕ → ℕ → Type*) [∀ m k, Fintype (J m k)]
        (center : ∀ m k, J m k → Ambient ((n+1)+1))
        (direction : ∀ m k, J m k → Submodule ℝ (Ambient ((n+1)+1)))
        (anchor : ∀ m k, J m k → Ambient ((n+1)+1))
        (_hCodim : ∀ m k i, 2 ≤ Module.finrank ℝ (direction m k i)ᗮ)
        (_hEncl : ∀ m k i, ball (center m k i) (2*(R*terminalBlockSide l k)) ⊆ ball o (2*R₀))
        (_hOverlap : ∀ m k x, ({i : J m k | x ∈
          ball (center m k i) (2*(R*terminalBlockSide l k))} : Set (J m k)).ncard ≤ Q)
        (tip : Bool → ℝ) (tail : ℕ → ℕ → Set (Ambient ((n+1)+1)))
        (_hCover : ∀ m j, tail m j ⊆
          (⋃ k ∈ (Finset.range (m+j/2+1) : Finset ℕ), ⋃ i : J m k,
            entryTube {z | z-anchor m k i ∈ direction m k i}
              (G*terminalBlockSide l (m+j)) ∩ ball (center m k i) (R*terminalBlockSide l k)) ∪
          (⋃ i : Bool, entryTube (terminalCapTipPlane (tip i))
            (Gtip*terminalBlockSide l (j/2)) ∩ ball o R₀)),
      ∀ m j, (planarEntranceMeasure (hD m)).real (tail m j) /
        (planarEntranceMeasure (hD m)).real (root m) ≤ C * (8:ℝ)^(-γ*(j:ℝ)) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := phase_planar_terminal_tail_of_affine_tip_records (n := n)
    hK hM hτ hτK hl hR hG hGtip hR₀ hN Q
  refine ⟨C,γ,hC,hγ,?_⟩
  intro D hD hShape root o hroot hRatio J _ center direction anchor hCodim hEncl hOverlap tip tail hCover
  exact h D hD hShape root o hroot hRatio J center direction anchor hCodim hEncl hOverlap
    (fun i ↦ terminalCapTipCut (tip i)) tail (by simpa only [terminalCapTipCut_points] using hCover)


/-- In the thin root aperture, failing the parent-wall distance test
places the foot near one of the actual affine codimension-two wall
edges, rather than only near a vertical wall. -/
theorem thin_parent_wall_near_affine_cut {P : Set (Ambient n)}
    {o u : Ambient (n+1)} {ell b' δ : ℝ}
    (hP : P = {v | ∀ i : Fin n, |v i-o i.castSucc| < ell/2})
    (hPne : Pᶜ.Nonempty) (hb' : 0 ≤ b')
    (hThin : u ∈ closedThinPyramid o ell b') (hδ : resetWall P u < δ) :
    ∃ i : Fin n, ∃ e : Bool, u ∈ entryTube (pyramidWallEdge o ell i e) ((1+b')*δ) := by
  obtain ⟨v,hv,hDist⟩ := (infDist_lt_iff hPne).mp hδ
  have hex : ∃ i : Fin n, ell/2 ≤ |v i-o i.castSucc| := by
    by_contra! hh
    exact hv (hP.symm ▸ hh)
  obtain ⟨i, hi⟩ := hex
  have hcoord : |v i-u i.castSucc| ≤ dist (dropLast u) v := by
    change |v i-(dropLast u) i| ≤ dist (dropLast u) v
    rw [dist_comm]
    simpa only [Real.dist_eq] using PiLp.dist_apply_le v (dropLast u) i
  have hdiff : |v i-o i.castSucc| - |u i.castSucc-o i.castSucc| ≤ |v i-u i.castSucc| := by
    have hh := abs_sub_abs_le_abs_sub (v i-o i.castSucc) (u i.castSucc-o i.castSucc)
    rw [show (v i-o i.castSucc)-(u i.castSucc-o i.castSucc) = v i-u i.castSucc by ring] at hh
    exact hh
  have hgap : pyramidWallGap o ell i u < δ := by
    dsimp [pyramidWallGap]
    linarith
  obtain ⟨e, he⟩ := thin_pyramid_wall_tube hb' hThin i hgap
  exact ⟨i,e,he⟩

private theorem terminalBlockSide_antitone {l : ℝ} (hl : 0 ≤ l) :
    Antitone (terminalBlockSide l) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (monotone_resetOctadicSide h) hl

/-- In a rising ramp, displacing a point by at most a fixed multiple of
the test side enlarges a coarse recording tube by that multiple. A fine
record is absorbed by the actual cap-tip tube, with no summation over its
unresolved chart scale. -/
theorem displaced_ramp_cut_at_coarse_record_or_tip
    {l W D G R : ℝ} (hl : 0 < l) (hW : 0 < W) (hD : 0 ≤ D) (hG : 0 < G)
    {m j a b : ℕ} (hb : b ≤ m)
    {tip y : ℝ} {c v : Ambient (n+1)} (hc : c.ofLp (Fin.last n) = 0)
    (hv : |v.ofLp (Fin.last n)| ≤ D)
    (hp : 0 ≤ (y-tip)/(W*l)) (hp' : (y-tip)/(W*l) ≤ resetOctadicSide a)
    (x : Ambient ((n+1)+1))
    {J : ℕ → Type*} (center : ∀ k, J k → Ambient ((n+1)+1))
    (edge : ∀ k, J k → Set (Ambient ((n+1)+1))) :
    let z := horizontalLayer y (c + (l*((y-tip)/(W*l))) • v)
    dist x z < G*terminalBlockSide l (m+j) →
    (a+b ≤ m+j/2 → ∃ i : J (a+b), z ∈ edge (a+b) i ∧
      dist z (center (a+b) i) ≤ R*terminalBlockSide l (a+b)) →
    (∃ k ≤ m+j/2, ∃ i : J k, x ∈ entryTube (edge k i) (G*terminalBlockSide l (m+j)) ∩
      ball (center k i) ((R+G)*terminalBlockSide l k)) ∨
      x ∈ entryTube (terminalCapTipPlane tip) ((D+W+G)*terminalBlockSide l (j/2)) := by
  intro z hx hRecord
  by_cases hk : a+b ≤ m+j/2
  · obtain ⟨i, hplane, hnear⟩ := hRecord hk
    refine Or.inl ⟨a+b, hk, i, (infDist_le_dist_of_mem hplane).trans_lt hx, ?_⟩
    have hs : terminalBlockSide l (m+j) ≤ terminalBlockSide l (a+b) :=
      terminalBlockSide_antitone hl.le (by omega)
    change dist x (center _ i) < _
    have ht := dist_triangle x z (center (a+b) i)
    have h1 := hx.trans_le (mul_le_mul_of_nonneg_left hs hG.le)
    rw [add_mul]
    linarith
  · have hTip := fine_ramp_cut_near_tip hl hW hD hb (lt_of_not_ge hk) hc hv hp hp'
    have hs : terminalBlockSide l (m+j) ≤ terminalBlockSide l (j/2) :=
      terminalBlockSide_antitone hl.le (by omega)
    have hδ := hx.trans_le (mul_le_mul_of_nonneg_left hs hG.le)
    right
    change infDist x (terminalCapTipPlane tip) < _
    have hh := infDist_le_infDist_add_dist (x := x) (y := z) (s := terminalCapTipPlane tip)
    change infDist z (terminalCapTipPlane tip) ≤ _ at hTip
    rw [add_mul]
    linarith


/-- The terminal length tail of the physical root is the age tail of its
push-forward address law. The geometric ratio is the parameter used in the
stationary age estimate in `GainFromLists`. -/
theorem root_address_age_tail_of_physical_terminal_tail
    {d : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure (Ambient d)) (B : Set (Ambient d))
    (code : Ambient d → ℕ → ι) (hcode : Measurable code)
    (age : ι → ℕ) {l C γ : ℝ} (hl : 0 < l) (m : ℕ)
    (hTail : ∀ j : ℕ, μ.real (B ∩
      {x | terminalBlockSide l (m + age (code x 0)) < terminalBlockSide l (m+j)}) /
        μ.real B ≤ C * (8:ℝ)^(-γ*(j:ℝ))) (j : ℕ) :
    ((normalizeOn μ B).map code).real {w | j < age (w 0)} ≤ C * (((8:ℝ)^(-γ))^j) := by
  have he : MeasurableSet {w : ℕ → ι | j < age (w 0)} :=
    (measurableSet_lt measurable_const ((measurable_of_countable age).comp (measurable_pi_apply 0)))
  rw [map_measureReal_apply hcode he, normalizeOn, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, measureReal_restrict_apply (he.preimage hcode), inv_mul_eq_div, inter_comm]
  have hAnt : StrictAnti (terminalBlockSide l) := by
    intro k k' h
    exact mul_lt_mul_of_pos_left
      (pow_right_strictAnti₀ (by norm_num : 0 < (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ < 1) h) hl
  have hEq : code ⁻¹' {w | j < age (w 0)} =
      {x | terminalBlockSide l (m + age (code x 0)) < terminalBlockSide l (m+j)} := by
    ext x
    change (j < age (code x 0)) ↔ terminalBlockSide l (m + age (code x 0)) < terminalBlockSide l (m+j)
    rw [hAnt.lt_iff_gt]
    omega
  rw [hEq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
  exact hTail j


/-- The physical rising-ramp band between successive octadic amplitude
levels, with the upper edge assigned to this band. -/
def terminalRampBand (tip W l : ℝ) (a : ℕ) : Set ℝ :=
  Ioc (tip + W * terminalBlockSide l (a+1)) (tip + W * terminalBlockSide l a)

theorem mem_terminalRampBand_iff {tip W l y : ℝ} (hl : 0 < l) (hW : 0 < W) (a : ℕ) :
    y ∈ terminalRampBand tip W l a ↔
      resetOctadicSide (a+1) < (y-tip)/(W*l) ∧ (y-tip)/(W*l) ≤ resetOctadicSide a := by
  unfold terminalRampBand terminalBlockSide
  rw [mem_Ioc, lt_div_iff₀ (mul_pos hW hl), div_le_iff₀ (mul_pos hW hl)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- At effective depth (a+b), the physical band can be split into
equal segments of lengths between one half and one full recording side.
The midpoints cover the entire half-open band and distinct midpoints
are separated by at least half a recording side. -/
theorem exists_terminalRampBand_midpoints {tip W l : ℝ}
    (hl : 0 < l) (hW : (8:ℝ)/7 ≤ W) (a b : ℕ) :
    ∃ (N : ℕ) (d : ℝ), 0 < N ∧
      terminalBlockSide l (a+b)/2 ≤ d ∧ d ≤ terminalBlockSide l (a+b) ∧
      let left := tip + W * terminalBlockSide l (a+1)
      let middle := fun i : Fin N ↦ left + ((i : ℝ)+1/2)*d
      left + (N : ℝ)*d = tip + W * terminalBlockSide l a ∧
      (∀ y ∈ terminalRampBand tip W l a, ∃ i : Fin N, |y-middle i| ≤ d/2) ∧
      ∀ i j : Fin N, i ≠ j → terminalBlockSide l (a+b)/2 ≤ |middle i - middle j| := by
  let left := tip + W*terminalBlockSide l (a+1)
  let right := tip + W*terminalBlockSide l a
  let w := right-left
  let s := terminalBlockSide l (a+b)
  have hs : 0 < s := terminalBlockSide_pos hl _
  have hwEq : w = ((7:ℝ)/8)*W*terminalBlockSide l a := by
    have hh : resetOctadicSide (a+1) = resetOctadicSide a / 8 := by
      linarith [resetOctadicSide_succ_mul a]
    dsimp [w, right, left, terminalBlockSide]
    rw [hh]
    ring
  have hsw : s ≤ w := by
    have hA : 1 ≤ ((7:ℝ)/8)*W := by linarith
    rw [hwEq]
    exact (terminalBlockSide_antitone hl.le (Nat.le_add_right a b)).trans
      (le_mul_of_one_le_left (terminalBlockSide_pos hl a).le hA)
  have hw : 0 < w := hs.trans_le hsw
  let N := ⌈w/s⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos hw hs)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNlo : w/s ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ w/s+1 := (Nat.ceil_lt_add_one (div_nonneg hw.le hs.le)).le
  let d := w/(N:ℝ)
  have hd : 0 < d := div_pos hw hNreal
  have hd₁ : s/2 ≤ d := by
    apply (le_div_iff₀ hNreal).mpr
    have HH := mul_le_mul_of_nonneg_right hNhi hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at HH
    nlinarith
  have hd₂ : d ≤ s := by
    apply (div_le_iff₀ hNreal).mpr
    have hh := (div_le_iff₀ hs).mp hNlo
    nlinarith
  have hEnd : left + (N : ℝ)*d = right := by
    dsimp [d, w]
    rw [mul_div_cancel₀ _ hNreal.ne']
    ring
  refine ⟨N, d, hN, hd₁, hd₂, hEnd, ?_, ?_⟩
  · intro y hy
    have hyl : left < y := hy.1
    have hyr : y ≤ right := hy.2
    let k := ⌈(y-left)/d⌉₊
    have hky : 0 < (y-left)/d := div_pos (sub_pos.mpr hyl) hd
    have hk : 0 < k := Nat.ceil_pos.mpr hky
    have hkN : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (by linarith))
    let i : Fin N := ⟨k-1, by omega⟩
    refine ⟨i, ?_⟩
    have hcast : (i : ℝ) = (k : ℝ)-1 := by
      change ((k-1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlow : ((k : ℝ)-1)*d < y-left := (lt_div_iff₀ hd).mp
      (by linarith [Nat.ceil_lt_add_one hky.le])
    have hhi : y-left ≤ (k : ℝ)*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
    change |y - (left + ((i : ℝ)+1/2)*d)| ≤ d/2
    rw [hcast, abs_le]
    constructor <;> nlinarith
  · intro i j hij
    have hij' : i.val ≠ j.val := Fin.val_injective.ne hij
    have hdist : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij' with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have hh : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
        linarith
    change s/2 ≤ |(left + ((i : ℝ)+1/2)*d) - (left + ((j : ℝ)+1/2)*d)|
    rw [show (left+((i:ℝ)+1/2)*d)-(left+((j:ℝ)+1/2)*d) = ((i:ℝ)-(j:ℝ))*d by ring,
      abs_mul, abs_of_pos hd]
    exact hd₁.trans (le_mul_of_one_le_left hd.le hdist)

/-- Recording finitely many prototype edge types at the same center
multiplies the overlap bound only by the number of types. -/
theorem recording_overlap_with_edge_types {d : ℕ} {I J : Type*} [Fintype J]
    (c : I → Ambient d) (r : ℝ) (Q : ℕ)
    (hQ : ∀ x, ({i : I | x ∈ ball (c i) r} : Set I).ncard ≤ Q) :
    ∀ x, ({p : I × J | x ∈ ball (c p.1) r} : Set (I × J)).ncard ≤ Q*Fintype.card J := by
  intro x
  rw [show {p : I × J | x ∈ ball (c p.1) r} =
    {i : I | x ∈ ball (c i) r} ×ˢ (univ : Set J) from by ext p; simp]
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (hQ x)

end

end ABG5
