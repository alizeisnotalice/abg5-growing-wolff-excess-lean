module

public import ABG5.G26TerminalMass
public import ABG5.PhysicalTerminalTail
public import ABG5.TiltedTerminalCoverage

/-! Locations of small actual terminal supports after the full repetition. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

private theorem side_antitone_for_terminal_clearance : Antitone resetOctadicSide := by
  intro a b hab
  rw [show b = a+(b-a) from (Nat.add_sub_of_le hab).symm,resetOctadicSide,pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem physical_clearance_short_site {d : ℕ} {bad P : Set (Ambient d)}
    {e f : Ambient (d+1) ≃ᵢ Ambient (d+1)} {A : ℝ} {m j k : ℕ} {i : Grid d}
    (h : ResetOctadicMaximal (resetOctadicClearance bad P e f) A m k i)
    (hSmall : resetOctadicSide k < resetOctadicSide (m+j)) (hFactor : 0 < A+Real.sqrt d)
    {v : Ambient d} (hv : v ∈ resetOctadicCube k i) :
    resetOctadicClearance bad P e f v < 8*(A+Real.sqrt d)*resetOctadicSide (m+j) := by
  have hK : m+j < k := lt_of_not_ge (fun hk ↦ hSmall.not_ge (side_antitone_for_terminal_clearance hk))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hh := h.clearance_lt_of_rejected_parent (show m ≤ k by omega) hv
  exact hh.trans (mul_lt_mul_of_pos_left hSmall (by positivity))

private theorem dist_reset_base_points {d : ℕ} (u v : Ambient d) :
    dist (resetFrameBasePoint u) (resetFrameBasePoint v) = dist u v := by
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_castSucc]
  simp [resetFrameBasePoint]

/-- A rejected parent localizes even a full-depth descendant in the
closure of its support. The nearby witness on a face is on the actual
patch frontier. The other case lies close to a basal root wall edge. -/
theorem TiltedTerminalSite.short_closedSupport_near_patchFrontier_or_affineWall
    {d : ℕ} {C : Type*} {chart : C → TiltedTerminalChart d} {A : ℝ} {m : ℕ}
    {P : Set (Ambient d)} {o : Ambient (d+1)}
    (s : TiltedTerminalSite chart P (IsometryEquiv.refl _) A m)
    (hBase : P = {v : Ambient d | ∀ i : Fin d, |v i-o i.castSucc| < 1/2})
    (hPne : Pᶜ.Nonempty)
    (hd : 0 < d) (hA : 0 < A) {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hThin : ∀ y ∈ (chart s.1.1).physicalPatch, dropLast y ∈ P → y ∈ closedThinPyramid o 1 η)
    (j : ℕ) (hSmall : s.width < resetOctadicSide (m+j)) {x : Ambient (d+1)}
    (hx : x ∈ closure (s.support b)) :
    let r := resetOctadicSide (m+j)
    let F := 1+b+(1+η)*(8*(A+Real.sqrt d))
    (∃ v ∈ frontier (chart s.1.1).patch,
      dist x ((chart s.1.1).pose (resetFrameBasePoint v)) < F*r) ∨
    ∃ i : Fin d, ∃ e : Bool, x ∈ entryTube (pyramidWallEdge o 1 i e) (F*r) := by
  intro r F
  have hr : 0 < r := resetOctadicSide_pos _
  obtain ⟨y,hy,hyx⟩ := (Metric.mem_closure_iff.mp hx) r hr
  obtain ⟨z,hz,rfl⟩ := hy
  let e := (chart s.1.1).pose
  let v := dropLast z
  let f := e (resetFrameBasePoint v)
  have hv : v ∈ resetOctadicCube s.1.2.1 s.1.2.2 := by
    by_contra hn
    have h0 : resetWall (resetOctadicCube s.1.2.1 s.1.2.2) z = 0 := infDist_zero_of_mem hn
    have h : |z (Fin.last d)| < b*resetWall (resetOctadicCube s.1.2.1 s.1.2.2) z := hz
    rw [h0,mul_zero] at h
    exact h.not_ge (abs_nonneg _)
  have hV : v ∈ (chart s.1.1).patch := by
    have hC := (s.2.1.2 v hv).trans (min_le_left _ _)
    by_contra h
    rw [infDist_zero_of_mem h] at hC
    exact (mul_pos hA (resetOctadicSide_pos _)).not_ge hC
  have hΔ : dist x f < (1+b)*r := by
    have hFoot : dist (e z) f < b*r := by
      dsimp [f]
      rw [e.dist_eq,resetFrameBasePoint_drop_eq_foot,dist_comm z (resetFrameFoot z)]
      change dist (down z (z (Fin.last d))) z < _
      rw [resetFrame_normal_dist]
      exact (show |z (Fin.last d)| < b*resetWall (resetOctadicCube s.1.2.1 s.1.2.2) z from hz).trans
        ((mul_le_mul_of_nonneg_left (resetOctadicCube_wall_le hd z hv) hb.le).trans_lt
          (mul_lt_mul_of_pos_left hSmall hb))
    have hyx' : dist x (e z) < r := hyx
    exact (dist_triangle x (e z) f).trans_lt (by rw [add_mul,one_mul]; linarith)
  let B := 8*(A+Real.sqrt d)
  have hB : 0 < B := by dsimp [B]; positivity
  have hFactor : 0 < A + Real.sqrt d := by positivity
  have hC := physical_clearance_short_site s.2 hSmall hFactor hv
  change min (infDist v (chart s.1.1).patchᶜ) (resetWall P f) < B*r at hC
  rcases min_lt_iff.mp hC with hFace | hRoot
  · left
    obtain ⟨w,hw,hDist⟩ := exists_mem_frontier_infDist_compl_eq_dist hV
      (nonempty_compl.mp (chart s.1.1).patch_compl_nonempty)
    refine ⟨w,hw,?_⟩
    have hStep : dist f (e (resetFrameBasePoint w)) < B*r := by
      rw [show dist f (e (resetFrameBasePoint w)) = dist v w from
        (e.dist_eq _ _).trans (dist_reset_base_points _ _),← hDist]
      exact hFace
    have hBound : (1+b)*r+B*r ≤ F*r := by
      change (1+b)*r+B*r ≤ (1+b+(1+η)*B)*r
      nlinarith [mul_nonneg hη (mul_nonneg hB.le hr.le)]
    exact ((dist_triangle x f _).trans_lt (add_lt_add hΔ hStep)).trans_le hBound
  · right
    have hF : f ∈ (chart s.1.1).physicalPatch := ⟨v,hV,rfl⟩
    have hPpos : 0 < resetWall P f := (mul_pos hA (resetOctadicSide_pos _)).trans_le
      ((s.2.1.2 v hv).trans (min_le_right _ _))
    have hfP : dropLast f ∈ P := by
      by_contra hNot
      exact hPpos.ne' (infDist_zero_of_mem hNot)
    obtain ⟨i,u,hu⟩ := thin_parent_wall_near_affine_cut (P := P) (o := o)
      (ell := 1) (u := f) hBase hPne hη (hThin f hF hfP) hRoot
    refine ⟨i,u,?_⟩
    have hOne := infDist_le_infDist_add_dist (x := x) (y := f) (s := pyramidWallEdge o 1 i u)
    change infDist f (pyramidWallEdge o 1 i u) < (1+η)*(B*r) at hu
    change infDist x (pyramidWallEdge o 1 i u) < F*r
    change _ < (1+b+(1+η)*B)*r
    rw [add_mul, mul_assoc]
    linarith

/-- The centered physical root is a special case of the rejected-parent
clearance estimate. -/
theorem TiltedTerminalSite.short_closedSupport_near_patchFrontier_or_rootWall
    {d : ℕ} {C : Type*} {chart : C → TiltedTerminalChart d} {A : ℝ} {m : ℕ}
    (s : TiltedTerminalSite chart (sweepUnitBase d) (IsometryEquiv.refl _) A m)
    (hd : 0 < d) (hA : 0 < A) {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hThin : (chart s.1.1).physicalPatch ⊆ closedThinPyramid 0 1 η)
    (j : ℕ) (hSmall : s.width < resetOctadicSide (m+j)) {x : Ambient (d+1)}
    (hx : x ∈ closure (s.support b)) :
    let r := resetOctadicSide (m+j)
    let F := 1+b+(1+η)*(8*(A+Real.sqrt d))
    (∃ v ∈ frontier (chart s.1.1).patch,
      dist x ((chart s.1.1).pose (resetFrameBasePoint v)) < F*r) ∨
    ∃ i : Fin d, ∃ e : Bool, x ∈ entryTube (pyramidWallEdge 0 1 i e) (F*r) := by
  have hPne : (sweepUnitBase d)ᶜ.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1:ℝ)),fun h ↦ ?_⟩
    have he : |(1:ℝ)| < 1/2 := h ⟨0,hd⟩
    norm_num at he
  exact s.short_closedSupport_near_patchFrontier_or_affineWall (o := 0)
    (by ext u; simp [sweepUnitBase]) hPne hd hA hb hη (fun _ hy _ ↦ hThin hy) j hSmall hx

end

end ABG5
