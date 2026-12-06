module

public import ABG5.Grid
public import ABG5.ResetPhaseComparison
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology NNReal

section FlatDisk

variable {E : Type*} [NormedAddCommGroup E]

private theorem UniformPhaseCurves.no_cross_flat_disk {U : Set E} {K R r : ℝ}
    {z : E} {height : E → ℝ} (hU : UniformPhaseCurves U K) (hK : 0 < K)
    (hh : Continuous height) (hrR : (1+2*K)*r ≤ R)
    (hdisk : ∀ x ∈ ball z R, height x = 0 → x ∉ U)
    {x y : E} (hx : x ∈ U ∩ ball z r) (hy : y ∈ U ∩ ball z r)
    (hx' : height x < 0) (hy' : 0 < height y) : False := by
  obtain ⟨p, hp₀, hp₁, hpLip, hpBall⟩ := hU x hx.1 y hy.1
  let C : ℝ≥0 := ⟨K*dist x y, mul_nonneg hK.le dist_nonneg⟩
  have hpCont : ContinuousOn p (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.continuousOn (K := C)
    exact lipschitzOnWith_iff_dist_le_mul.mpr
      (fun s hs t ht => by
        change dist (p s) (p t) ≤ K*dist x y*dist s t
        rw [Real.dist_eq]
        exact hpLip s hs t ht)
  have hph : ContinuousOn (height ∘ p) (Icc (0:ℝ) 1) :=
    hh.comp_continuousOn hpCont
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc zero_le_one hph
    (show (0:ℝ) ∈ Icc ((height ∘ p) 0) ((height ∘ p) 1) by
      simpa [Function.comp_def, hp₀, hp₁] using And.intro hx'.le hy'.le)
  change height (p t) = 0 at ht₀
  have hti : t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      rw [← he, hp₀] at ht₀
      linarith
    · intro he
      rw [he, hp₁] at ht₀
      linarith
  have hxy : x ≠ y := by
    intro he
    rw [he] at hx'
    linarith
  have hclear : 0 < min t (1-t) * dist x y / K :=
    div_pos (mul_pos (lt_min hti.1 (sub_pos.mpr hti.2)) (dist_pos.mpr hxy)) hK
  have hpu := hpBall t ht (mem_ball_self hclear)
  have hxd : dist x z < r := hx.2
  have hyd : dist y z < r := hy.2
  have hdxy : dist x y < 2*r := by linarith [dist_triangle x z y, dist_comm z y]
  have hdpx : dist (p t) x ≤ K*dist x y := by
    have hh' := hpLip t ht 0 (left_mem_Icc.mpr zero_le_one)
    rw [hp₀, sub_zero, abs_of_nonneg ht.1] at hh'
    exact hh'.trans (mul_le_of_le_one_right (mul_nonneg hK.le dist_nonneg) ht.2)
  have hinside : dist (p t) z < R := by
    have hmul := mul_lt_mul_of_pos_left hdxy hK
    exact lt_of_lt_of_le (by linarith [dist_triangle (p t) x z]) hrR
  exact hdisk (p t) hinside ht₀ hpu

private theorem UniformPhaseModel.phase_corkscrew_centers {D : Set E} {K : ℝ}
    (hD : UniformPhaseModel D K) (hK : 0 < K) {x : E} (hx : x ∈ frontier D)
    {r : ℝ} (hr : 0 < r) :
    (∃ p ∈ ball x r, p ∈ D) ∧ ∃ q ∈ ball x r, q ∈ (closure D)ᶜ := by
  obtain ⟨p, q, hp, hq⟩ := hD.corkscrews x hx r hr
  have hpos : 0 < (1/K)*r := mul_pos (one_div_pos.mpr hK) hr
  exact ⟨⟨p, (hp (mem_ball_self hpos)).2, (hp (mem_ball_self hpos)).1⟩,
    ⟨q, (hq (mem_ball_self hpos)).2, (hq (mem_ball_self hpos)).1⟩⟩

/-- A boundary disk in a continuous zero set separates the two uniform open
phases on the smaller ball, provided the ball contains both signs. A
path crossing the zero set stays in the larger ball by its uniform length
bound. Corkscrews rule out additional boundary points on either side. -/
theorem flat_disk_phase_alternatives {D : Set E} {z : E} {K R r : ℝ} {height : E → ℝ}
    (hD : UniformPhaseModel D K) (hK : 0 < K) (hh : Continuous height)
    (hz : z ∈ frontier D) (hr : 0 < r) (hrR : (1+2*K)*r ≤ R)
    (hdisk : ∀ x ∈ ball z R, height x = 0 → x ∈ frontier D)
    (hminus : ∃ x ∈ ball z r, height x < 0)
    (hplus : ∃ x ∈ ball z r, 0 < height x) :
    (∀ x ∈ ball z r, (x ∈ D ↔ 0 < height x) ∧
      (x ∈ (closure D)ᶜ ↔ height x < 0)) ∨
    (∀ x ∈ ball z r, (x ∈ D ↔ height x < 0) ∧
      (x ∈ (closure D)ᶜ ↔ 0 < height x)) := by
  have hrle : r ≤ R := by nlinarith
  have hfront : frontier D = closure D \ D := by rw [frontier, hD.isOpen.interior_eq]
  have hxphase {x : E} : x ∈ D ∨ x ∈ (closure D)ᶜ ∨ x ∈ frontier D := by
    rw [hfront]
    by_cases hx : x ∈ D
    · exact Or.inl hx
    by_cases hxc : x ∈ closure D
    · exact Or.inr (Or.inr ⟨hxc, hx⟩)
    · exact Or.inr (Or.inl hxc)
  have hzeroD (x : E) (hx : x ∈ ball z R) (h : height x = 0) : x ∉ D := by
    have hf := hdisk x hx h
    rw [hfront] at hf
    exact hf.2
  have hzeroE (x : E) (hx : x ∈ ball z R) (h : height x = 0) : x ∉ (closure D)ᶜ :=
    fun he => he (frontier_subset_closure (hdisk x hx h))
  have hnoD {x y : E} (hx : x ∈ D ∩ ball z r) (hy : y ∈ D ∩ ball z r) :=
    hD.fluid.no_cross_flat_disk hK hh hrR hzeroD hx hy
  have hnoE {x y : E} (hx : x ∈ (closure D)ᶜ ∩ ball z r)
      (hy : y ∈ (closure D)ᶜ ∩ ball z r) :=
    hD.exterior.no_cross_flat_disk hK hh hrR hzeroE hx hy
  have no_frontier (P : Set E) (hPopen : IsOpen P)
      (hAvoidPhase : (∀ x ∈ P, x ∉ D) ∨ (∀ x ∈ P, x ∉ (closure D)ᶜ)) :
      ∀ x ∈ P, x ∉ frontier D := by
    intro x hx hf
    obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp hPopen x hx
    obtain ⟨⟨p, hp, hpD⟩, ⟨q, hq, hqE⟩⟩ := hD.phase_corkscrew_centers hK hf hs
    rcases hAvoidPhase with h | h
    · exact h p (hb hp) hpD
    · exact h q (hb hq) hqE
  let P := ball z r ∩ {x | 0 < height x}
  let N := ball z r ∩ {x | height x < 0}
  have hP : IsOpen P := isOpen_ball.inter (isOpen_lt continuous_const hh)
  have hN : IsOpen N := isOpen_ball.inter (isOpen_lt hh continuous_const)
  have exclusively {S : Set E} (hS : IsOpen S)
      (h : ∀ x ∈ S, x ∉ D) :
      ∀ x ∈ S, x ∈ (closure D)ᶜ := by
    intro x hx
    rcases hxphase (x := x) with hd | he | hf
    · exact (h x hx hd).elim
    · exact he
    · exact (no_frontier S hS (Or.inl h) x hx hf).elim
  have exclusively' {S : Set E} (hS : IsOpen S)
      (h : ∀ x ∈ S, x ∉ (closure D)ᶜ) :
      ∀ x ∈ S, x ∈ D := by
    intro x hx
    rcases hxphase (x := x) with hd | he | hf
    · exact hd
    · exact (h x hx he).elim
    · exact (no_frontier S hS (Or.inr h) x hx hf).elim
  obtain ⟨⟨p, hp, hpD⟩, _⟩ := hD.phase_corkscrew_centers hK hz hr
  have hpne : height p ≠ 0 := fun hp₀ => hzeroD p (ball_subset_ball hrle hp) hp₀ hpD
  rcases lt_or_gt_of_ne hpne with h | h
  · right
    have hdP : ∀ x ∈ P, x ∉ D := fun x hx hd => hnoD ⟨hpD, hp⟩ ⟨hd, hx.1⟩ h hx.2
    have heP := exclusively hP hdP
    obtain ⟨q, hq, hqpos⟩ := hplus
    have heN : ∀ x ∈ N, x ∉ (closure D)ᶜ :=
      fun x hx he => hnoE ⟨he,hx.1⟩ ⟨heP q ⟨hq,hqpos⟩,hq⟩ hx.2 hqpos
    have hdN := exclusively' hN heN
    intro x hx
    refine ⟨⟨?_, fun hs => hdN x ⟨hx,hs⟩⟩, ⟨?_, fun hs => heP x ⟨hx,hs⟩⟩⟩
    · intro hd
      by_contra! hs
      rcases eq_or_lt_of_le hs with hz' | hs'
      · exact hzeroD x (ball_subset_ball hrle hx) hz'.symm hd
      · exact hdP x ⟨hx,hs'⟩ hd
    · intro he
      by_contra! hs
      rcases eq_or_lt_of_le hs with hz' | hs'
      · exact hzeroE x (ball_subset_ball hrle hx) hz' he
      · exact heN x ⟨hx,hs'⟩ he
  · left
    have hdN : ∀ x ∈ N, x ∉ D := fun x hx hd => hnoD ⟨hd,hx.1⟩ ⟨hpD,hp⟩ hx.2 h
    have heN := exclusively hN hdN
    obtain ⟨q, hq, hqneg⟩ := hminus
    have heP : ∀ x ∈ P, x ∉ (closure D)ᶜ :=
      fun x hx he => hnoE ⟨heN q ⟨hq,hqneg⟩,hq⟩ ⟨he,hx.1⟩ hqneg hx.2
    have hdP := exclusively' hP heP
    intro x hx
    refine ⟨⟨?_, fun hs => hdP x ⟨hx,hs⟩⟩, ⟨?_, fun hs => heN x ⟨hx,hs⟩⟩⟩
    · intro hd
      by_contra! hs
      rcases eq_or_lt_of_le hs with hz' | hs'
      · exact hzeroD x (ball_subset_ball hrle hx) hz' hd
      · exact hdN x ⟨hx,hs'⟩ hd
    · intro he
      by_contra! hs
      rcases eq_or_lt_of_le hs with hz' | hs'
      · exact hzeroE x (ball_subset_ball hrle hx) hz'.symm he
      · exact heP x ⟨hx,hs'⟩ he

end FlatDisk

section PhysicalChart

variable {n : ℕ}

/-- The signed height in a physical Euclidean frame. -/
noncomputable def resetFrameHeight (pose : Ambient (n+1) ≃ᵢ Ambient (n+1)) (x : Ambient (n+1)) : ℝ :=
  pose.symm x (Fin.last n)

/-- Orthogonal projection onto the base plane in chart coordinates. -/
def resetFrameFoot (x : Ambient (n+1)) : Ambient (n+1) :=
  down x (x (Fin.last n))

@[simp] theorem resetFrameHeight_pose (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (x : Ambient (n+1)) : resetFrameHeight pose (pose x) = x (Fin.last n) := by
  simp [resetFrameHeight]

@[simp] theorem resetFrameFoot_height (x : Ambient (n+1)) :
    resetFrameFoot x (Fin.last n) = 0 := by simp [resetFrameFoot, down_last]

@[simp] theorem resetFrameFoot_drop (x : Ambient (n+1)) :
    dropLast (resetFrameFoot x) = dropLast x := by simp [resetFrameFoot, down_drop]

theorem resetFrame_normal_dist (x : Ambient (n+1)) (t : ℝ) :
    dist (down x t) x = |t| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [down, dropLast, Real.sqrt_sq_eq_abs]

private theorem resetFrameFoot_dist (x : Ambient (n+1)) :
    dist x (resetFrameFoot x) = |x (Fin.last n)| := by
  rw [dist_comm]
  exact resetFrame_normal_dist x (x (Fin.last n))

private theorem resetFrame_height_continuous (pose : Ambient (n+1) ≃ᵢ Ambient (n+1)) :
    Continuous (resetFrameHeight pose) :=
  (PiLp.continuous_apply 2 _ (Fin.last n)).comp pose.symm.continuous

/-- All the normal lines through the marked base see the prescribed disk of
the old boundary, and the base wall distance is no greater than its scale. -/
structure MarkedResetFace (F : Set (Ambient (n+1))) (Q : Set (Ambient n))
    (pose : Ambient (n+1) ≃ᵢ Ambient (n+1)) (s clearance : ℝ) : Prop where
  scale_pos : 0 < s
  wall_le : ∀ u, dropLast u ∈ Q → resetWall Q u ≤ s
  disk : ∀ u, dropLast u ∈ Q → ∀ x ∈ ball (pose (resetFrameFoot u)) (clearance*s),
    resetFrameHeight pose x = 0 → x ∈ frontier F

private theorem dropLast_mem_of_resetDoublePyramid {Q : Set (Ambient n)} {b : ℝ}
    {u : Ambient (n+1)} (hu : u ∈ resetDoublePyramid Q b) :
    dropLast u ∈ Q := by
  by_contra h
  have hw : resetWall Q u = 0 := infDist_zero_of_mem h
  have hv : |u (Fin.last n)| < b*resetWall Q u := hu
  rw [hw, mul_zero] at hv
  exact (not_lt_of_ge (abs_nonneg _)) hv

private theorem MarkedResetFace.phase_ball {F : Set (Ambient (n+1))} {Q : Set (Ambient n)}
    {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s clearance K r : ℝ}
    (mark : MarkedResetFace F Q pose s clearance)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hr : 0 < r)
    (hrR : (1+2*K)*r ≤ clearance*s) {u : Ambient (n+1)} (hu : dropLast u ∈ Q) :
    (∀ x ∈ ball (pose (resetFrameFoot u)) r,
      (x ∈ F ↔ 0 < resetFrameHeight pose x) ∧
      (x ∈ (closure F)ᶜ ↔ resetFrameHeight pose x < 0)) ∨
    (∀ x ∈ ball (pose (resetFrameFoot u)) r,
      (x ∈ F ↔ resetFrameHeight pose x < 0) ∧
      (x ∈ (closure F)ᶜ ↔ 0 < resetFrameHeight pose x)) := by
  let f := resetFrameFoot u
  have hR : 0 < clearance*s := lt_of_lt_of_le (mul_pos (by linarith) hr) hrR
  have hfront : pose f ∈ frontier F := mark.disk u hu (pose f) (mem_ball_self hR)
    (by simp [f])
  have hnear (t : ℝ) (ht : |t| < r) : pose (down f t) ∈ ball (pose f) r := by
    change dist (pose (down f t)) (pose f) < r
    rw [pose.dist_eq, resetFrame_normal_dist]
    exact ht
  refine flat_disk_phase_alternatives hF hK (resetFrame_height_continuous pose) hfront hr hrR
    (mark.disk u hu) ⟨pose (down f (r/2)), hnear _ (by rw [abs_of_pos (half_pos hr)]; linarith), ?_⟩
    ⟨pose (down f (-(r/2))), hnear _ (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith), ?_⟩
  · simp only [resetFrameHeight_pose, down_last, f, resetFrameFoot_height]
    linarith
  · simp only [resetFrameHeight_pose, down_last, f, resetFrameFoot_height]
    linarith

/-- The flat boundary disk on a marked face determines the old phases at
every point of the proposed shallow pyramid. A fluid mark on the chosen
normal side fixes the orientation. -/
theorem MarkedResetFace.pyramid_flat {F : Set (Ambient (n+1))} {Q : Set (Ambient n)}
    {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s clearance K b r : ℝ}
    (mark : MarkedResetFace F Q pose s clearance) (hF : UniformPhaseModel F K)
    (hK : 0 < K) (hb : 0 < b) (hbr : b*s ≤ r) (hrR : (1+2*K)*r ≤ clearance*s)
    (hside : ∀ u, dropLast u ∈ Q → ∃ x ∈ ball (pose (resetFrameFoot u)) r,
      x ∈ F ∧ 0 < resetFrameHeight pose x) :
    ∀ u ∈ resetDoublePyramid Q b, pose u ∈ F ↔ 0 < u (Fin.last n) := by
  intro u hu
  have huQ := dropLast_mem_of_resetDoublePyramid hu
  have hr := (mul_pos hb mark.scale_pos).trans_le hbr
  have hnear : pose u ∈ ball (pose (resetFrameFoot u)) r := by
    change dist (pose u) (pose (resetFrameFoot u)) < r
    rw [pose.dist_eq, resetFrameFoot_dist]
    exact (show |u (Fin.last n)| < b*resetWall Q u from hu).trans_le
      ((mul_le_mul_of_nonneg_left (mark.wall_le u huQ) hb.le).trans hbr)
  rcases mark.phase_ball hF hK hr hrR huQ with h | h
  · simpa using (h (pose u) hnear).1
  · obtain ⟨x, hx, hxF, hxPos⟩ := hside u huQ
    exact ((not_lt_of_ge hxPos.le) ((h x hx).1.mp hxF)).elim

/-- Physical pyramid containment from the thinner parent aperture and the
horizontal clearance of the marked feet. The parent width-to-clearance
factor is exactly the one from the sloped wall estimate. -/
theorem MarkedResetFace.pyramid_subset_parent {F : Set (Ambient (n+1))}
    {Q P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {s clearance b bParent ηParent A : ℝ} (mark : MarkedResetFace F Q pose s clearance)
    (hb : 0 < b) (hbParent : 0 ≤ bParent) (hηParent : ηParent < bParent)
    (hscale : b ≤ ((bParent-ηParent)/(1+bParent))*A)
    (hparent : ∀ u, dropLast u ∈ Q →
      let v := parent.symm (pose (resetFrameFoot u))
      |v (Fin.last n)| ≤ ηParent*resetWall P v ∧ A*s ≤ resetWall P v) :
    pose '' resetDoublePyramid Q b ⊆ parent '' resetDoublePyramid P bParent := by
  rintro x ⟨u, hu, rfl⟩
  let v := parent.symm (pose (resetFrameFoot u))
  let y := parent.symm (pose u)
  have huQ := dropLast_mem_of_resetDoublePyramid hu
  obtain ⟨hthin, hwall⟩ := hparent u huQ
  have hf : 0 ≤ (bParent-ηParent)/(1+bParent) :=
    div_nonneg (sub_nonneg.mpr hηParent.le) (by linarith)
  refine ⟨y, resetDoublePyramid_ball_of_thin P hbParent hηParent hthin ?_, by simp [y]⟩
  change dist y v < ((bParent-ηParent)/(1+bParent))*resetWall P v
  dsimp [y,v]
  rw [parent.symm.dist_eq, pose.dist_eq, resetFrameFoot_dist]
  calc
    _ < b*resetWall Q u := hu
    _ ≤ b*s := mul_le_mul_of_nonneg_left (mark.wall_le u huQ) hb.le
    _ ≤ ((bParent-ηParent)/(1+bParent))*A*s :=
      mul_le_mul_of_nonneg_right hscale mark.scale_pos.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hwall hf

/-- A disk-certified marked cutoff supplies the physical flat chart used
by the reset comparison. The activation depth comes from the inserted block. -/
def MarkedResetFace.toThinOutwardResetChart {F D : Set (Ambient (n+1))} {Q : Set (Ambient n)}
    {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s clearance K b η r : ℝ}
    (mark : MarkedResetFace F Q pose s clearance) (hF : UniformPhaseModel F K)
    (hK : 0 < K) (hb : 0 < b) (hbr : b*s ≤ r) (hrR : (1+2*K)*r ≤ clearance*s)
    (hside : ∀ u, dropLast u ∈ Q → ∃ x ∈ ball (pose (resetFrameFoot u)) r,
      x ∈ F ∧ 0 < resetFrameHeight pose x)
    (hthin : ∀ u ∈ resetDoublePyramid Q b, pose u ∈ D → pose u ∉ F →
      -(η*resetWall Q u) ≤ u (Fin.last n)) :
    ThinOutwardResetChart F D (pose '' resetDoublePyramid Q b) b η where
  base := Q
  pose := pose
  support_eq := rfl
  flat := mark.pyramid_flat hF hK hb hbr hrR hside
  thin := hthin

/-- The physical flat chart gives an actual inward ray at every
positive-clearance foot. This is the local collar for reset mounting. -/
theorem ThinOutwardResetChart.exists_inward_ray {F D support : Set (Ambient (n+1))}
    {b η : ℝ} (chart : ThinOutwardResetChart F D support b η) (hb : 0 < b)
    (u : Ambient (n+1)) (hw : 0 < resetWall chart.base u) :
    ∃ direction : Ambient (n+1), ∃ r > 0,
      ∀ t ∈ Ioo (0:ℝ) r, chart.pose (resetFrameFoot u)+t • direction ∈ F := by
  let f := resetFrameFoot u
  let e := down f (-1)-f
  let a : Ambient (n+1) →ᵃ[ℝ] Ambient (n+1) :=
    chart.pose.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  refine ⟨a.linear e, b*resetWall chart.base u, mul_pos hb hw, ?_⟩
  intro t ht
  have hline : down f (-t) = f+t • e := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e, f, down_last, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    · simp [e, down, dropLast, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  have hmap : a (down f (-t)) = a f+t • a.linear e := by
    rw [hline, add_comm f]
    have hm := a.map_vadd f (t • e)
    simpa only [vadd_eq_add, map_smul, add_comm] using hm
  change a f+t • a.linear e ∈ F
  rw [← hmap]
  change chart.pose (down f (-t)) ∈ F
  have hh : down f (-t) (Fin.last n) = t := by simp [f, down_last]
  have hm : down f (-t) ∈ resetDoublePyramid chart.base b := by
    change |down f (-t) (Fin.last n)| < b*resetWall chart.base (down f (-t))
    simpa only [hh, abs_of_pos ht.1, resetWall, down_drop, f, resetFrameFoot_drop] using ht.2
  exact (chart.flat _ hm).mpr (by rw [hh]; exact ht.1)

private theorem resetFrameHeight_affine (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (x y z : Ambient (n+1)) (t : ℝ) :
    resetFrameHeight pose (x + t • (y-z)) =
      resetFrameHeight pose x + t*(resetFrameHeight pose y-resetFrameHeight pose z) := by
  let f : Ambient (n+1) →ᵃ[ℝ] Ambient (n+1) :=
    pose.symm.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let ev := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  have hf (p : Ambient (n+1)) : ev (f p) = resetFrameHeight pose p := rfl
  have hmove (p w : Ambient (n+1)) : f (w+p) = f.linear w + f p :=
    f.map_vadd p w
  have heq : f.linear (y-z) = f y - f z :=
    eq_sub_of_add_eq (by simpa using (hmove z (y-z)).symm)
  rw [← hf, ← hf, ← hf, ← hf, add_comm x, hmove, map_smul, heq, map_add, map_smul, map_sub]
  simp [smul_eq_mul, add_comm]

private theorem resetFramePlane_extension
    {a b : Ambient (n+1) ≃ᵢ Ambient (n+1)} {p : Ambient (n+1)} {δ : ℝ}
    (hδ : 0 < δ) (hbp : resetFrameHeight b p = 0)
    (hlocal : ∀ x ∈ ball p δ, resetFrameHeight b x = 0 → resetFrameHeight a x = 0) :
    {x | resetFrameHeight a x = 0} = {x | resetFrameHeight b x = 0} := by
  have hap := hlocal p (mem_ball_self hδ) hbp
  have hba (z : Ambient (n+1)) (hz : resetFrameHeight b z = 0) :
      resetFrameHeight a z = 0 := by
    let t := δ/(2*(1+‖z-p‖))
    have ht : 0 < t := div_pos hδ (by positivity)
    let q := p+t • (z-p)
    have hqB : q ∈ ball p δ := by
      change dist q p < δ
      rw [dist_eq_norm]
      dsimp [q]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      change δ/(2*(1+‖z-p‖))*‖z-p‖ < δ
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (z-p)]
    have hq₀ : resetFrameHeight b q = 0 := by
      rw [show q = p+t • (z-p) from rfl, resetFrameHeight_affine, hbp, hz]
      ring
    have haq := hlocal q hqB hq₀
    rw [show q = p+t • (z-p) from rfl, resetFrameHeight_affine, hap] at haq
    exact (mul_eq_zero.mp (by simpa using haq)).resolve_left ht.ne'
  let e := b (down (b.symm p) (-1))
  have he : resetFrameHeight b e = 1 := by
    have hp : b.symm p (Fin.last n) = 0 := hbp
    simp [e, down_last, hp]
  have hrel (z : Ambient (n+1)) : resetFrameHeight a z =
      resetFrameHeight b z * resetFrameHeight a e := by
    let q := z+(-resetFrameHeight b z) • (e-p)
    have hq : resetFrameHeight b q = 0 := by
      dsimp [q]
      rw [resetFrameHeight_affine, he, hbp]
      ring
    have haq := hba q hq
    dsimp [q] at haq
    rw [resetFrameHeight_affine, hap] at haq
    linarith
  have hae : resetFrameHeight a e ≠ 0 := by
    intro he₀
    let u := a (down (a.symm p) (-1))
    have hp : a.symm p (Fin.last n) = 0 := hap
    have hu : resetFrameHeight a u = 1 := by simp [u, down_last, hp]
    have hu₀ := hrel u
    rw [hu, he₀, mul_zero] at hu₀
    exact one_ne_zero hu₀
  ext z
  change resetFrameHeight a z = 0 ↔ resetFrameHeight b z = 0
  rw [hrel, mul_eq_zero]
  exact or_iff_left hae

private theorem resetFrameFoot_dist_sq (x y : Ambient (n+1)) (hy : y (Fin.last n) = 0) :
    dist x y ^ 2 = dist x (resetFrameFoot x) ^ 2 + dist (resetFrameFoot x) y ^ 2 := by
  rw [resetFrameFoot_dist, sq_abs, EuclideanSpace.dist_sq_eq x y,
    EuclideanSpace.dist_sq_eq (resetFrameFoot x) y, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [Real.dist_eq, hy, sub_zero, sq_abs]
  have hlast : (resetFrameFoot x).ofLp (Fin.last n) = 0 := resetFrameFoot_height x
  have hhor (i : Fin n) : (resetFrameFoot x).ofLp i.castSucc = x.ofLp i.castSucc := by
    simp [resetFrameFoot, down, dropLast]
  simp only [hlast, hhor, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

private theorem resetFrameFoot_eq_of_same_plane
    {a b : Ambient (n+1) ≃ᵢ Ambient (n+1)} {u v : Ambient (n+1)} (hx : a u = b v)
    (hplane : {x | resetFrameHeight a x = 0} = {x | resetFrameHeight b x = 0}) :
    a (resetFrameFoot u) = b (resetFrameFoot v) := by
  let p := a (resetFrameFoot u)
  let q := b (resetFrameFoot v)
  have hpa : resetFrameHeight a p = 0 := by simp [p]
  have hqb : resetFrameHeight b q = 0 := by simp [q]
  have hpb : resetFrameHeight b p = 0 := by
    change p ∈ {x | resetFrameHeight b x = 0}
    rw [← hplane]
    exact hpa
  have hqa : resetFrameHeight a q = 0 := by
    change q ∈ {x | resetFrameHeight a x = 0}
    rw [hplane]
    exact hqb
  have hs₁ : dist (a u) q ^ 2 = dist (a u) p ^ 2 + dist p q ^ 2 := by
    have h := resetFrameFoot_dist_sq u (a.symm q) hqa
    rw [← a.dist_eq u (a.symm q), ← a.dist_eq u (resetFrameFoot u),
      ← a.dist_eq (resetFrameFoot u) (a.symm q)] at h
    simpa only [a.apply_symm_apply, p] using h
  have hs₂ : dist (b v) p ^ 2 = dist (b v) q ^ 2 + dist q p ^ 2 := by
    have h := resetFrameFoot_dist_sq v (b.symm p) hpb
    rw [← b.dist_eq v (b.symm p), ← b.dist_eq v (resetFrameFoot v),
      ← b.dist_eq (resetFrameFoot v) (b.symm p)] at h
    simpa only [b.apply_symm_apply, q] using h
  rw [← hx, dist_comm q p] at hs₂
  exact dist_eq_zero.mp (by nlinarith)

private theorem MarkedResetFace.height_zero_of_frontier {F : Set (Ambient (n+1))}
    {Q : Set (Ambient n)} {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s clearance K r : ℝ}
    (mark : MarkedResetFace F Q pose s clearance) (hF : UniformPhaseModel F K)
    (hK : 0 < K) (hr : 0 < r) (hrR : (1+2*K)*r ≤ clearance*s) {u : Ambient (n+1)}
    (hu : dropLast u ∈ Q) {x : Ambient (n+1)} (hx : x ∈ ball (pose (resetFrameFoot u)) r)
    (hxf : x ∈ frontier F) : resetFrameHeight pose x = 0 := by
  have hD : x ∉ F := by
    simpa only [hF.isOpen.interior_eq] using hxf.2
  have hE : x ∉ (closure F)ᶜ := fun he => he (frontier_subset_closure hxf)
  rcases mark.phase_ball hF hK hr hrR hu with h | h <;>
    exact le_antisymm (le_of_not_gt (fun hp => by
      first | exact hD ((h x hx).1.mpr hp) | exact hE ((h x hx).2.mpr hp)))
      (le_of_not_gt (fun hn => by
      first | exact hD ((h x hx).1.mpr hn) | exact hE ((h x hx).2.mpr hn)))

private theorem MarkedResetFace.pyramid_disjoint_of_scale_le
    {F : Set (Ambient (n+1))} {Q P : Set (Ambient n)}
    {a b : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s t clearance K β : ℝ}
    (big : MarkedResetFace F Q a s clearance) (small : MarkedResetFace F P b t clearance)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hβ : 0 < β)
    (hst : t ≤ s) (hshallow : (1+2*K)*(2*β) ≤ clearance)
    (hfeet : ∀ u v, dropLast u ∈ Q → dropLast v ∈ P →
      a (resetFrameFoot u) ≠ b (resetFrameFoot v)) :
    Disjoint (a '' resetDoublePyramid Q β) (b '' resetDoublePyramid P β) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hx⟩
  have huQ := dropLast_mem_of_resetDoublePyramid hu
  have hvP := dropLast_mem_of_resetDoublePyramid hv
  let p := a (resetFrameFoot u)
  let q := b (resetFrameFoot v)
  have hp : dist (a u) p < β*s := by
    dsimp [p]
    rw [a.dist_eq, resetFrameFoot_dist]
    exact (show |u (Fin.last n)| < β*resetWall Q u from hu).trans_le
      (mul_le_mul_of_nonneg_left (big.wall_le u huQ) hβ.le)
  have hq : dist (a u) q < β*s := by
    rw [← hx]
    dsimp [q]
    rw [b.dist_eq, resetFrameFoot_dist]
    exact (show |v (Fin.last n)| < β*resetWall P v from hv).trans_le
      (mul_le_mul_of_nonneg_left ((small.wall_le v hvP).trans hst) hβ.le)
  have hd : dist q p < 2*β*s := by
    linarith [dist_triangle q (a u) p, dist_comm q (a u)]
  have hshallow' : (1+2*K)*(2*β*s) ≤ clearance*s := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hshallow big.scale_pos.le
  have hac : 0 < clearance := (mul_pos (by linarith) (by positivity : 0 < 2*β)).trans_le hshallow
  let δ := min (clearance*t) (2*β*s-dist q p)
  have hδ : 0 < δ := lt_min (mul_pos hac small.scale_pos) (sub_pos.mpr hd)
  have hplane := resetFramePlane_extension hδ (by simp [q]) (a := a) (b := b) (p := q)
    (fun z hz hz₀ => by
      have hzs : dist z q < δ := hz
      have hzf : z ∈ frontier F := small.disk v hvP z (hzs.trans_le (min_le_left _ _)) hz₀
      have hzb : z ∈ ball p (2*β*s) := by
        have hzt := hzs.trans_le (min_le_right _ _)
        exact lt_of_le_of_lt (dist_triangle z q p) (by linarith)
      exact big.height_zero_of_frontier hF hK (mul_pos (mul_pos (by norm_num) hβ) big.scale_pos)
        hshallow' huQ hzb hzf)
  exact hfeet u v huQ hvP (resetFrameFoot_eq_of_same_plane hx.symm hplane)

/-- Distinct marked base footprints cannot have overlapping shallow
supports, even when their frames initially lie in different planes.
A hypothetical overlap brings the two feet together, forcing the
boundary disks to be coplanar and the two orthogonal feet to coincide. -/
theorem MarkedResetFace.pyramid_disjoint
    {F : Set (Ambient (n+1))} {Q P : Set (Ambient n)}
    {a b : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s t clearance K β : ℝ}
    (mark₁ : MarkedResetFace F Q a s clearance) (mark₂ : MarkedResetFace F P b t clearance)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hβ : 0 < β)
    (hshallow : (1+2*K)*(2*β) ≤ clearance)
    (hfeet : ∀ u v, dropLast u ∈ Q → dropLast v ∈ P →
      a (resetFrameFoot u) ≠ b (resetFrameFoot v)) :
    Disjoint (a '' resetDoublePyramid Q β) (b '' resetDoublePyramid P β) := by
  rcases le_total t s with h | h
  · exact mark₁.pyramid_disjoint_of_scale_le mark₂ hF hK hβ h hshallow hfeet
  · exact (mark₂.pyramid_disjoint_of_scale_le mark₁ hF hK hβ h hshallow
      (fun v u hv hu => (hfeet u v hu hv).symm)).symm

end PhysicalChart

section OctadicCutoffs

variable {n : ℕ}

/-- The unit face grid, refined by eight in each generation. -/
noncomputable def resetOctadicSide (k : ℕ) : ℝ := (8:ℝ)⁻¹^k

theorem resetOctadicSide_pos (k : ℕ) : 0 < resetOctadicSide k := by
  unfold resetOctadicSide
  positivity

/-- Relative open interiors of the face cubes. -/
def resetOctadicCube (k : ℕ) (i : Grid n) : Set (Ambient n) :=
  {x | ∀ j, i j * resetOctadicSide k < x j ∧ x j < (i j + 1) * resetOctadicSide k}

private theorem resetOctadicSide_factor {k l : ℕ} (h : k ≤ l) :
    resetOctadicSide k = (8 ^ (l-k) : ℕ) * resetOctadicSide l := by
  have hl : l = k+(l-k) := (Nat.add_sub_of_le h).symm
  rw [resetOctadicSide, resetOctadicSide, show (l-k : ℕ) = l-k from rfl,
    Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [hl, pow_add]
  have he : k+(l-k)-k = l-k := by omega
  rw [he, inv_pow]
  field_simp
  rw [one_div]
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (8:ℝ) ≠ 0))]

/-- Intersecting relative open cubes at different levels are nested,
including cubes with negative coordinate indices. -/
theorem resetOctadicCube_subset_of_inter (k l : ℕ) (h : k ≤ l) (i j : Grid n)
    (hinter : (resetOctadicCube l j ∩ resetOctadicCube k i).Nonempty) :
    resetOctadicCube l j ⊆ resetOctadicCube k i := by
  obtain ⟨p, hpj, hpi⟩ := hinter
  intro x hx u
  have hf := resetOctadicSide_factor h
  let m : ℤ := (8^ (l-k) : ℕ)
  have hm : (m:ℝ) = (8^ (l-k) : ℕ) := by simp [m]
  let L : ℤ := i u*m
  let U : ℤ := (i u+1)*m
  have hlo : (i u:ℝ)*resetOctadicSide k = (L:ℝ)*resetOctadicSide l := by
    rw [hf, ← hm]
    simp [L, mul_assoc]
  have hhi : ((i u:ℝ)+1)*resetOctadicSide k = (U:ℝ)*resetOctadicSide l := by
    rw [hf, ← hm]
    simp [U, mul_assoc]
  obtain ⟨hpL, hpU⟩ := hpi u
  obtain ⟨hpjL, hpjU⟩ := hpj u
  obtain ⟨hxL, hxU⟩ := hx u
  rw [hlo] at hpL
  rw [hhi] at hpU
  have hs := resetOctadicSide_pos l
  have hjL : L ≤ j u := by
    have hR : (L:ℝ) < (j u:ℝ)+1 :=
      lt_of_mul_lt_mul_right (hpL.trans hpjU) hs.le
    have hI : L < j u + 1 := by exact_mod_cast hR
    omega
  have hjU : j u+1 ≤ U := by
    have hR : (j u:ℝ) < (U:ℝ) :=
      lt_of_mul_lt_mul_right (hpjL.trans hpU) hs.le
    have hI : j u < U := by exact_mod_cast hR
    omega
  rw [hlo, hhi]
  exact ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast hjL) hs.le).trans_lt hxL,
    hxU.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hjU) hs.le)⟩

/-- Uniform physical diameter of an octadic cube in its Euclidean face. -/
theorem resetOctadicCube_dist_le {k : ℕ} {i : Grid n} {x y : Ambient n}
    (hx : x ∈ resetOctadicCube k i) (hy : y ∈ resetOctadicCube k i) :
    dist x y ≤ Real.sqrt n * resetOctadicSide k := by
  rw [EuclideanSpace.dist_eq]
  rw [← Real.sqrt_sq (resetOctadicSide_pos k).le, ← Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ))]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j : Fin n, (resetOctadicSide k)^2 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hxL, hxU⟩ := hx j
      obtain ⟨hyL, hyU⟩ := hy j
      have hxy : |x j-y j| ≤ resetOctadicSide k := by
        rw [abs_le]
        constructor <;> linarith
      rw [Real.dist_eq]
      exact sq_le_sq.mpr (by simpa only [abs_abs] using hxy.trans (le_abs_self _))
    _ = _ := by simp

/-- The wall of an open octadic cube lies within one side length of
each base point. -/
theorem resetOctadicCube_wall_le (hn : 0 < n) {k : ℕ} {i : Grid n}
    (u : Ambient (n+1)) (hu : dropLast u ∈ resetOctadicCube k i) :
    resetWall (resetOctadicCube k i) u ≤ resetOctadicSide k := by
  let j : Fin n := ⟨0, hn⟩
  let x := dropLast u
  let y : Ambient n := WithLp.toLp 2 (Function.update x.ofLp j (i j * resetOctadicSide k))
  have hyo : y ∈ (resetOctadicCube k i)ᶜ := by
    intro hy
    exact (lt_irrefl ((i j:ℝ)*resetOctadicSide k)) (by simpa [y] using (hy j).1)
  have hdist : dist x y = |x j-i j * resetOctadicSide k| := by
    rw [EuclideanSpace.dist_eq, Finset.sum_eq_single j]
    · simp [y, Real.dist_eq, Real.sqrt_sq_eq_abs]
    · intro l _ hlj
      simp [y, Function.update_of_ne hlj]
    · simp
  refine (infDist_le_dist_of_mem hyo).trans ?_
  change dist x y ≤ _
  rw [hdist, abs_of_nonneg (sub_nonneg.mpr (hu j).1.le)]
  linarith [(hu j).2]

/-- The cutoff rule checks an entire open grid cube against the marked
clearance function and allows a separate minimum refinement level. -/
def ResetOctadicAdmissible (clearance : Ambient n → ℝ) (A : ℝ)
    (minLevel k : ℕ) (i : Grid n) : Prop :=
  minLevel ≤ k ∧ ∀ x ∈ resetOctadicCube k i, A*resetOctadicSide k ≤ clearance x

/-- Maximal admissible octadic cubes, ordered by geometric inclusion. -/
def ResetOctadicMaximal (clearance : Ambient n → ℝ) (A : ℝ)
    (minLevel k : ℕ) (i : Grid n) : Prop :=
  ResetOctadicAdmissible clearance A minLevel k i ∧
    ∀ l < k, ∀ j, ResetOctadicAdmissible clearance A minLevel l j →
      ¬ resetOctadicCube k i ⊆ resetOctadicCube l j

/-- Distinct maximal cubes on one marked face have disjoint relative
open interiors. -/
theorem resetOctadicMaximal_disjoint {clearance : Ambient n → ℝ} {A : ℝ}
    {minLevel k l : ℕ} {i j : Grid n}
    (hi : ResetOctadicMaximal clearance A minLevel k i)
    (hj : ResetOctadicMaximal clearance A minLevel l j) (hne : (k,i) ≠ (l,j)) :
    Disjoint (resetOctadicCube k i) (resetOctadicCube l j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_trichotomy k l with h | rfl | h
  · exact hj.2 k h i hi.1 (resetOctadicCube_subset_of_inter k l h.le i j ⟨x,hy,hx⟩)
  · apply hne
    congr 1
    funext u
    obtain ⟨hxL, hxU⟩ := hx u
    obtain ⟨hyL, hyU⟩ := hy u
    have hs := resetOctadicSide_pos k
    have hij : (i u:ℝ) < (j u:ℝ)+1 := lt_of_mul_lt_mul_right (hxL.trans hyU) hs.le
    have hji : (j u:ℝ) < (i u:ℝ)+1 := lt_of_mul_lt_mul_right (hyL.trans hxU) hs.le
    have hij' : i u < j u+1 := by exact_mod_cast hij
    have hji' : j u < i u+1 := by exact_mod_cast hji
    omega
  · exact hi.2 l h j hj.1 (resetOctadicCube_subset_of_inter l k h.le j i ⟨x,hx,hy⟩)

/-- Each positive-clearance point away from grid seams belongs to an actual
maximal cube. The least admissible level exists because the side and
diameter of the candidate cells both tend to zero. -/
theorem exists_resetOctadicMaximal {clearance : Ambient n → ℝ}
    (hc : Continuous clearance) {A : ℝ} (hA : 0 < A) (minLevel : ℕ)
    {x : Ambient n} (hx : 0 < clearance x)
    (hseam : ∀ k j, (cell (resetOctadicSide k) x.ofLp j : ℝ)*resetOctadicSide k < x j) :
    ∃ k i, ResetOctadicMaximal clearance A minLevel k i ∧ x ∈ resetOctadicCube k i := by
  classical
  have hcell (k : ℕ) : x ∈ resetOctadicCube k (cell (resetOctadicSide k) x.ofLp) := by
    intro j
    refine ⟨hseam k j, ?_⟩
    have hf := Int.lt_floor_add_one (x j / resetOctadicSide k)
    exact (div_lt_iff₀ (resetOctadicSide_pos k)).mp hf
  have hpOpen : IsOpen {y | clearance x/2 < clearance y} := isOpen_lt continuous_const hc
  obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hpOpen x (show clearance x/2 < clearance x by linarith)
  have ht : Filter.Tendsto resetOctadicSide Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ' : 0 < min (δ/(Real.sqrt n+1)) (clearance x/(2*A)) :=
    lt_min (div_pos hδ (by positivity)) (div_pos hx (by positivity))
  have he := (tendsto_order.mp ht).2 _ hδ'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  let k₀ := max N minLevel
  have hSide := hN k₀ (le_max_left _ _)
  have hadm : ∃ k, ∃ i, ResetOctadicAdmissible clearance A minLevel k i ∧
      x ∈ resetOctadicCube k i := by
    refine ⟨k₀, _, ⟨le_max_right _ _, ?_⟩, hcell k₀⟩
    intro y hy
    have hsmall := hSide.trans_le (min_le_left _ _)
    have hwidth := resetOctadicCube_dist_le hy (hcell k₀)
    have hyB : y ∈ ball x δ := by
      have hb := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ)+1)).mp hsmall
      exact hwidth.trans_lt (by nlinarith [resetOctadicSide_pos k₀])
    have hcy : clearance x/2 < clearance y := hbδ hyB
    have hside' := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp
      (hSide.trans_le (min_le_right _ _))
    linarith
  let k := Nat.find hadm
  obtain ⟨i, hi, hxi⟩ := Nat.find_spec hadm
  refine ⟨k, i, ⟨hi, ?_⟩, hxi⟩
  intro l hl j hj hsub
  exact Nat.not_lt_of_ge (Nat.find_min' hadm ⟨j,hj,hsub hxi⟩) hl

theorem ResetOctadicAdmissible.side_le_minLevel {clearance : Ambient n → ℝ} {A : ℝ}
    {minLevel k : ℕ} {i : Grid n} (h : ResetOctadicAdmissible clearance A minLevel k i) :
    resetOctadicSide k ≤ resetOctadicSide minLevel := by
  rw [resetOctadicSide_factor h.1]
  refine le_mul_of_one_le_left (resetOctadicSide_pos k).le ?_
  have hpow : 0 < (8:ℕ)^(k-minLevel) := pow_pos (by decide) _
  exact_mod_cast (Nat.succ_le_of_lt hpow)

/-- The physical chart point at height zero above a face coordinate. -/
def resetFrameBasePoint (v : Ambient n) : Ambient (n+1) :=
  WithLp.toLp 2 (Fin.snoc v.ofLp (0:ℝ))

@[simp] theorem resetFrameBasePoint_drop (v : Ambient n) :
    dropLast (resetFrameBasePoint v) = v := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [resetFrameBasePoint, dropLast]

theorem resetFrameBasePoint_eq_of_height_zero (u : Ambient (n+1))
    (hu : u (Fin.last n) = 0) : resetFrameBasePoint (dropLast u) = u := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [resetFrameBasePoint] using hu.symm
  · simp [resetFrameBasePoint, dropLast]

@[simp] theorem resetFrameBasePoint_drop_eq_foot (u : Ambient (n+1)) :
    resetFrameBasePoint (dropLast u) = resetFrameFoot u := by
  rw [← resetFrameFoot_drop u]
  exact resetFrameBasePoint_eq_of_height_zero _ (resetFrameFoot_height _)

private theorem continuous_resetFrameBasePoint :
    Continuous (@resetFrameBasePoint n) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (continuous_const : Continuous (fun _ : Ambient n => (0:ℝ)))
  · simpa only [Fin.snoc_castSucc] using PiLp.continuous_apply 2 _ j

/-- The face cutoff distance uses both the bad set in its marked plane
and the horizontal wall of the physical parent chart. -/
noncomputable def resetOctadicClearance (bad P : Set (Ambient n))
    (pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)) (v : Ambient n) : ℝ :=
  min (infDist v bad) (resetWall P (parent.symm (pose (resetFrameBasePoint v))))

theorem continuous_resetOctadicClearance (bad P : Set (Ambient n))
    (pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)) :
    Continuous (resetOctadicClearance bad P pose parent) :=
  (continuous_infDist_pt bad).min
    ((continuous_infDist_pt Pᶜ).comp ((continuous_dropLast n).comp
      (parent.symm.continuous.comp (pose.continuous.comp continuous_resetFrameBasePoint))))

/-- A marked-face point with positive parent wall distance, away from
these grid seams, lies in a maximal cube satisfying both clearances. -/
theorem exists_physical_resetOctadicMaximal (bad P : Set (Ambient n))
    (pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)) (hbad : IsClosed bad)
    (hbadNE : bad.Nonempty) {A : ℝ} (hA : 0 < A) (minLevel : ℕ)
    {x : Ambient n} (hx : x ∉ bad)
    (hxP : 0 < resetWall P (parent.symm (pose (resetFrameBasePoint x))))
    (hseam : ∀ k j, (cell (resetOctadicSide k) x.ofLp j : ℝ)*resetOctadicSide k < x j) :
    ∃ k i, ResetOctadicMaximal (resetOctadicClearance bad P pose parent) A minLevel k i ∧
      x ∈ resetOctadicCube k i :=
  exists_resetOctadicMaximal (continuous_resetOctadicClearance bad P pose parent) hA minLevel
    (lt_min ((hbad.notMem_iff_infDist_pos hbadNE).mp hx) hxP) hseam

/-- Every selected cube on a relatively open marked flat face supplies
all the required boundary disks. No choice of nearest edge is needed. -/
theorem ResetOctadicAdmissible.markedResetFace {F : Set (Ambient (n+1))}
    {bad P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {A : ℝ} {minLevel k : ℕ} {i : Grid n} (hn : 0 < n)
    (h : ResetOctadicAdmissible (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hface : ∀ v ∉ bad, pose (resetFrameBasePoint v) ∈ frontier F) :
    MarkedResetFace F (resetOctadicCube k i) pose (resetOctadicSide k) A := by
  refine ⟨resetOctadicSide_pos k, resetOctadicCube_wall_le hn, ?_⟩
  intro u hu x hx hx0
  let v := pose.symm x
  have vh : v (Fin.last n) = 0 := hx0
  have hnear : dist v (resetFrameFoot u) < A*resetOctadicSide k := by
    rw [← pose.dist_eq]
    simpa [v] using hx
  have hnear' : dist (dropLast v) (dropLast u) < A*resetOctadicSide k := by
    simpa only [resetFrameFoot_drop] using (dropLast_dist_le v (resetFrameFoot u)).trans_lt hnear
  have hmargin : A*resetOctadicSide k ≤ infDist (dropLast u) bad :=
    (h.2 _ hu).trans (min_le_left _ _)
  have hnot : dropLast v ∉ bad := by
    intro hv
    exact (not_lt_of_ge (hmargin.trans (infDist_le_dist_of_mem hv)))
      (by simpa only [dist_comm] using hnear')
  have hf := hface (dropLast v) hnot
  rwa [resetFrameBasePoint_eq_of_height_zero _ vh, pose.apply_symm_apply] at hf

/-- Marked octadic pyramids lie inside the parent support when the
frozen face remains in the thinner parent aperture. -/
theorem ResetOctadicAdmissible.pyramid_subset_parent {F : Set (Ambient (n+1))}
    {bad P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {A b bParent ηParent : ℝ} {minLevel k : ℕ} {i : Grid n}
    (hn : 0 < n) (hA : 0 < A)
    (h : ResetOctadicAdmissible (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hface : ∀ v ∉ bad, pose (resetFrameBasePoint v) ∈ frontier F)
    (hthin : ∀ v ∉ bad,
      let y := parent.symm (pose (resetFrameBasePoint v))
      |y (Fin.last n)| ≤ ηParent*resetWall P y)
    (hb : 0 < b) (hbParent : 0 ≤ bParent) (hηParent : ηParent < bParent)
    (hscale : b ≤ ((bParent-ηParent)/(1+bParent))*A) :
    pose '' resetDoublePyramid (resetOctadicCube k i) b ⊆
      parent '' resetDoublePyramid P bParent := by
  apply (h.markedResetFace hn hface).pyramid_subset_parent hb hbParent hηParent hscale
  intro u hu
  have hclear := h.2 (dropLast u) hu
  have hnot : dropLast u ∉ bad := by
    intro hmem
    have hinf : infDist (dropLast u) bad = 0 := infDist_zero_of_mem hmem
    have hpos : A*resetOctadicSide k ≤ infDist (dropLast u) bad :=
      hclear.trans (min_le_left _ _)
    exact (mul_pos hA (resetOctadicSide_pos k)).not_ge (hinf ▸ hpos)
  exact ⟨by simpa using hthin (dropLast u) hnot, by
    simpa using hclear.trans (min_le_right _ _)⟩

/-- The full pyramids of distinct maximal cubes in a common marked
physical face are disjoint. -/
theorem resetOctadicMaximal_pyramid_disjoint {F : Set (Ambient (n+1))}
    {bad P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {K A b : ℝ} {minLevel k l : ℕ} {i j : Grid n}
    (hn : 0 < n) (hF : UniformPhaseModel F K) (hK : 0 < K) (hb : 0 < b)
    (hshallow : (1+2*K)*(2*b) ≤ A)
    (hface : ∀ v ∉ bad, pose (resetFrameBasePoint v) ∈ frontier F)
    (hi : ResetOctadicMaximal (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hj : ResetOctadicMaximal (resetOctadicClearance bad P pose parent) A minLevel l j)
    (hne : (k,i) ≠ (l,j)) :
    Disjoint (pose '' resetDoublePyramid (resetOctadicCube k i) b)
      (pose '' resetDoublePyramid (resetOctadicCube l j) b) := by
  apply (hi.1.markedResetFace hn hface).pyramid_disjoint (hj.1.markedResetFace hn hface)
    hF hK hb hshallow
  intro u v hu hv hp
  have he : dropLast u = dropLast v := by
    simpa only [resetFrameFoot_drop] using congrArg dropLast (pose.injective hp)
  exact (Set.disjoint_left.mp (resetOctadicMaximal_disjoint hi hj hne) hu) (he ▸ hv)

/-- The normal orientation and activation depth complete a chart for a
cube selected by the face and parent wall clearance rule. -/
noncomputable def ResetOctadicAdmissible.toThinOutwardResetChart {F D : Set (Ambient (n+1))}
    {bad P : Set (Ambient n)} {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {K A b η : ℝ} {minLevel k : ℕ} {i : Grid n}
    (hn : 0 < n)
    (h : ResetOctadicAdmissible (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hface : ∀ v ∉ bad, pose (resetFrameBasePoint v) ∈ frontier F)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hb : 0 < b)
    (hshallow : (1+2*K)*(2*b) ≤ A)
    (hside : ∀ u, dropLast u ∈ resetOctadicCube k i →
      pose (down (resetFrameFoot u) (-(b*resetOctadicSide k))) ∈ F)
    (hthin : ∀ u ∈ resetDoublePyramid (resetOctadicCube k i) b, pose u ∈ D → pose u ∉ F →
      -(η*resetWall (resetOctadicCube k i) u) ≤ u (Fin.last n)) :
    ThinOutwardResetChart F D (pose '' resetDoublePyramid (resetOctadicCube k i) b) b η := by
  have hs := resetOctadicSide_pos k
  have hbs := mul_pos hb hs
  have hR : (1+2*K)*(2*b*resetOctadicSide k) ≤ A*resetOctadicSide k := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hshallow hs.le
  apply (h.markedResetFace hn hface).toThinOutwardResetChart hF hK hb (r := 2*b*resetOctadicSide k)
    (by linarith) hR _ hthin
  intro u hu
  let t := b*resetOctadicSide k
  let f := resetFrameFoot u
  refine ⟨pose (down f (-t)), ?_, hside u hu, ?_⟩
  · change dist (pose (down f (-t))) (pose f) < _
    rw [pose.dist_eq, resetFrame_normal_dist, abs_neg, abs_of_pos hbs]
    linarith
  · simpa only [resetFrameHeight_pose, down_last, resetFrameFoot_height, zero_sub, neg_neg, f, t]
      using hbs

theorem resetFrameFoot_dist_eq_horizontal (u v : Ambient (n+1)) :
    dist (resetFrameFoot u) (resetFrameFoot v) = dist (dropLast u) (dropLast v) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [resetFrameFoot, down, dropLast]

/-- With clearance for the diameter of the whole marked cube, one
positive normal sample fixes the orientation of its entire chart. -/
noncomputable def ResetOctadicAdmissible.toThinOutwardResetChart_of_anchor
    {F D : Set (Ambient (n+1))} {bad P : Set (Ambient n)}
    {pose parent : Ambient (n+1) ≃ᵢ Ambient (n+1)} {K A b η : ℝ}
    {minLevel k : ℕ} {i : Grid n} (hn : 0 < n)
    (h : ResetOctadicAdmissible (resetOctadicClearance bad P pose parent) A minLevel k i)
    (hface : ∀ v ∉ bad, pose (resetFrameBasePoint v) ∈ frontier F)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hb : 0 < b)
    (hshallow : (1+2*K)*(Real.sqrt n+2*b) ≤ A)
    {anchor : Ambient (n+1)} (ha : dropLast anchor ∈ resetOctadicCube k i)
    (haF : pose (down (resetFrameFoot anchor) (-(b*resetOctadicSide k))) ∈ F)
    (hthin : ∀ u ∈ resetDoublePyramid (resetOctadicCube k i) b, pose u ∈ D → pose u ∉ F →
      -(η*resetWall (resetOctadicCube k i) u) ≤ u (Fin.last n)) :
    ThinOutwardResetChart F D (pose '' resetDoublePyramid (resetOctadicCube k i) b) b η := by
  let s := resetOctadicSide k
  let r := (Real.sqrt n+2*b)*s
  have hs : 0 < s := resetOctadicSide_pos k
  have hbs := mul_pos hb hs
  have hdim : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  have hbr : b*s ≤ r := by dsimp [r]; nlinarith
  have hR : (1+2*K)*r ≤ A*s := by
    dsimp [r]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hshallow hs.le
  apply (h.markedResetFace hn hface).toThinOutwardResetChart hF hK hb hbr hR _ hthin
  intro u hu
  let sample := pose (down (resetFrameFoot anchor) (-(b*s)))
  refine ⟨sample, ?_, haF, ?_⟩
  · change dist sample (pose (resetFrameFoot u)) < r
    have hstep : dist sample (pose (resetFrameFoot anchor)) = b*s := by
      dsimp [sample]
      rw [pose.dist_eq, resetFrame_normal_dist, abs_neg, abs_of_pos hbs]
    have hwithin : dist (pose (resetFrameFoot anchor)) (pose (resetFrameFoot u)) ≤
        Real.sqrt n*s := by
      rw [pose.dist_eq, resetFrameFoot_dist_eq_horizontal]
      exact resetOctadicCube_dist_le ha hu
    have ht := dist_triangle sample (pose (resetFrameFoot anchor)) (pose (resetFrameFoot u))
    dsimp [r]
    linarith
  · simpa only [sample, resetFrameHeight_pose, down_last, resetFrameFoot_height, zero_sub, neg_neg]
      using hbs

end OctadicCutoffs

end ABG5
