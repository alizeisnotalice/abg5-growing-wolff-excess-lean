module

public import ABG5.PhaseChains
public import ABG5.ResetHoles

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology

section FlatModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linear_halfspace_curves (L : E →L[ℝ] ℝ) (e : E) (he : ‖e‖ ≤ 1)
    (hLe : L e = 1) (hL : ∀ x, |L x| ≤ ‖x‖) :
    UniformPhaseCurves {x | 0 < L x} 3 := by
  intro x hx y hy
  let d := dist x y
  let k (t : ℝ) := min t (1-t)
  let p (t : ℝ) := x + t • (y-x) + (2*d*k t) • e
  have hd : 0 ≤ d := dist_nonneg
  have hk (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ k t := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hLip (s t : ℝ) : |k s-k t| ≤ |s-t| := by
    have hm := abs_min_sub_min_le_max s (1-s) t (1-t)
    rw [show (1-s)-(1-t) = -(s-t) by ring, abs_neg, max_self] at hm
    exact hm
  refine ⟨p, by simp [p,k], by simp [p,k,add_sub_cancel], ?_, ?_⟩
  · intro s _ t _
    have hdiff : p s-p t = (s-t) • (y-x) + (2*d*(k s-k t)) • e := by
      dsimp [p]
      rw [mul_sub, sub_smul, sub_smul]
      abel
    rw [dist_eq_norm, hdiff]
    have hR : ‖(2*d*(k s-k t)) • e‖ ≤ (2*d)*|s-t| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*d)]
      exact (mul_le_of_le_one_right (by positivity) he).trans
        (mul_le_mul_of_nonneg_left (hLip s t) (by positivity))
    calc
      _ ≤ ‖(s-t) • (y-x)‖ + ‖(2*d*(k s-k t)) • e‖ := norm_add_le _ _
      _ ≤ |s-t| *d+(2*d)*|s-t| := by
        rw [norm_smul, Real.norm_eq_abs, norm_sub_rev, ← dist_eq_norm]
        exact add_le_add le_rfl hR
      _ = _ := by dsimp [d]; ring
  · intro t ht z hz
    have hs : (1-t)*L x + t*L y ≥ 0 := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (show 0 < L x from hx).le) (mul_nonneg ht.1 (show 0 < L y from hy).le)
    have hLpt : L (p t) = (1-t)*L x + t*L y + 2*d*k t := by
      simp [p, hLe]
      ring
    have hdist : L (p t)-L z ≤ dist z (p t) := by
      rw [← L.map_sub, dist_comm z (p t), dist_eq_norm]
      exact (le_abs_self _).trans (hL _)
    have hh : dist z (p t) < k t*d/3 := hz
    change 0 < L z
    nlinarith [mul_nonneg (hk t ht) hd]

/-- A Euclidean linear half-space is a uniform model with a quantitative
two-sided corkscrew aperture. An upward or downward tent over the
straight segment gives the required cleared curves. -/
theorem uniformPhaseModel_linear_halfspace (L : E →L[ℝ] ℝ) (e : E) (he : ‖e‖ ≤ 1)
    (hLe : L e = 1) (hL : ∀ x, |L x| ≤ ‖x‖) :
    UniformPhaseModel {x | 0 < L x} 3 := by
  let U := {x | 0 < L x}
  have hOpen : IsOpen U := isOpen_lt continuous_const L.continuous
  have hClosure : closure U = {x | 0 ≤ L x} := by
    refine subset_antisymm (closure_minimal (fun x hx => (show 0 < L x from hx).le)
      (isClosed_le continuous_const L.continuous)) ?_
    intro x hx
    have hx' : 0 ≤ L x := hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let y := x+(ε/2) • e
    refine ⟨y, ?_, ?_⟩
    · change 0 < L y
      simp [y, hLe]
      linarith
    · rw [dist_comm, dist_eq_norm]
      dsimp [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact (mul_le_of_le_one_right (half_pos hε).le he).trans_lt (half_lt_self hε)
  refine ⟨hOpen, linear_halfspace_curves L e he hLe hL, ?_, ?_⟩
  · have hExt : (closure U)ᶜ = {x | 0 < (-L) x} := by
      rw [hClosure]
      ext x
      simp
    rw [hExt]
    exact linear_halfspace_curves (-L) (-e) (by simpa using he) (by simpa using hLe)
      (by simpa using hL)
  · intro z hz r hr
    have hz₀ : L z = 0 := by
      have hc := frontier_subset_closure hz
      rw [hClosure] at hc
      have hp : 0 ≤ L z := hc
      have hn := hz.2
      rw [hOpen.interior_eq] at hn
      exact le_antisymm (le_of_not_gt hn) hp
    let x := z+(r/2) • e
    let y := z+(-(r/2)) • e
    have f₁ : L x = r/2 := by simp [x,hLe,hz₀]
    have f₂ : L y = -(r/2) := by simp [y,hLe,hz₀]
    have loc (a : ℝ) (ha : |a| = r/2) :
        ball (z+a • e) ((1/3:ℝ)*r) ⊆ ball z r := by
      apply ball_subset_ball'
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ha]
      linarith [mul_le_of_le_one_right (half_pos hr).le he]
    have lDist (p q : E) : L p-L q ≤ dist p q := by
      rw [← L.map_sub, dist_eq_norm]
      exact (le_abs_self _).trans (hL _)
    refine ⟨x, y, ?_, ?_⟩
    · refine subset_inter ?_ (loc (r/2) (abs_of_pos (half_pos hr)))
      intro v hv
      have hd : dist v x < (1/3:ℝ)*r := hv
      change 0 < L v
      linarith [lDist x v, dist_comm x v]
    · refine subset_inter ?_ (loc (-(r/2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]))
      intro v hv
      have hd : dist v y < (1/3:ℝ)*r := hv
      rw [hClosure]
      change ¬ 0 ≤ L v
      linarith [lDist v y]

/-- The actual basal half-space is a uniform comparison model. -/
theorem uniformPhaseModel_upperHalfSpace (n : ℕ) :
    UniformPhaseModel (upperHalfSpace n) 3 := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  let e : Ambient (n+1) := WithLp.toLp 2 (Pi.single (Fin.last n) (1:ℝ))
  have he : ‖e‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [e, Fin.castSucc_ne_last]
  exact uniformPhaseModel_linear_halfspace L e he (by simp [L,e])
    (fun x => by simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le x (Fin.last n))

omit [NormedSpace ℝ E] in
theorem UniformPhaseModel.mono_constant {U : Set E} {K K' : ℝ}
    (hK : 0 < K) (hKK' : K ≤ K') (h : UniformPhaseModel U K) : UniformPhaseModel U K' := by
  have hK' := hK.trans_le hKK'
  have hcurve {V : Set E} (hV : UniformPhaseCurves V K) : UniformPhaseCurves V K' := by
    intro x hx y hy
    obtain ⟨p, hp₀, hp₁, hpL, hpB⟩ := hV x hx y hy
    refine ⟨p, hp₀, hp₁, ?_, ?_⟩
    · intro s hs t ht
      exact (hpL s hs t ht).trans (by gcongr)
    · intro t ht
      refine (ball_subset_ball ?_).trans (hpB t ht)
      exact div_le_div_of_nonneg_left (mul_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2))
        dist_nonneg) hK hKK'
  refine ⟨h.isOpen, hcurve h.fluid, hcurve h.exterior, ?_⟩
  intro z hz r hr
  obtain ⟨x, y, hx, hy⟩ := h.corkscrews z hz r hr
  have hb : (1/K')*r ≤ (1/K)*r :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK hKK') hr.le
  exact ⟨x, y, (ball_subset_ball hb).trans hx, (ball_subset_ball hb).trans hy⟩

end FlatModel

section Pyramid

variable {n : ℕ}

/-- Horizontal distance to the complement of the base cube. -/
noncomputable def resetWall (Q : Set (Ambient n)) (x : Ambient (n+1)) : ℝ :=
  infDist (dropLast x) Qᶜ

/-- Open double pyramid, in the Euclidean chart of its preactivation plane. -/
def resetDoublePyramid (Q : Set (Ambient n)) (b : ℝ) : Set (Ambient (n+1)) :=
  {x | |x (Fin.last n)| < b*resetWall Q x}

private theorem resetWall_le_add_dist (Q : Set (Ambient n)) (x y : Ambient (n+1)) :
    resetWall Q x ≤ resetWall Q y + dist x y :=
  (infDist_le_infDist_add_dist (x := dropLast x) (y := dropLast y)).trans
    (add_le_add le_rfl (dropLast_dist_le x y))

private theorem reset_height_le_add_dist (x y : Ambient (n+1)) :
    |y (Fin.last n)| ≤ |x (Fin.last n)| + dist x y := by
  have hd : |y (Fin.last n) - x (Fin.last n)| ≤ dist x y := by
    simpa only [Real.dist_eq, dist_comm y x] using PiLp.dist_apply_le y x (Fin.last n)
  calc
    _ = |x (Fin.last n) + (y (Fin.last n) - x (Fin.last n))| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hd)

/-- Under the thin aperture the distance to the sloped support wall
controls the horizontal wall distance, with explicit slope loss. -/
theorem resetDoublePyramid_ball_of_thin (Q : Set (Ambient n)) {b η : ℝ}
    (hb : 0 ≤ b) (_hηb : η < b) {x : Ambient (n+1)}
    (hx : |x (Fin.last n)| ≤ η*resetWall Q x) :
    ball x (((b-η)/(1+b))*resetWall Q x) ⊆ resetDoublePyramid Q b := by
  intro y hy
  have hy' : dist y x < ((b-η)/(1+b))*resetWall Q x := hy
  have hden : 0 < 1+b := by linarith
  have hd := (lt_div_iff₀ hden).mp (show dist y x < (b-η)*resetWall Q x/(1+b) by
    simpa only [div_mul_eq_mul_div] using hy')
  have hwall := mul_le_mul_of_nonneg_left (resetWall_le_add_dist Q x y) hb
  have hh := reset_height_le_add_dist x y
  rw [dist_comm x y] at hwall hh
  change |y (Fin.last n)| < b*resetWall Q y
  nlinarith

/-- The pyramid definition is open for arbitrary base sets. -/
theorem isOpen_resetDoublePyramid (Q : Set (Ambient n)) (b : ℝ) :
    IsOpen (resetDoublePyramid Q b) := by
  refine isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last n)).abs) ?_
  exact continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast n))

private theorem down_dist_abs (x : Ambient (n+1)) (h : ℝ) : dist (down x h) x = |h| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [down, dropLast, Real.sqrt_sq_eq_abs]

private theorem resetWall_down (Q : Set (Ambient n)) (x : Ambient (n+1)) (h : ℝ) :
    resetWall Q (down x h) = resetWall Q x := by simp [resetWall, down_drop]

/-- Placement data for a flat reset chart. The chart is a physical
isometry; its base has physical size, so a separate scale factor is not
needed in the distance estimates. -/
structure ThinOutwardResetChart (F D support : Set (Ambient (n+1))) (b η : ℝ) where
  base : Set (Ambient n)
  pose : Ambient (n+1) ≃ᵢ Ambient (n+1)
  support_eq : support = pose '' resetDoublePyramid base b
  flat : ∀ u ∈ resetDoublePyramid base b, pose u ∈ F ↔ 0 < u (Fin.last n)
  thin : ∀ u ∈ resetDoublePyramid base b, pose u ∈ D → pose u ∉ F →
    -(η*resetWall base u) ≤ u (Fin.last n)

namespace ThinOutwardResetChart

private theorem foot_mem_old_closure {F D support : Set (Ambient (n+1))} {b η : ℝ}
    (chart : ThinOutwardResetChart F D support b η) (hb : 0 < b) {u : Ambient (n+1)}
    (hwall : 0 < resetWall chart.base u) :
    chart.pose (down u (u (Fin.last n))) ∈ closure F := by
  let foot := down u (u (Fin.last n))
  have hzero : foot (Fin.last n) = 0 := by dsimp [foot]; rw [down_last, sub_self]
  have hwfoot := resetWall_down chart.base u (u (Fin.last n))
  rw [Metric.mem_closure_iff]
  intro ε hε
  let h := min (ε/2) (b*resetWall chart.base u/2)
  have hh : 0 < h := lt_min (half_pos hε) (half_pos (mul_pos hb hwall))
  have hheight : down foot (-h) (Fin.last n) = h := by rw [down_last, hzero, zero_sub, neg_neg]
  have hbelow : h < b*resetWall chart.base u :=
    (min_le_right _ _).trans_lt (half_lt_self (mul_pos hb hwall))
  have hpyr : down foot (-h) ∈ resetDoublePyramid chart.base b := by
    change |down foot (-h) (Fin.last n)| < b*resetWall chart.base (down foot (-h))
    rw [hheight, abs_of_pos hh, resetWall_down, hwfoot]
    exact hbelow
  refine ⟨chart.pose (down foot (-h)), (chart.flat _ hpyr).mpr (by rwa [hheight]), ?_⟩
  rw [dist_comm, chart.pose.dist_eq, down_dist_abs, abs_neg, abs_of_pos hh]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- If a chart clips the testing ball, a changed point in that chart
moves to the old closed fluid by projection to the activation plane,
and to the actual closed exterior by a short normal descent. -/
theorem companions_in_clipped_ball {F D support : Set (Ambient (n+1))} {b η : ℝ}
    (chart : ThinOutwardResetChart F D support b η) (hη : 0 < η) (hηb : 2*η < b)
    {z x : Ambient (n+1)} {r : ℝ} (hr : 0 < r)
    (hclip : ¬ ball z r ⊆ support) (hxB : x ∈ ball z r)
    (hxS : x ∈ support) (hxD : x ∈ D) (hxF : x ∉ F) :
    ∃ u ∈ closure F, ∃ v ∈ Dᶜ,
      dist x u ≤ 4*η*(1+b)/(b-η)*r ∧ dist x v ≤ 4*η*(1+b)/(b-η)*r := by
  have hb : 0 < b := by linarith
  have hgap : 0 < b-η := by linarith
  have hden : 0 < 1+b := by linarith
  rw [chart.support_eq] at hxS
  obtain ⟨y, hy, rfl⟩ := hxS
  let wall := resetWall chart.base y
  have hwp : 0 < wall := by
    have hy' : |y (Fin.last n)| < b*wall := hy
    exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt hy') hb.le
  have htop : y (Fin.last n) ≤ 0 :=
    le_of_not_gt (fun h => hxF ((chart.flat y hy).mpr h))
  have hlo : -(η*wall) ≤ y (Fin.last n) := chart.thin y hy hxD hxF
  have hthin : |y (Fin.last n)| ≤ η*wall := by rw [abs_of_nonpos htop]; linarith
  have hinside := resetDoublePyramid_ball_of_thin chart.base hb.le (by linarith) hthin
  obtain ⟨w, hwB, hwS⟩ := not_subset.mp hclip
  have hydist : ((b-η)/(1+b))*wall ≤ dist (chart.pose y) w := by
    by_contra! h
    apply hwS
    rw [chart.support_eq]
    refine ⟨chart.pose.symm w, hinside ?_, chart.pose.apply_symm_apply w⟩
    change dist (chart.pose.symm w) y < ((b-η)/(1+b))*wall
    rw [← chart.pose.dist_eq, chart.pose.apply_symm_apply, dist_comm]
    exact h
  have hxz : dist (chart.pose y) z < r := hxB
  have hwz : dist w z < r := hwB
  have hdiam : dist (chart.pose y) w < 2*r := by
    linarith [dist_triangle (chart.pose y) z w, dist_comm z w]
  have hwallBound : ((b-η)/(1+b))*wall ≤ 2*r := hydist.trans hdiam.le
  have hBudget : 2*η*wall ≤ 4*η*(1+b)/(b-η)*r := by
    have hpos : 0 < (b-η)/(1+b) := div_pos hgap hden
    calc
      2*η*wall ≤ (2*η/((b-η)/(1+b)))*(2*r) := by
        have hm := mul_le_mul_of_nonneg_left hwallBound (show 0 ≤ 2*η/((b-η)/(1+b)) by positivity)
        have he : (2*η/((b-η)/(1+b)))*(((b-η)/(1+b))*wall) = 2*η*wall := by
          field_simp
        rwa [he] at hm
      _ = _ := by field_simp; ring
  let u := down y (y (Fin.last n))
  let v := down y (y (Fin.last n)+2*η*wall)
  have huu : chart.pose u ∈ closure F := chart.foot_mem_old_closure hb hwp
  have hvheight : v (Fin.last n) = -(2*η*wall) := by
    dsimp [v]
    rw [down_last]
    ring
  have hvP : v ∈ resetDoublePyramid chart.base b := by
    change |v (Fin.last n)| < b*resetWall chart.base v
    rw [hvheight, abs_neg, abs_of_pos (by positivity), resetWall_down]
    exact mul_lt_mul_of_pos_right hηb hwp
  have hvF : chart.pose v ∉ F := by
    intro h
    have hbad := (chart.flat v hvP).mp h
    rw [hvheight] at hbad
    linarith [mul_pos (show 0 < 2*η by positivity) hwp]
  have hvD : chart.pose v ∈ Dᶜ := by
    intro h
    have hbad := chart.thin v hvP h hvF
    rw [hvheight, resetWall_down] at hbad
    linarith [mul_pos hη hwp]
  refine ⟨chart.pose u, huu, chart.pose v, hvD, ?_, ?_⟩
  · rw [chart.pose.dist_eq, dist_comm, down_dist_abs]
    linarith [mul_nonneg hη.le hwp.le]
  · rw [chart.pose.dist_eq, dist_comm, down_dist_abs, abs_of_nonneg (by linarith)]
    linarith

end ThinOutwardResetChart

private theorem local_fluid_companions_close {F D : Set (Ambient (n+1))}
    (hF : F.Nonempty) {z : Ambient (n+1)} {r δ : ℝ}
    (h : ∀ x ∈ ball z r, x ∈ D → ∃ y ∈ closure F, dist x y ≤ δ) :
    phaseNearOn (closure D) (closure F) (ball z r) δ := by
  intro x hxB hx
  obtain ⟨y, hy, hd⟩ := exists_mem_closure_infDist_eq_dist hF x
  refine ⟨y, hy, ?_⟩
  rw [← hd]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hgap : 0 < r-dist x z := sub_pos.mpr hxB
  obtain ⟨p, hp, hdist⟩ := (Metric.mem_closure_iff.mp hx) (min ε (r-dist x z)) (lt_min hε hgap)
  have hpB : p ∈ ball z r := by
    have hpz : dist p z ≤ dist p x+dist x z := dist_triangle _ _ _
    have hd' : dist p x < r-dist x z := by
      rw [dist_comm]
      exact hdist.trans_le (min_le_right _ _)
    change dist p z < r
    linarith
  obtain ⟨q, hq, hpq⟩ := h p hpB hp
  rw [← infDist_closure (s := F) (x := x)]
  exact (infDist_le_dist_of_mem hq).trans (by
    linarith [dist_triangle x p q, hdist.trans_le (min_le_left _ _)])

private theorem closure_mono_on_ball {F D : Set (Ambient (n+1))}
    {z : Ambient (n+1)} {r : ℝ} (h : ∀ x ∈ ball z r, x ∈ F → x ∈ D)
    {x : Ambient (n+1)} (hxB : x ∈ ball z r) (hxF : x ∈ closure F) :
    x ∈ closure D := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hgap : 0 < r-dist x z := sub_pos.mpr hxB
  obtain ⟨p, hp, hdist⟩ := (Metric.mem_closure_iff.mp hxF) (min ε (r-dist x z)) (lt_min hε hgap)
  have hpB : p ∈ ball z r := by
    have hpz : dist p z ≤ dist p x+dist x z := dist_triangle _ _ _
    have hd' : dist p x < r-dist x z := by
      rw [dist_comm]
      exact hdist.trans_le (min_le_right _ _)
    change dist p z < r
    linarith
  exact ⟨p, h p hpB hp, hdist.trans_le (min_le_left _ _)⟩

/-- The first concrete local reset comparison. Every added point in the
testing ball is in a clipped, previously flat child chart with the
specified thin aperture. No assignment of a child to accumulation
points of the closed phase is required. -/
theorem bilateralPhaseComparison_of_clipped_reset_charts {ι : Type*}
    {F D : Set (Ambient (n+1))} (hF : F.Nonempty)
    (support : ι → Set (Ambient (n+1))) {b η : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (chart : ∀ i, ThinOutwardResetChart F D (support i) b η)
    {z : Ambient (n+1)} {r : ℝ} (hr : 0 < r)
    (hout : ∀ x ∈ ball z r, x ∈ F → x ∈ D)
    (hcover : ∀ x ∈ ball z r, x ∈ D → x ∉ F → ∃ i, x ∈ support i)
    (hclip : ∀ i, ¬ ball z r ⊆ support i) :
    BilateralPhaseComparison D F (ball z r) (4*η*(1+b)/(b-η)*r) := by
  let budget := 4*η*(1+b)/(b-η)*r
  have hb : 0 < b := by linarith
  have hgap : 0 < b-η := by linarith
  have hbudget : 0 ≤ budget := by dsimp [budget]; positivity
  have hcomp {x : Ambient (n+1)} (hxB : x ∈ ball z r) (hxD : x ∈ D) (hxF : x ∉ F) :
      ∃ u ∈ closure F, ∃ v ∈ Dᶜ, dist x u ≤ budget ∧ dist x v ≤ budget := by
    obtain ⟨i, hi⟩ := hcover x hxB hxD hxF
    exact (chart i).companions_in_clipped_ball hη hηb hr (hclip i) hxB hi hxD hxF
  constructor
  · apply local_fluid_companions_close hF
    intro x hxB hxD
    by_cases hxF : x ∈ F
    · exact ⟨x, subset_closure hxF, by rwa [dist_self]⟩
    · obtain ⟨u, hu, _, _, hd, _⟩ := hcomp hxB hxD hxF
      exact ⟨u, hu, hd⟩
  · intro x hxB hxF
    exact ⟨x, closure_mono_on_ball hout hxB hxF, by rwa [dist_self]⟩
  · intro x hxB hxD
    exact ⟨x, (fun hxF => hxD (hout x hxB hxF)), by rwa [dist_self]⟩
  · intro x hxB hxF
    by_cases hxD : x ∈ D
    · obtain ⟨_, _, v, hv, _, hd⟩ := hcomp hxB hxD hxF
      exact ⟨v, hv, hd⟩
    · exact ⟨x, hxD, by rwa [dist_self]⟩

private theorem base_mem_of_resetDoublePyramid {Q : Set (Ambient n)} {b : ℝ}
    (_hb : 0 < b) {x : Ambient (n+1)} (hx : x ∈ resetDoublePyramid Q b) :
    dropLast x ∈ Q := by
  by_contra h
  have hw : resetWall Q x = 0 := infDist_zero_of_mem (show dropLast x ∈ Qᶜ from h)
  change |x (Fin.last n)| < b*resetWall Q x at hx
  rw [hw, mul_zero] at hx
  exact (abs_nonneg _).not_gt hx

/-- The initial flat placement of disjoint physical reset supports. Each
insertion is placed in its actual double pyramid. Its lower depth bound
passes to the full union because distinct base cells have disjoint
pyramids. -/
noncomputable def flatResetArrayChart {ι : Type*}
    (Q : ι → Set (Ambient n)) (inserted : ι → Set (Ambient (n+1))) {b η : ℝ}
    (hb : 0 < b) (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupport : ∀ i, inserted i ⊆ resetDoublePyramid (Q i) b)
    (hdepth : ∀ i x, x ∈ inserted i → -(η*resetWall (Q i) x) ≤ x (Fin.last n))
    (i : ι) :
    ThinOutwardResetChart (upperHalfSpace n) (upperHalfSpace n ∪ ⋃ j, inserted j)
      (resetDoublePyramid (Q i) b) b η where
  base := Q i
  pose := IsometryEquiv.refl _
  support_eq := by
    change resetDoublePyramid (Q i) b = id '' resetDoublePyramid (Q i) b
    rw [image_id]
  flat := fun _ _ => Iff.rfl
  thin := by
    intro u hu hD hF
    rcases hD with hp | hp
    · exact (hF hp).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      have he : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdis hne) (base_mem_of_resetDoublePyramid hb hu)
          (base_mem_of_resetDoublePyramid hb (hsupport j hj))
      subst j
      exact hdepth i u hj

/-- At the first flat placement, if the observation ball clips every
support, the reference model is the actual upper half-space. -/
theorem bilateralPhaseComparison_of_flat_reset_array {ι : Type*}
    (Q : ι → Set (Ambient n)) (inserted : ι → Set (Ambient (n+1)))
    {b η : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupport : ∀ i, inserted i ⊆ resetDoublePyramid (Q i) b)
    (hdepth : ∀ i x, x ∈ inserted i → -(η*resetWall (Q i) x) ≤ x (Fin.last n))
    {z : Ambient (n+1)} {r : ℝ} (hr : 0 < r)
    (hclip : ∀ i, ¬ ball z r ⊆ resetDoublePyramid (Q i) b) :
    BilateralPhaseComparison (upperHalfSpace n ∪ ⋃ j, inserted j) (upperHalfSpace n)
      (ball z r) (4*η*(1+b)/(b-η)*r) := by
  have hb : 0 < b := by linarith
  have hne : (upperHalfSpace n).Nonempty :=
    ⟨(WithLp.toLp 2 (fun _ : Fin (n+1) => (1:ℝ)) : Ambient (n+1)), show (0:ℝ) < 1 by norm_num⟩
  refine bilateralPhaseComparison_of_clipped_reset_charts hne
    (fun i => resetDoublePyramid (Q i) b) hη hηb
    (flatResetArrayChart Q inserted hb hdis hsupport hdepth) hr
    (fun _ _ hx => Or.inl hx) ?_ hclip
  intro x _ hx hno
  rcases hx with hx | hx
  · exact (hno hx).elim
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hsupport i hi⟩

/-- One full flat generation gives the bilateral-model test at every
center and radius. A ball contained in a support sees exactly the
corresponding isolated insertion. A ball that clips every support uses
the basal half-space and the quantitative chart comparison. -/
theorem flat_reset_array_local_models {ι : Type*}
    (Q : ι → Set (Ambient n)) (inserted : ι → Set (Ambient (n+1)))
    {b η K M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b) (hK : 3 ≤ K) (hM : 0 < M)
    (hsmall : (4*η*(1+b)/(b-η))*M ≤ ε)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupport : ∀ i, inserted i ⊆ resetDoublePyramid (Q i) b)
    (hdepth : ∀ i x, x ∈ inserted i → -(η*resetWall (Q i) x) ≤ x (Fin.last n))
    (hmodel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ inserted i) K) :
    ∀ z : Ambient (n+1), ∀ r > 0, ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (upperHalfSpace n ∪ ⋃ j, inserted j) V (ball z (M*r)) (ε*r) := by
  classical
  intro z r hr
  have hb : 0 < b := by linarith
  have hgap : 0 < b-η := by linarith
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (4*η*(1+b)/(b-η))*M).trans hsmall
  have hεr := mul_nonneg hε hr.le
  let D := upperHalfSpace n ∪ ⋃ j, inserted j
  by_cases hcase : ∃ i, ball z (M*r) ⊆ resetDoublePyramid (Q i) b
  · obtain ⟨i, hi⟩ := hcase
    let V := upperHalfSpace n ∪ inserted i
    have hVD (x : Ambient (n+1)) (_ : x ∈ ball z (M*r)) : x ∈ V → x ∈ D := by
      rintro (hh | hh)
      · exact Or.inl hh
      · exact Or.inr (mem_iUnion.mpr ⟨i, hh⟩)
    have hDV (x : Ambient (n+1)) (hx : x ∈ ball z (M*r)) : x ∈ D → x ∈ V := by
      rintro (hh | hh)
      · exact Or.inl hh
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hh
        have he : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdis hne) (base_mem_of_resetDoublePyramid hb (hi hx))
            (base_mem_of_resetDoublePyramid hb (hsupport j hj))
        subst j
        exact Or.inr hj
    refine ⟨V, hmodel i, ?_⟩
    exact ⟨fun x hx hd => ⟨x, closure_mono_on_ball hDV hx hd, by simpa using hεr⟩,
      fun x hx hv => ⟨x, closure_mono_on_ball hVD hx hv, by simpa using hεr⟩,
      fun x hx hd => ⟨x, fun hv => hd (hVD x hx hv), by simpa using hεr⟩,
      fun x hx hv => ⟨x, fun hd => hv (hDV x hx hd), by simpa using hεr⟩⟩
  · have hclip (i : ι) : ¬ ball z (M*r) ⊆ resetDoublePyramid (Q i) b :=
      fun h => hcase ⟨i, h⟩
    have hh := bilateralPhaseComparison_of_flat_reset_array Q inserted hη hηb
      hdis hsupport hdepth (mul_pos hM hr) hclip
    have hbound : (4*η*(1+b)/(b-η))*(M*r) ≤ ε*r := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsmall hr.le
    have widen {U V : Set (Ambient (n+1))}
        (h : phaseNearOn U V (ball z (M*r)) ((4*η*(1+b)/(b-η))*(M*r))) :
        phaseNearOn U V (ball z (M*r)) (ε*r) := by
      intro x hx hxU
      obtain ⟨y, hy, hd⟩ := h x hx hxU
      exact ⟨y, hy, hd.trans hbound⟩
    exact ⟨upperHalfSpace n, (uniformPhaseModel_upperHalfSpace n).mono_constant (by norm_num) hK,
      widen hh.fluid, widen hh.fluid_rev, widen hh.solid, widen hh.solid_rev⟩

/-- The total displacement budget from an earlier flat chart decreases
the parent wall distance and increases the normal height by at most the
same amount. This gives the explicit enlarged aperture of a reset. -/
theorem reset_aperture_of_companion (Q : Set (Ambient n))
    {A s H q η : ℝ} (hA : 0 < A) (hs : 0 < s) (hH : 0 ≤ H) (hq : q < 1) (hη : 0 ≤ η)
    (hsmall : H/(A*(1-q)) < 1) {x y : Ambient (n+1)}
    (hclear : A*s ≤ resetWall Q x)
    (hdepth : |x (Fin.last n)| ≤ η*resetWall Q x)
    (hcomp : dist x y ≤ H*s/(1-q)) :
    0 < resetWall Q y ∧
      |y (Fin.last n)| ≤ ((η+H/(A*(1-q)))/(1-H/(A*(1-q))))*resetWall Q y := by
  let δ := H/(A*(1-q))
  have hq' : 0 < 1-q := sub_pos.mpr hq
  have hδ : 0 ≤ δ := div_nonneg hH (mul_nonneg hA.le hq'.le)
  have hden : 0 < 1-δ := sub_pos.mpr hsmall
  have hwp : 0 < resetWall Q x := (mul_pos hA hs).trans_le hclear
  have heq : H*s/(1-q) = δ*(A*s) := by dsimp [δ]; field_simp
  have hmove : dist x y ≤ δ*resetWall Q x := by
    rw [heq] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_left hclear hδ)
  have hremain : (1-δ)*resetWall Q x ≤ resetWall Q y := by
    linarith [resetWall_le_add_dist Q x y]
  have hywp : 0 < resetWall Q y := (mul_pos hden hwp).trans_le hremain
  refine ⟨hywp, ?_⟩
  change |y (Fin.last n)| ≤ ((η+δ)/(1-δ))*resetWall Q y
  calc
    |y (Fin.last n)| ≤ (η+δ)*resetWall Q x := by
      linarith [reset_height_le_add_dist x y]
    _ = ((η+δ)/(1-δ))*((1-δ)*resetWall Q x) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hremain (div_nonneg (add_nonneg hη hδ) hden.le)

/-- The same aperture holds at limit points of the reset union if the
physical one-generation displacement decreases geometrically. -/
theorem reset_aperture_of_generation_shadow (Q : Set (Ambient n))
    (D : ℕ → Set (Ambient (n+1))) (h₀ : (D 0).Nonempty)
    {A s H q η : ℝ} (hA : 0 < A) (hs : 0 < s) (hH : 0 ≤ H) (hq₀ : 0 ≤ q)
    (hq : q < 1) (hη : 0 ≤ η) (hsmall : H/(A*(1-q)) < 1)
    (hclear : ∀ x ∈ closure (D 0), A*s ≤ resetWall Q x)
    (hdepth : ∀ x ∈ closure (D 0), |x (Fin.last n)| ≤ η*resetWall Q x)
    (hstep : ∀ j y, y ∈ D (j+1) → ∃ x ∈ closure (D j), dist y x ≤ (H*s)*q^j)
    {y : Ambient (n+1)} (hy : y ∈ closure (⋃ j, D j)) :
    0 < resetWall Q y ∧
      |y (Fin.last n)| ≤ ((η+H/(A*(1-q)))/(1-H/(A*(1-q))))*resetWall Q y := by
  obtain ⟨x, hx, hd⟩ := generation_shadow D h₀ (mul_nonneg hH hs.le) hq₀ hq hstep y hy
  exact reset_aperture_of_companion Q hA hs hH hq hη hsmall (hclear x hx) (hdepth x hx) hd

end Pyramid

section ResetHierarchy

variable {n : ℕ} {ι : Type*}

/-- Uniform contraction gives a deepest support that contains the whole
testing ball. The empty word is a synthetic root for the global frozen
model. At a deepest support every immediate child clips the ball. -/
theorem exists_deepest_reset_support (support : List ι → Set (Ambient (n+1)))
    (hroot : support [] = univ) {B q : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ support w, ∀ y ∈ support w, dist x y ≤ B*q^w.length)
    (z : Ambient (n+1)) {r : ℝ} (hr : 0 < r) :
    ∃ w : List ι, ball z r ⊆ support w ∧
      ∀ v : List ι, ball z r ⊆ support v → v.length ≤ w.length := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (r/2)/B by positivity) hq₁
  have hdepth (w : List ι) (hw : ball z r ⊆ support w) : w.length ≤ N := by
    by_contra! hNw
    have hwne : w ≠ [] := by
      intro h
      subst w
      simp at hNw
    have hzd : down z (r/2) ∈ ball z r := by
      rw [mem_ball, down_dist _ _ (half_pos hr).le]
      exact half_lt_self hr
    have hh := hdiam w hwne (down z (r/2)) (hw hzd) z (hw (mem_ball_self hr))
    rw [down_dist _ _ (half_pos hr).le] at hh
    have hp := pow_le_pow_of_le_one hq hq₁.le hNw.le
    have hsmall := (lt_div_iff₀ hB).mp hN
    linarith [hh.trans (mul_le_mul_of_nonneg_left hp hB.le), mul_comm B (q^N)]
  let P (l : ℕ) := ∃ w : List ι, w.length = l ∧ ball z r ⊆ support w
  have h₀ : P 0 := ⟨[], rfl, by simp [hroot]⟩
  obtain ⟨w, hwlen, hw⟩ := Nat.findGreatest_spec (Nat.zero_le N) h₀
  refine ⟨w, hw, ?_⟩
  intro v hv
  rw [hwlen]
  exact Nat.le_findGreatest (hdepth v hv) (show P v.length from ⟨v, rfl, hv⟩)

/-- Repeated outward placement yields the local bilateral-model test
once the frozen models, immediate-child coverage, and flat thin charts
are supplied in physical coordinates. The slowly accumulating closed
fluid is handled by the closure comparison, with no infinite addresses. -/
theorem reset_local_models_of_nested_thin_charts {D : Set (Ambient (n+1))}
    (support frozen : List ι → Set (Ambient (n+1))) (hroot : support [] = univ)
    {B q b η K M ε : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hη : 0 < η) (hηb : 2*η < b) (hM : 0 < M)
    (hsmall : (4*η*(1+b)/(b-η))*M ≤ ε)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ support w, ∀ y ∈ support w, dist x y ≤ B*q^w.length)
    (hmodel : ∀ w, UniformPhaseModel (frozen w) K)
    (hne : ∀ w, (frozen w).Nonempty)
    (hout : ∀ w x, x ∈ support w → x ∈ frozen w → x ∈ D)
    (hcover : ∀ w x, x ∈ support w → x ∈ D → x ∉ frozen w →
      ∃ i, x ∈ support (w ++ [i]))
    (hchart : ∀ w i, ThinOutwardResetChart (frozen w) D (support (w ++ [i])) b η) :
    ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r) := by
  intro z _ r hr
  obtain ⟨w, hw, hdeep⟩ := exists_deepest_reset_support support hroot hB hq hq₁ hdiam z
    (mul_pos hM hr)
  have hclip (i : ι) : ¬ ball z (M*r) ⊆ support (w ++ [i]) := by
    intro h
    have hh := hdeep _ h
    simp at hh
  have hh := bilateralPhaseComparison_of_clipped_reset_charts (hne w)
    (fun i => support (w ++ [i])) hη hηb (hchart w) (mul_pos hM hr)
    (fun x hx => hout w x (hw hx)) (fun x hx => hcover w x (hw hx)) hclip
  have hbound : (4*η*(1+b)/(b-η))*(M*r) ≤ ε*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall hr.le
  have widen {U V : Set (Ambient (n+1))}
      (h : phaseNearOn U V (ball z (M*r)) ((4*η*(1+b)/(b-η))*(M*r))) :
      phaseNearOn U V (ball z (M*r)) (ε*r) := by
    intro x hx hxU
    obtain ⟨y, hy, hd⟩ := h x hx hxU
    exact ⟨y, hy, hd.trans hbound⟩
  exact ⟨frozen w, hmodel w, widen hh.fluid, widen hh.fluid_rev, widen hh.solid, widen hh.solid_rev⟩

end ResetHierarchy

end ABG5
