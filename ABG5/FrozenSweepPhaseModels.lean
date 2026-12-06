module

public import ABG5.FrozenArrayUniformModels
public import ABG5.LocalReturnGeometry
public import ABG5.FrozenProductFlux

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology NNReal

section Product

variable {E : Type*} [NormedAddCommGroup E]

private theorem uniform_path_continuous (p : ℝ → E) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (p s) (p t) ≤ L*|s-t|) :
    ContinuousOn p (Icc (0:ℝ) 1) := by
  let C : ℝ≥0 := ⟨L,hL⟩
  refine LipschitzOnWith.continuousOn (K := C) (lipschitzOnWith_iff_dist_le_mul.mpr ?_)
  intro s hs t ht
  change dist (p s) (p t) ≤ L*dist s t
  rw [Real.dist_eq]
  exact hp s hs t ht

private theorem uniformCurves_joinedIn {U : Set E} {x y : E} {K : ℝ}
    (hU : UniformPhaseCurves U K) (hK : 0 < K) (hx : x ∈ U) (hy : y ∈ U) :
    JoinedIn U x y := by
  by_cases hxy : x = y
  · subst y
    exact JoinedIn.refl hx
  obtain ⟨p,hp₀,hp₁,hpL,hpB⟩ := hU x hx y hy
  refine JoinedIn.ofLine (uniform_path_continuous p (mul_nonneg hK.le dist_nonneg) hpL)
    hp₀ hp₁ ?_
  rintro _ ⟨t,ht,rfl⟩
  by_cases hz : t = 0
  · simpa [hz, hp₀]
  by_cases ho : t = 1
  · simpa [ho, hp₁]
  exact hpB t ht (mem_ball_self (div_pos
    (mul_pos (lt_min (lt_of_le_of_ne ht.1 (Ne.symm hz))
      (sub_pos.mpr (lt_of_le_of_ne ht.2 ho))) (dist_pos.mpr hxy)) hK))

private theorem uniformCurve_anchor {U : Set E} {K : ℝ} (h : UniformPhaseCurves U K)
    (hK : 1 ≤ K) (hunbounded : ∀ (p : E) (R : ℝ), ∃ y ∈ U, R ≤ dist p y)
    (p : E) (hp : p ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ v, dist p v = 2*K*r ∧ ball v (r/K) ⊆ U := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨y,hy,hd⟩ := hunbounded p (4*K*r)
  obtain ⟨f,h0,h1,hL,hB⟩ := h p hp y hy
  have hpC := uniform_path_continuous f (mul_nonneg hK₀.le dist_nonneg) hL
  have hdC : ContinuousOn (fun t => dist p (f t)) (Icc (0:ℝ) 1) :=
    ((continuous_const : Continuous (fun _ : E => p)).dist continuous_id).comp_continuousOn hpC
  have hdmid : 2*K*r ∈ Icc (dist p (f 0)) (dist p (f 1)) := by
    rw [h0,h1,dist_self]
    refine ⟨by positivity,?_⟩
    exact (by nlinarith [mul_pos hK₀ hr] : 2*K*r ≤ 4*K*r).trans hd
  obtain ⟨t,ht,htd⟩ := intermediate_value_Icc zero_le_one hdC hdmid
  change dist p (f t) = 2*K*r at htd
  have hstart := hL t ht 0 ⟨le_rfl,zero_le_one⟩
  rw [h0, sub_zero, abs_of_nonneg ht.1, dist_comm (f t) p, htd] at hstart
  have hend := hL t ht 1 ⟨zero_le_one,le_rfl⟩
  rw [h1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hend
  have hfar : 2*K*r ≤ dist (f t) y := by linarith [dist_triangle p (f t) y]
  have hstart' : r ≤ t*dist p y := by
    apply le_of_mul_le_mul_left _ hK₀
    nlinarith
  have hend' : r ≤ (1-t)*dist p y := by
    apply le_of_mul_le_mul_left _ hK₀
    nlinarith
  refine ⟨f t,htd,(ball_subset_ball ?_).trans (hB t ht)⟩
  apply div_le_div_of_nonneg_right _ hK₀.le
  rw [min_mul_of_nonneg _ _ (show 0 ≤ dist p y from dist_nonneg)]
  exact le_min hstart' hend'

private theorem product_bridge_clearance {U : Set E} {K r : ℝ} {x v : E} {f : ℝ → E}
    (hK : 1 ≤ K) (hr : 0 < r) (hxv : r ≤ dist x v) (hv : ball v (r/K) ⊆ U)
    (hf₁ : f 1 = v)
    (hL : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (f s) (f t) ≤ K*dist x v*|s-t|)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ball (f t) (min t (1-t)*dist x v/K) ⊆ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ball (f t) (t*(r/(2*K^3))) ⊆ U := by
  have hk : 0 < K := by linarith
  have hK₂ : 1 ≤ K^2 := by nlinarith
  have hK₃ : K ≤ K^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hK₂ hk.le]
  have hnearSize : r/(2*K^3) ≤ (r/K)/2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
  have hfrom := hL t ht 1 ⟨zero_le_one,le_rfl⟩
  rw [hf₁, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hfrom
  by_cases hnear : dist (f t) v ≤ (r/K)/2
  · have hSize := (mul_le_of_le_one_left (div_nonneg hr.le (by positivity)) ht.2).trans hnearSize
    exact (ball_subset_ball' (show t*(r/(2*K^3))+dist (f t) v ≤ r/K by linarith)).trans hv
  · have hfar : r/(2*K^3) ≤ (1-t)*dist x v/K := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2*K^3) hk).mpr
      have hh : r/K/2 ≤ K*dist x v*(1-t) := (lt_of_not_ge hnear).le.trans hfrom
      rw [div_div] at hh
      have hh' := (div_le_iff₀ (by positivity : 0 < K*2)).mp hh
      nlinarith [mul_le_mul_of_nonneg_right hh' hk.le]
    have hfar' : r/(2*K^3) ≤ dist x v/K :=
      (div_le_div_of_nonneg_left hr.le hk (by linarith)).trans
        (div_le_div_of_nonneg_right hxv hk.le)
    have hBt := hB t ht
    rw [min_mul_of_nonneg _ _ (show 0 ≤ dist x v from dist_nonneg),
      ← min_div_div_right hk.le] at hBt
    refine (ball_subset_ball (le_min ?_ ?_)).trans hBt
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfar' ht.1
    · exact (mul_le_of_le_one_left (div_nonneg hr.le (by positivity)) ht.2).trans hfar

private theorem product_join_speed {f : ℝ → E} {L a : ℝ} {p q : ℝ → E}
    (hp : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, dist (p s) (p t) ≤ L*|s-t|)
    (hq : ∀ s ∈ Icc a 1, ∀ t ∈ Icc a 1, dist (q s) (q t) ≤ L*|s-t|)
    (hleft : ∀ t ∈ Icc 0 a, f t = p t) (hright : ∀ t ∈ Icc a 1, f t = q t) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (f s) (f t) ≤ L*|s-t| := by
  have ordered (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
      dist (f s) (f t) ≤ L*|s-t| := by
    by_cases hsa : s ≤ a
    · by_cases hta : t ≤ a
      · rw [hleft s ⟨hs.1,hsa⟩, hleft t ⟨ht.1,hta⟩]
        exact hp s ⟨hs.1,hsa⟩ t ⟨ht.1,hta⟩
      · have ha : a ≤ t := (lt_of_not_ge hta).le
        have h₁ : dist (f s) (f a) ≤ L*|s-a| := by
          rw [hleft s ⟨hs.1,hsa⟩, hleft a ⟨hs.1.trans hsa,le_rfl⟩]
          exact hp s ⟨hs.1,hsa⟩ a ⟨hs.1.trans hsa,le_rfl⟩
        have h₂ : dist (f a) (f t) ≤ L*|a-t| := by
          rw [hright a ⟨le_rfl,ha.trans ht.2⟩, hright t ⟨ha,ht.2⟩]
          exact hq a ⟨le_rfl,ha.trans ht.2⟩ t ⟨ha,ht.2⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hsa)] at h₁
        rw [abs_of_nonpos (sub_nonpos.mpr ha)] at h₂
        rw [abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [dist_triangle (f s) (f a) (f t)]
    · have ha : a ≤ s := (lt_of_not_ge hsa).le
      rw [hright s ⟨ha,hs.2⟩, hright t ⟨ha.trans hst,ht.2⟩]
      exact hq s ⟨ha,hs.2⟩ t ⟨ha.trans hst,ht.2⟩
  intro s hs t ht
  rcases le_total s t with h | h
  · exact ordered s t hs ht h
  · simpa only [dist_comm (f t) (f s), abs_sub_comm t s] using ordered t s ht hs h


variable {n : ℕ}

private def productLift (v : Ambient n) (t : ℝ) : Ambient (n+1) :=
  WithLp.toLp 2 (Fin.snoc v.ofLp t)

@[simp] private theorem productLift_drop (v : Ambient n) (t : ℝ) :
    dropLast (productLift v t) = v := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [productLift,dropLast]

@[simp] private theorem productLift_last (v : Ambient n) (t : ℝ) :
    productLift v t (Fin.last n) = t := by simp [productLift]

@[simp] private theorem productLift_self (x : Ambient (n+1)) :
    productLift (dropLast x) (x (Fin.last n)) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [productLift]
  · simp [productLift,dropLast]

private theorem productLift_dist_le (u v : Ambient n) (s t : ℝ) :
    dist (productLift u s) (productLift v t) ≤ dist u v + |s-t| := by
  have h₁ : dist (productLift u s) (productLift v s) = dist u v := by
    have he : productLift u s = atHeight u (productLift v s) := by
      simp [productLift, atHeight]
    rw [he, atHeight_dist, productLift_drop]
  have h₂ : productLift v s = down (productLift v t) (t-s) := by
    unfold down
    rw [productLift_drop, productLift_last, sub_sub_cancel]
    rfl
  have h₃ : dist (productLift v s) (productLift v t) = |s-t| := by
    rw [h₂, resetFrame_normal_dist, abs_sub_comm]
  exact (dist_triangle (productLift u s) (productLift v s) (productLift v t)).trans_eq
    (by rw [h₁,h₃])

private theorem productLift_ball {U : Set (Ambient n)} {u : Ambient n} {r t : ℝ}
    (hu : ball u r ⊆ U) : ball (productLift u t) r ⊆ dropLast ⁻¹' U := by
  intro z hz
  apply hu
  change dist (dropLast z) u < r
  have h := dropLast_dist_le z (productLift u t)
  rw [productLift_drop] at h
  exact h.trans_lt hz

private theorem height_distance (x y : Ambient (n+1)) :
    |x (Fin.last n)-y (Fin.last n)| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y (Fin.last n)

/-- A uniformly connected unbounded phase has uniform curves in its product
with a free line. When the endpoint gap is mainly transverse, a detour in
the base supplies clearance proportional to that gap. -/
theorem uniformPhaseCurves_basal_product_of_unbounded {U : Set (Ambient n)} {K : ℝ}
    (hK : 1 ≤ K) (hU : UniformPhaseCurves U K)
    (hunbounded : ∀ (p : Ambient n) (R : ℝ), ∃ y ∈ U, R ≤ dist p y) :
    UniformPhaseCurves (dropLast ⁻¹' U) (8*K^3) := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => x, rfl, rfl, ?_, ?_⟩ <;> simp
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hk : 0 < K := by linarith
  let u := dropLast x
  let w := dropLast y
  have huw : dist u w ≤ r := dropLast_dist_le x y
  obtain ⟨v, hdist, hv⟩ := uniformCurve_anchor hU hK hunbounded u hx hr
  have hvU := hv (mem_ball_self (div_pos hr hk))
  have huLo : r ≤ dist u v := by
    rw [hdist]
    nlinarith
  have hwLo : r ≤ dist w v := by
    linarith [dist_triangle u w v, show r ≤ K*r by nlinarith]
  have hwHi : dist w v ≤ (2*K+1)*r := by
    linarith [dist_triangle w u v, dist_comm w u]
  obtain ⟨p,hp0,hp1,hpL,hpB⟩ := hU u hx v hvU
  obtain ⟨q,hq0,hq1,hqL,hqB⟩ := hU w hy v hvU
  let f (t : ℝ) := if t ≤ 1/2 then p (2*t) else q (2*(1-t))
  let level (t : ℝ) := x (Fin.last n)+t*(y (Fin.last n)-x (Fin.last n))
  let P (t : ℝ) := productLift (f t) (level t)
  have hleft (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : f t = p (2*t) := ite_eq_left ht.2
  have hright (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) : f t = q (2*(1-t)) := by
    by_cases he : t = 1/2
    · subst t
      dsimp only [f]
      rw [ite_eq_left le_rfl, show (2:ℝ)*(1/2) = 1 by norm_num,
        show (2:ℝ)*(1-1/2) = 1 by norm_num, hp1, hq1]
    · exact ite_eq_right (not_le_of_gt (lt_of_le_of_ne ht.1 (Ne.symm he)))
  have hpSpeed : 2*(K*dist u v) ≤ 6*K^2*r := by
    rw [hdist]
    nlinarith [mul_nonneg (sq_nonneg K) hr.le]
  have hqSpeed : 2*(K*dist w v) ≤ 6*K^2*r := by
    nlinarith [mul_le_mul_of_nonneg_left hwHi hk.le,
      mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) hr.le]
  have hfs : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (f s) (f t) ≤ (6*K^2*r)*|s-t| := by
    refine product_join_speed (a := (1/2:ℝ)) (L := 6*K^2*r) ?_ ?_ hleft hright
    · intro s hs t ht
      have hs' : 2*s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h := hpL (2*s) hs' (2*t) ht'
      rw [show 2*s-2*t = 2*(s-t) by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hpSpeed (abs_nonneg (s-t))])
    · intro s hs t ht
      have hs' : 2*(1-s) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have ht' : 2*(1-t) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h := hqL _ hs' _ ht'
      rw [show 2*(1-s)-2*(1-t) = 2*(t-s) by ring,
        abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_sub_comm t s] at h
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hqSpeed (abs_nonneg (s-t))])
  have hP0 : P 0 = x := by
    dsimp [P,level]
    rw [hleft 0 ⟨le_rfl,by norm_num⟩]
    simp [hp0,u]
  have hP1 : P 1 = y := by
    dsimp [P,level]
    rw [hright 1 ⟨by norm_num,le_rfl⟩]
    simp [hq0,w]
  have hK₂ : 1 ≤ K^2 := by nlinarith
  have hK₃ : K^2 ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg K)]
  refine ⟨P,hP0,hP1,?_,?_⟩
  · intro s hs t ht
    have hlevel : |level s-level t| ≤ r*|s-t| := by
      rw [show level s-level t = (y (Fin.last n)-x (Fin.last n))*(s-t) by dsimp [level]; ring,
        abs_mul, abs_sub_comm (y (Fin.last n)) (x (Fin.last n))]
      exact mul_le_mul_of_nonneg_right (height_distance x y) (abs_nonneg _)
    calc
      _ ≤ dist (f s) (f t) + |level s-level t| := productLift_dist_le ..
      _ ≤ (6*K^2*r)*|s-t| + r*|s-t| := add_le_add (hfs s hs t ht) hlevel
      _ ≤ _ := by
        change _ ≤ 8*K^3*r*|s-t|
        have hcoeff : 6*K^2+1 ≤ 8*K^3 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hr.le (abs_nonneg (s-t)))]
  · intro t ht
    have hsize : r/(8*K^3) ≤ r/(2*K^3) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith [pow_nonneg hk.le 3])
    have hmin : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
    apply productLift_ball
    rw [mul_div_assoc]
    by_cases ht' : t ≤ 1/2
    · rw [hleft t ⟨ht.1,ht'⟩]
      have hmem : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hrad : min t (1-t) ≤ 2*t :=
        (min_le_left _ _).trans (by linarith [ht.1])
      exact (ball_subset_ball ((mul_le_mul_of_nonneg_left hsize hmin).trans
        (mul_le_mul_of_nonneg_right hrad (div_nonneg hr.le (by positivity))))).trans
        (product_bridge_clearance hK hr huLo hv hp1 hpL hpB hmem)
    · rw [hright t ⟨(lt_of_not_ge ht').le,ht.2⟩]
      have hmem : 2*(1-t) ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith [ht.2], by linarith [lt_of_not_ge ht']⟩
      have hrad : min t (1-t) ≤ 2*(1-t) :=
        (min_le_right _ _).trans (by linarith [ht.2])
      exact (ball_subset_ball ((mul_le_mul_of_nonneg_left hsize hmin).trans
        (mul_le_mul_of_nonneg_right hrad (div_nonneg hr.le (by positivity))))).trans
        (product_bridge_clearance hK hr hwLo hv hq1 hqL hqB hmem)

/-- Both unbounded phases lift to a two-sided uniform model for their
free transverse product. The corkscrew lift uses the same height. -/
theorem UniformPhaseModel.basal_product_of_unbounded {U : Set (Ambient n)} {K : ℝ}
    (hU : UniformPhaseModel U K) (hK : 1 ≤ K)
    (hFluid : ∀ (p : Ambient n) (R : ℝ), ∃ y ∈ U, R ≤ dist p y)
    (hExt : ∀ (p : Ambient n) (R : ℝ), ∃ y ∈ (closure U)ᶜ, R ≤ dist p y) :
    UniformPhaseModel (dropLast ⁻¹' U) (8*K^3) := by
  refine ⟨hU.isOpen.preimage (continuous_dropLast n),
    uniformPhaseCurves_basal_product_of_unbounded hK hU.fluid hFluid, ?_, ?_⟩
  · rw [closure_basal_product, ← preimage_compl]
    exact uniformPhaseCurves_basal_product_of_unbounded hK hU.exterior hExt
  · have hk : 0 < K := by linarith
    have ha : 1/K ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hK
    have hc := twoSidedPhaseBalls_basal_product hU.isOpen (one_div_pos.mpr hk) ha hU.corkscrews
    intro z hz r hr
    obtain ⟨x,y,hx,hy⟩ := hc z hz r hr
    have hkk : 2*K ≤ 8*K^3 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K^2 by nlinarith) hk.le]
    have hv : 1/(8*K^3) ≤ (1/K)/2 := by
      rw [div_div, mul_comm K 2]
      exact one_div_le_one_div_of_le (by positivity) hkk
    have hle := mul_le_mul_of_nonneg_right hv hr.le
    exact ⟨x,y,(ball_subset_ball hle).trans hx,(ball_subset_ball hle).trans hy⟩

end Product

section FixedAndSwept

variable {n : ℕ} {ι : Type*} {a C : ℝ}

private theorem unbounded_upper_of_inclusion {U : Set (Ambient (n+1))}
    (hU : upperHalfSpace n ⊆ U) (p : Ambient (n+1)) (R : ℝ) :
    ∃ y ∈ U, R ≤ dist p y := by
  let d := max 0 R + |p (Fin.last n)| + 1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let y := down p (-d)
  refine ⟨y,hU ?_,?_⟩
  · change 0 < down p (-d) (Fin.last n)
    rw [down_last]
    dsimp [d]
    linarith [neg_abs_le (p (Fin.last n)), le_max_left (0:ℝ) R]
  · change R ≤ dist p (down p (-d))
    rw [dist_comm, resetFrame_normal_dist, abs_neg, abs_of_nonneg hd]
    dsimp [d]
    linarith [le_max_right (0:ℝ) R, abs_nonneg (p (Fin.last n))]

private theorem unbounded_exterior_of_floor {U : Set (Ambient (n+1))} {floor : ℝ}
    (hFloor : ∀ y ∈ U, floor ≤ y (Fin.last n)) (p : Ambient (n+1)) (R : ℝ) :
    ∃ y ∈ (closure U)ᶜ, R ≤ dist p y := by
  have hClosed : IsClosed {y : Ambient (n+1) | floor ≤ y (Fin.last n)} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
  let d := max 0 R + |p (Fin.last n)| + |floor| + 1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let y := down p d
  refine ⟨y,?_,?_⟩
  · intro hy
    have hs : U ⊆ {z : Ambient (n+1) | floor ≤ z (Fin.last n)} := fun z hz => hFloor z hz
    have h : floor ≤ y (Fin.last n) := closure_minimal hs hClosed hy
    change floor ≤ down p d (Fin.last n) at h
    rw [down_last] at h
    dsimp [d] at h
    linarith [le_abs_self (p (Fin.last n)), neg_abs_le floor, le_max_left (0:ℝ) R]
  · change R ≤ dist p (down p d)
    rw [dist_comm, down_dist _ _ hd]
    dsimp [d]
    linarith [le_max_right (0:ℝ) R, abs_nonneg (p (Fin.last n)), abs_nonneg floor]

/-- An upward domain with a finite floor has the two unbounded phases
needed for the free-line product model. -/
theorem UniformPhaseModel.basal_product_of_outward {U : Set (Ambient (n+1))} {K floor : ℝ}
    (hU : UniformPhaseModel U K) (hK : 1 ≤ K) (hUpper : upperHalfSpace n ⊆ U)
    (hFloor : ∀ y ∈ U, floor ≤ y (Fin.last n)) :
    UniformPhaseModel (dropLast ⁻¹' U) (8*K^3) :=
  hU.basal_product_of_unbounded hK (unbounded_upper_of_inclusion hUpper)
    (unbounded_exterior_of_floor hFloor)

private theorem frozen_physicalSlice_floor (F : FrozenCapArray n ι a C) (t : ℝ)
    {x : Ambient (n+1)}
    (hx : x ∈ physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) t) : -F.radius ≤ x (Fin.last n) := by
  have hy : productLift x t ∈ F.domain := by
    change dropLast (productLift x t) ∈ physicalCapSlice (upperHalfSpace n) F.centers
      F.prototypes (capAmplitude F.lo F.hi F.width) (productLift x t (Fin.last (n+1)))
    simpa only [productLift_drop, productLift_last] using hx
  have h := F.lower_coordinate _ hy
  simpa [productLift] using h

/-- Each physical straight slice is a full uniform model, at the same
constant for inactive tips, ramps and middle sections. -/
theorem FrozenCapArray.uniform_straightSlices_of_prototypes (F : FrozenCapArray n ι a C)
    (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K) (t : ℝ) :
    UniformPhaseModel (F.straightSlice t) (8*(80*K^2)^3) := by
  have h := F.uniform_physicalSlices_of_prototypes hQ hK hModel t
  exact h.basal_product_of_outward (by nlinarith) (fun _ h => Or.inl h)
    (fun _ hx => frozen_physicalSlice_floor F t hx)

private theorem continuous_productLift_height (t : ℝ) :
    Continuous (fun u : Ambient n => productLift u t) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Ambient n => t))
  · simpa only [Fin.snoc_castSucc] using PiLp.continuous_apply 2 _ j

private theorem swept_isPathConnected_of_slice_models (F : FrozenCapArray n ι a C)
    {K : ℝ} (hK : 0 < K)
    (hModel : ∀ t, UniformPhaseModel (physicalCapSlice (upperHalfSpace n) F.centers
      F.prototypes (capAmplitude F.lo F.hi F.width) t) K) : IsPathConnected F.domain := by
  let u : Ambient (n+1) := WithLp.toLp 2 (fun _ => (1:ℝ))
  let H : Set (Ambient ((n+1)+1)) := {x | 0 < x (Fin.last n).castSucc}
  have hu : u ∈ upperHalfSpace n := by change (0:ℝ) < 1; norm_num
  have hH : H ⊆ F.domain := fun _ hx => Or.inl hx
  have hmain (t : ℝ) : productLift u t ∈ H := by
    change 0 < (productLift u t) (Fin.last n).castSucc
    simpa [productLift] using (show 0 < u (Fin.last n) from hu)
  have hconv : Convex ℝ H :=
    convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n).castSucc).toLinearMap.isLinear 0
  have hpH := hconv.isPathConnected ⟨productLift u 0, hmain 0⟩
  have hline (x : Ambient ((n+1)+1)) (hx : x ∈ F.domain) :
      JoinedIn F.domain x (productLift u (x (Fin.last (n+1)))) := by
    let t := x (Fin.last (n+1))
    let S := physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) t
    have hxS : dropLast x ∈ S := hx
    have huS : u ∈ S := Or.inl hu
    have hj := uniformCurves_joinedIn (hModel t).fluid hK hxS huS
    have hp := hj.map (continuous_productLift_height t).continuousOn
    have hs : (fun u : Ambient (n+1) => productLift u t) '' S ⊆ F.domain := by
      rintro _ ⟨v,hv,rfl⟩
      change dropLast (productLift v t) ∈ physicalCapSlice (upperHalfSpace n) F.centers
        F.prototypes (capAmplitude F.lo F.hi F.width) (productLift v t (Fin.last (n+1)))
      simpa only [productLift_drop,productLift_last] using hv
    have h := hp.mono hs
    simpa only [t, productLift_self] using h
  refine ⟨productLift u 0, hH (hmain 0), ?_⟩
  intro x hx
  exact ((hpH.joinedIn _ (hmain 0) _ (hmain _)).mono hH).trans (hline x hx).symm

/-- The actual swept domain is path connected because each slice joins
the common open upper phase within its own transverse level. -/
theorem FrozenCapArray.isPathConnected_of_uniform_prototypes (F : FrozenCapArray n ι a C)
    (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K) :
    IsPathConnected F.domain :=
  swept_isPathConnected_of_slice_models F (by positivity : 0 < 80*K^2)
    (F.uniform_physicalSlices_of_prototypes hQ hK hModel)

end FixedAndSwept


section IsometricModels

variable {E : Type*} [NormedAddCommGroup E]

private theorem isometry_preimage_eq_symm_image (e : E ≃ᵢ E) (U : Set E) :
    e ⁻¹' U = e.symm '' U := by
  ext x
  constructor
  · intro hx
    exact ⟨e x,hx,e.symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change e (e.symm y) ∈ U
    rwa [e.apply_symm_apply]

private theorem isometry_preimage_phaseNearOn (e : E ≃ᵢ E) {U V : Set E} {z : E}
    {r ε : ℝ} (h : phaseNearOn U V (ball (e z) r) ε) :
    phaseNearOn (e ⁻¹' U) (e ⁻¹' V) (ball z r) ε := by
  intro u hu hU
  have hu' : e u ∈ ball (e z) r := by
    change dist (e u) (e z) < r
    rwa [e.dist_eq]
  obtain ⟨v,hv,hd⟩ := h (e u) hu' hU
  refine ⟨e.symm v, ?_, ?_⟩
  · change e (e.symm v) ∈ V
    rwa [e.apply_symm_apply]
  · rw [← e.dist_eq u (e.symm v), e.apply_symm_apply]
    exact hd

/-- An isometry preserves both directions of bilateral closed-phase
comparison, including the comparison ball and its error. -/
theorem BilateralPhaseComparison.isometry_preimage (e : E ≃ᵢ E)
    {U V : Set E} {z : E} {r ε : ℝ}
    (h : BilateralPhaseComparison U V (ball (e z) r) ε) :
    BilateralPhaseComparison (e ⁻¹' U) (e ⁻¹' V) (ball z r) ε := by
  have hc (A : Set E) : closure (e ⁻¹' A) = e ⁻¹' closure A :=
    (e.toHomeomorph.preimage_closure A).symm
  refine ⟨?_,?_,?_,?_⟩
  · rw [hc U, hc V]
    exact isometry_preimage_phaseNearOn e h.fluid
  · rw [hc U, hc V]
    exact isometry_preimage_phaseNearOn e h.fluid_rev
  · exact isometry_preimage_phaseNearOn e h.solid
  · exact isometry_preimage_phaseNearOn e h.solid_rev

theorem BilateralPhaseComparison.mono_error {U V B : Set E} {ε δ : ℝ}
    (h : BilateralPhaseComparison U V B ε) (hεδ : ε ≤ δ) :
    BilateralPhaseComparison U V B δ := by
  have widen {A B' : Set E} (hh : phaseNearOn A B' B ε) : phaseNearOn A B' B δ := by
    intro x hx hxA
    obtain ⟨y,hy,hd⟩ := hh x hx hxA
    exact ⟨y,hy,hd.trans hεδ⟩
  exact ⟨widen h.fluid,widen h.fluid_rev,widen h.solid,widen h.solid_rev⟩

theorem UniformPhaseModel.isometry_preimage (e : E ≃ᵢ E) {U : Set E} {K : ℝ}
    (h : UniformPhaseModel U K) : UniformPhaseModel (e ⁻¹' U) K := by
  rw [isometry_preimage_eq_symm_image]
  exact h.similarity_image (e := e.symm.toHomeomorph) (a := 1) (by norm_num)
    (fun x y => by rw [one_mul]; exact e.symm.dist_eq x y)

private theorem model_similarity_compl (e : E ≃ₜ E) (U : Set E) :
    e '' Uᶜ = (e '' U)ᶜ := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact hu (e.injective he ▸ hv)
  · intro hx
    exact ⟨e.symm x,fun hu => hx ⟨e.symm x,hu,e.apply_symm_apply x⟩,e.apply_symm_apply x⟩

/-- A positive similarity transports an entire local-model family without
loss in its relative error or model constant. This applies to tilted,
scaled frozen domains in their physical reset frames. -/
theorem localUniformModels_similarity_image {D : Set E} {K σ a : ℝ}
    (e : E ≃ₜ E) (ha : 0 < a) (hd : ∀ x y, dist (e x) (e y) = a*dist x y)
    (hModels : ∀ z r, 0 < r → ∃ V : Set E, UniformPhaseModel V K ∧
      BilateralPhaseComparison D V (ball z r) (σ*r)) :
    ∀ z r, 0 < r → ∃ V : Set E, UniformPhaseModel V K ∧
      BilateralPhaseComparison (e '' D) V (ball z r) (σ*r) := by
  intro z r hr
  let z₀ := e.symm z
  let t := r/a
  have hz : e z₀ = z := e.apply_symm_apply z
  have ht : 0 < t := div_pos hr ha
  have hscale : a*t = r := by dsimp [t]; field_simp
  obtain ⟨V,hV,h⟩ := hModels z₀ t ht
  have lift {U W : Set E} (hNear : phaseNearOn U W (ball z₀ t) (σ*t)) :
      phaseNearOn (e '' U) (e '' W) (ball z r) (σ*r) := by
    rintro _ hx ⟨u,hu,rfl⟩
    have hx' : dist (e u) z < r := hx
    rw [← hz, hd, ← hscale] at hx'
    have hu' : u ∈ ball z₀ t := lt_of_mul_lt_mul_left hx' ha.le
    obtain ⟨v,hv,hδ⟩ := hNear u hu' hu
    refine ⟨e v, ⟨v,hv,rfl⟩,?_⟩
    rw [hd, ← hscale]
    nlinarith [mul_le_mul_of_nonneg_left hδ ha.le]
  refine ⟨e '' V,hV.similarity_image ha hd, ?_,?_,?_,?_⟩
  · rw [← e.image_closure, ← e.image_closure]
    exact lift h.fluid
  · rw [← e.image_closure, ← e.image_closure]
    exact lift h.fluid_rev
  · rw [← model_similarity_compl, ← model_similarity_compl]
    exact lift h.solid
  · rw [← model_similarity_compl, ← model_similarity_compl]
    exact lift h.solid_rev

end IsometricModels

section PlanarCoordinates

variable {n : ℕ} {ι : Type*} {a C : ℝ}

private theorem capVerticalSwap_dist_eq (x y : Ambient ((n+1)+1)) :
    dist (capVerticalSwap n x) (capVerticalSwap n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _ _
    (fun _ => rfl)

private def capVerticalSwapIso (n : ℕ) : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1) where
  toFun := capVerticalSwap n
  invFun := capVerticalSwap n
  left_inv := capVerticalSwap_involutive n
  right_inv := capVerticalSwap_involutive n
  isometry_toFun := Isometry.of_dist_eq capVerticalSwap_dist_eq

private theorem capVerticalSwap_oldHeight (z : Ambient ((n+1)+1)) :
    capVerticalSwap n z (Fin.last n).castSucc = planarHeight z := by
  change z (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) =
    z (Fin.last (n+1))
  rw [Equiv.swap_apply_right]

/-- The swapped swept cap admits a straight uniform model on a ball
about any center, including a center outside the swept boundary. -/
theorem FrozenCapArray.rotated_localModels_of_uniform_prototypes (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K)
    (z : Ambient ((n+1)+1)) (r : ℝ) :
    ∃ V : Set (Ambient ((n+1)+1)), UniformPhaseModel V (8*(80*K^2)^3) ∧
      BilateralPhaseComparison (capVerticalSwap n ⁻¹' F.domain) V (ball z r)
        ((4*F.radius/F.width)*r) := by
  let e := capVerticalSwapIso n
  let V := F.straightSlice (e z (Fin.last (n+1)))
  have hV : UniformPhaseModel V (8*(80*K^2)^3) :=
    F.uniform_straightSlices_of_prototypes hQ hK hModel _
  exact ⟨e ⁻¹' V,hV.isometry_preimage e,(F.bilateral_straightSlice hR hQ (e z) r).isometry_preimage e⟩

/-- A positive physical placement of a frozen sweep preserves its
straight-slice model constant and its radius-to-width error. -/
theorem FrozenCapArray.placed_localModels_of_uniform_prototypes (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i)) {K s : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K)
    (e : Ambient ((n+1)+1) ≃ₜ Ambient ((n+1)+1)) (hs : 0 < s)
    (hd : ∀ x y, dist (e x) (e y) = s*dist x y) :
    ∀ z r, 0 < r → ∃ V : Set (Ambient ((n+1)+1)), UniformPhaseModel V (8*(80*K^2)^3) ∧
      BilateralPhaseComparison (e '' (capVerticalSwap n ⁻¹' F.domain)) V (ball z r)
        ((4*F.radius/F.width)*r) :=
  localUniformModels_similarity_image e hs hd
    (fun z r _ => F.rotated_localModels_of_uniform_prototypes hR hQ hK hModel z r)

/-- The actual swept cap has the outward bilateral model certificate
in the last-vertical coordinates of planar return windows. The model on
each comparison ball is the straight product through its center. -/
theorem FrozenCapArray.outwardPhaseModels_of_uniform_prototypes (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i)) {K M ε : ℝ} (hK : 3 ≤ K)
    (hwide : (4*F.radius/F.width)*M ≤ ε)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K) :
    OutwardPhaseModels (n+1) (8*(80*K^2)^3) M ε (capVerticalSwap n ⁻¹' F.domain) := by
  let e := capVerticalSwapIso n
  have hpre : capVerticalSwap n ⁻¹' F.domain = e ⁻¹' F.domain := rfl
  rw [hpre]
  refine ⟨?_,?_,?_,?_⟩
  · rw [isometry_preimage_eq_symm_image]
    exact (F.isPathConnected_of_uniform_prototypes hQ hK hModel).isConnected.image _
      e.symm.continuous.continuousOn
  · intro x hx
    change capVerticalSwap n x ∈ F.domain
    apply Or.inl
    change 0 < capVerticalSwap n x (Fin.last n).castSucc
    rwa [capVerticalSwap_oldHeight]
  · refine ⟨-F.radius,?_⟩
    intro x hx
    have h := F.lower_coordinate (capVerticalSwap n x) hx
    rwa [capVerticalSwap_oldHeight] at h
  · intro z _ r hr
    obtain ⟨V,hV,h⟩ := F.rotated_localModels_of_uniform_prototypes hR hQ hK hModel z (M*r)
    refine ⟨V,hV,h.mono_error ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hwide hr.le


/-- The exact free transverse product gives a last-vertical outward
certificate without any comparison error. -/
theorem outwardPhaseModels_planarProductDomain {U : Set (Ambient (n+1))}
    {K floor M ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hU : UniformPhaseModel U K)
    (hUpper : upperHalfSpace n ⊆ U) (hFloor : ∀ z ∈ U, floor ≤ z (Fin.last n)) :
    OutwardPhaseModels (n+1) (8*K^3) M ε (planarProductDomain U) := by
  let e := capVerticalSwapIso n
  let V : Set (Ambient ((n+1)+1)) := e ⁻¹' (dropLast ⁻¹' U)
  have hprod : UniformPhaseModel V (8*K^3) :=
    (hU.basal_product_of_outward hK hUpper hFloor).isometry_preimage e
  have hK₀ : 0 < 8*K^3 := by positivity
  let x₀ : Ambient ((n+1)+1) := WithLp.toLp 2 (fun _ => (1:ℝ))
  have hx₀ : x₀ ∈ V := hUpper (by change (0:ℝ) < 1; norm_num)
  have hConn : IsPathConnected V :=
    ⟨x₀,hx₀,fun _ hx => uniformCurves_joinedIn hprod.fluid hK₀ hx₀ hx⟩
  refine ⟨hConn.isConnected,?_,⟨floor,?_⟩,?_⟩
  · intro x hx
    apply hUpper
    change 0 < capVerticalSwap n x (Fin.last n).castSucc
    rwa [capVerticalSwap_oldHeight]
  · intro x hx
    have h := hFloor (dropLast (capVerticalSwap n x)) hx
    change floor ≤ capVerticalSwap n x (Fin.last n).castSucc at h
    rwa [capVerticalSwap_oldHeight] at h
  · intro z _ r hr
    have href (S : Set (Ambient ((n+1)+1))) : phaseNearOn S S (ball z (M*r)) (ε*r) :=
      fun x _ hx => ⟨x,hx,by rw [dist_self]; positivity⟩
    exact ⟨V,hprod,href (closure V),href (closure V),href Vᶜ,href Vᶜ⟩

end PlanarCoordinates


section NestedComparison

variable {E : Type*} [NormedAddCommGroup E]

/-- Both comparisons can be chained on the smaller ball because either
companion still lies in the common larger testing ball. -/
theorem BilateralPhaseComparison.trans_on_half_ball {D F V : Set E} {z : E}
    {r δ ε : ℝ} (hr : 0 < r) (hδ : δ ≤ r) (hε : ε ≤ r)
    (hDF : BilateralPhaseComparison D F (ball z (2*r)) δ)
    (hFV : BilateralPhaseComparison F V (ball z (2*r)) ε) :
    BilateralPhaseComparison D V (ball z r) (δ+ε) := by
  have near_trans {A B C : Set E} {a b : ℝ} (ha : a ≤ r)
      (h₁ : phaseNearOn A B (ball z (2*r)) a) (h₂ : phaseNearOn B C (ball z (2*r)) b) :
      phaseNearOn A C (ball z r) (a+b) := by
    intro x hx hxA
    have hx' : dist x z < r := hx
    have hx'' : x ∈ ball z (2*r) := hx'.trans (by linarith)
    obtain ⟨y,hy,hd⟩ := h₁ x hx'' hxA
    have hy' : y ∈ ball z (2*r) := by
      change dist y z < 2*r
      linarith [dist_triangle y x z, dist_comm y x]
    obtain ⟨w,hw,hwy⟩ := h₂ y hy' hy
    exact ⟨w, hw, (dist_triangle x y w).trans (add_le_add hd hwy)⟩
  exact ⟨near_trans hδ hDF.fluid hFV.fluid,
    by simpa only [add_comm ε δ] using near_trans hε hFV.fluid_rev hDF.fluid_rev,
    near_trans hδ hDF.solid hFV.solid,
    by simpa only [add_comm ε δ] using near_trans hε hFV.solid_rev hDF.solid_rev⟩

variable {n : ℕ} {ι : Type*}

/-- In a nested chart hierarchy, the deepest clipped comparison can use
a frozen domain that itself admits local uniform models. Both errors are
budgeted on the doubled testing ball before taking companions. -/
theorem reset_local_models_of_nested_thin_charts_and_frozen_models
    {D : Set (Ambient (n+1))}
    (support frozen : List ι → Set (Ambient (n+1))) (hroot : support [] = univ)
    {B q b η K M ε σ : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hη : 0 < η) (hηb : 2*η < b) (hM : 0 < M)
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1) (hFrozenSmall : 2*σ ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η)+σ)*(2*M) ≤ ε)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ support w, ∀ y ∈ support w, dist x y ≤ B*q^w.length)
    (hmodels : ∀ w z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (frozen w) V (ball z r) (σ*r))
    (hne : ∀ w, (frozen w).Nonempty)
    (hout : ∀ w x, x ∈ support w → x ∈ frozen w → x ∈ D)
    (hcover : ∀ w x, x ∈ support w → x ∈ D → x ∉ frozen w → ∃ i, x ∈ support (w ++ [i]))
    (hchart : ∀ w i, ThinOutwardResetChart (frozen w) D (support (w ++ [i])) b η) :
    ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r) := by
  intro z _ r hr
  let R := M*r
  let τ := 4*η*(1+b)/(b-η)
  have hR : 0 < R := mul_pos hM hr
  have h₂R : 0 < 2*R := by positivity
  obtain ⟨w, hw, hdeep⟩ := exists_deepest_reset_support support hroot hB hq hq₁ hdiam z h₂R
  have hclip (i : ι) : ¬ ball z (2*R) ⊆ support (w ++ [i]) := by
    intro h
    have hh := hdeep _ h
    simp at hh
  have hDF := bilateralPhaseComparison_of_clipped_reset_charts (hne w)
    (fun i => support (w ++ [i])) hη hηb (hchart w) h₂R
    (fun x hx => hout w x (hw hx)) (fun x hx => hcover w x (hw hx)) hclip
  obtain ⟨V,hV,hFV⟩ := hmodels w z (2*R) h₂R
  have hδ : τ*(2*R) ≤ R := by
    have h := mul_le_mul_of_nonneg_right hResetSmall hR.le
    change 2*τ*R ≤ 1*R at h
    linarith
  have hε : σ*(2*R) ≤ R := by
    linarith [mul_le_mul_of_nonneg_right hFrozenSmall hR.le]
  have h := hDF.trans_on_half_ball hR hδ hε hFV
  refine ⟨V,hV,h.mono_error ?_⟩
  calc
    _ = (τ+σ)*(2*M)*r := by dsimp [R]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hr.le

end NestedComparison


section OutwardCompletion

variable {n : ℕ}

private theorem VariableClearedBallChain.joinedIn {U : Set (Ambient (n+1))}
    {x y : Ambient (n+1)} {N : ℕ} (h : VariableClearedBallChain U x y N) (hx : x ∈ U) :
    JoinedIn U x y := by
  obtain ⟨centers,radii,h0,hN,hs⟩ := h
  have hlink (i : ℕ) (hi : i < N) : JoinedIn U (centers i) (centers (i+1)) := by
    obtain ⟨hpos,hd,hiU,_⟩ := hs i hi
    have hstart : centers i ∈ ball (centers i) (4*radii i) := mem_ball_self (by positivity)
    have hend : centers (i+1) ∈ ball (centers i) (4*radii i) := by
      change dist (centers (i+1)) (centers i) < 4*radii i
      rw [dist_comm]
      exact hd.trans_lt (by linarith)
    exact (((convex_ball (centers i) (4*radii i)).isPathConnected ⟨centers i,hstart⟩).joinedIn
      _ hstart _ hend).mono hiU
  have hInd (i : ℕ) : i ≤ N → JoinedIn U x (centers i) := by
    induction i with
    | zero =>
      intro _
      rw [h0]
      exact JoinedIn.refl hx
    | succ i ih =>
      intro hi
      have hil : i < N := by omega
      exact (ih hil.le).trans (hlink i hil)
  rw [← hN]
  exact hInd N le_rfl

/-- The small-error bilateral test supplies connectivity for an open
outward domain with a floor. This completes the outward certificate for
nested sweeps without a separate path connectedness premise. -/
theorem outwardPhaseModels_of_localModels {D : Set (Ambient (n+1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hFloor : ∃ floor : ℝ, ∀ z ∈ D, floor ≤ planarHeight z)
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hcmp : ∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r)) :
    OutwardPhaseModels n K M ε D := by
  let x₀ : Ambient (n+1) := WithLp.toLp 2 (fun _ => (1:ℝ))
  have hx₀ : x₀ ∈ D := hUpper (by change (0:ℝ) < 1; norm_num)
  obtain ⟨floor,hfloor⟩ := hFloor
  obtain ⟨p,hp,_⟩ := unbounded_exterior_of_floor (U := D) hfloor x₀ 1
  have hi : D.Nonempty := ⟨x₀,hx₀⟩
  have ho : (closure D)ᶜ.Nonempty := ⟨p,hp⟩
  obtain ⟨_,hchains⟩ := two_sided_phase_geometry_of_local_models hD hi ho hK hM hε hεK hcmp
  have hConn : IsPathConnected D := by
    refine ⟨x₀,hx₀,?_⟩
    intro x hx
    obtain ⟨s,hs,hsB⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
    obtain ⟨t,ht,htB⟩ := Metric.isOpen_iff.mp hD x hx
    let r := min s t
    have hr : 0 < r := lt_min hs ht
    let A := max 1 (dist x₀ x/r)
    have hA : 1 ≤ A := le_max_left _ _
    have hdist : dist x₀ x ≤ A*r := (div_le_iff₀ hr).mp (le_max_right _ _)
    obtain ⟨N,hN⟩ := hchains A hA
    obtain ⟨m,_,hchain⟩ := (hN r hr x₀ x hdist).1
      ((ball_subset_ball (min_le_left _ _)).trans hsB)
      ((ball_subset_ball (min_le_right _ _)).trans htB)
    exact VariableClearedBallChain.joinedIn hchain hx₀
  exact ⟨hConn.isConnected,hUpper,⟨floor,hfloor⟩,hcmp⟩

end OutwardCompletion

end ABG5
