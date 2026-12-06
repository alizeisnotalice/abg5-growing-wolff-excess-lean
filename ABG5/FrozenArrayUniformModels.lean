module

public import ABG5.VariablePhaseComparison
public import ABG5.PhysicalResetCharts

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology NNReal

section CurveAssembly

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def sliceJoin (p q : ℝ → E) (t : ℝ) : E :=
  if t ≤ 1/2 then p (2*t) else q (2*t-1)

omit [NormedAddCommGroup E] in
private theorem sliceJoin_start (p q : ℝ → E) : sliceJoin p q 0 = p 0 := by
  unfold sliceJoin
  rw [ite_eq_left (by norm_num : (0:ℝ) ≤ 1/2), mul_zero]

omit [NormedAddCommGroup E] in
private theorem sliceJoin_end (p q : ℝ → E) : sliceJoin p q 1 = q 1 := by
  unfold sliceJoin
  rw [ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 1/2)]
  norm_num

private theorem sliceJoin_speed {p q : ℝ → E} {L : ℝ} (hj : p 1 = q 0)
    (hp : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ L*|s-t|)
    (hq : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (q s) (q t) ≤ L*|s-t|) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (sliceJoin p q s) (sliceJoin p q t) ≤ 2*L*|s-t| := by
  have ordered (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
      dist (sliceJoin p q s) (sliceJoin p q t) ≤ 2*L*|s-t| := by
    have hb (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hu' : u ≤ 1/2) : 2*u ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [hu.1], by linarith⟩
    have ha (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hu' : ¬ u ≤ 1/2) :
        2*u-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [lt_of_not_ge hu'], by linarith [hu.2]⟩
    unfold sliceJoin
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    by_cases hs' : s ≤ 1/2
    · rw [ite_eq_left hs']
      by_cases ht' : t ≤ 1/2
      · rw [ite_eq_left ht']
        have h := hp (2*s) (hb s hs hs') (2*t) (hb t ht ht')
        rw [abs_of_nonpos (by linarith : 2*s-2*t ≤ 0)] at h
        linarith
      · rw [ite_eq_right ht']
        have h₁ := hp (2*s) (hb s hs hs') 1 ⟨zero_le_one,le_rfl⟩
        have h₂ := hq 0 ⟨le_rfl,zero_le_one⟩ (2*t-1) (ha t ht ht')
        rw [abs_of_nonpos (by linarith : 2*s-1 ≤ 0)] at h₁
        rw [abs_of_nonpos (by linarith [lt_of_not_ge ht'] : 0-(2*t-1) ≤ 0), ← hj] at h₂
        have htri := dist_triangle (p (2*s)) (p 1) (q (2*t-1))
        linarith
    · have ht' : ¬ t ≤ 1/2 := fun h => hs' (hst.trans h)
      rw [ite_eq_right hs', ite_eq_right ht']
      have h := hq (2*s-1) (ha s hs hs') (2*t-1) (ha t ht ht')
      rw [abs_of_nonpos (by linarith : (2*s-1)-(2*t-1) ≤ 0)] at h
      linarith
  intro s hs t ht
  rcases le_total s t with h | h
  · exact ordered s t hs ht h
  · simpa only [dist_comm (sliceJoin p q t), abs_sub_comm t s] using ordered t s ht hs h

private theorem slice_curve_speed_mono {p : ℝ → E} {L L' : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ L*|s-t|)
    (hL : L ≤ L') : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    dist (p s) (p t) ≤ L'*|s-t| :=
  fun s hs t ht => (h s hs t ht).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

private theorem bridge_curve_clearance {U : Set E} {x y : E} {p : ℝ → E} {K ρ : ℝ}
    (hK : 1 ≤ K) (hρ : 0 < ρ) (hy : ball y ρ ⊆ U) (h1 : p 1 = y)
    (hL : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ K*dist x y*|s-t|)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ball (p t) (min t (1-t)*dist x y/K) ⊆ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ball (p t) (t*(ρ/(2*K^2))) ⊆ U := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hk2 : 1 ≤ K^2 := by nlinarith
  have hsmall : ρ/(2*K^2) ≤ ρ/2 :=
    div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)
  by_cases hnear : K*dist x y*(1-t) ≤ ρ/2
  · have hd := hL t ht 1 ⟨zero_le_one, le_rfl⟩
    rw [h1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hd
    have hrad := (mul_le_of_le_one_left (div_nonneg hρ.le (by positivity)) ht.2).trans hsmall
    exact (ball_subset_ball' (show t*(ρ/(2*K^2))+dist (p t) y ≤ ρ by linarith)).trans hy
  · have haway : ρ/2 < K*dist x y*(1-t) := lt_of_not_ge hnear
    have hfar : ρ/2 < K*dist x y := haway.trans_le
      (mul_le_of_le_one_right (mul_nonneg hK0.le dist_nonneg) (by linarith [ht.1]))
    have hla : ρ/(2*K^2) ≤ dist x y/K := by
      rw [div_le_div_iff₀ (by positivity : 0 < 2*K^2) hK0]
      nlinarith [mul_le_mul_of_nonneg_left hfar.le hK0.le]
    have hlb : ρ/(2*K^2) ≤ (1-t)*dist x y/K := by
      rw [div_le_div_iff₀ (by positivity : 0 < 2*K^2) hK0]
      nlinarith [mul_le_mul_of_nonneg_left haway.le hK0.le]
    have htB := hB t ht
    rw [min_mul_of_nonneg _ _ (show 0 ≤ dist x y from dist_nonneg),
      ← min_div_div_right hK0.le] at htB
    refine (ball_subset_ball (le_min ?_ ?_)).trans htB
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hla ht.1
    · exact (mul_le_of_le_one_left (div_nonneg hρ.le (by positivity)) ht.2).trans hlb

private theorem sliceReverse_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1-t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem sliceReverse_speed {p : ℝ → E} {L : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ L*|s-t|) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p (1-s)) (p (1-t)) ≤ L*|s-t| := by
  intro s hs t ht
  have habs : |(1-s)-(1-t)| = |s-t| := by
    rw [show (1-s)-(1-t) = -(s-t) by ring, abs_neg]
  simpa only [habs] using h (1-s) (sliceReverse_mem hs) (1-t) (sliceReverse_mem ht)

private theorem central_curve_clearance {U : Set E} {x y : E} {p : ℝ → E} {K ρ : ℝ}
    (hK : 1 ≤ K) (hρ : 0 < ρ) (hx : ball x ρ ⊆ U) (hy : ball y ρ ⊆ U)
    (h0 : p 0 = x) (h1 : p 1 = y)
    (hL : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ K*dist x y*|s-t|)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ball (p t) (min t (1-t)*dist x y/K) ⊆ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ball (p t) (ρ/(4*K^2)) ⊆ U := by
  have h0' : p (1-(1:ℝ)) = x := by simpa using h0
  have hrevB (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ball (p (1-s)) (min s (1-s)*dist y x/K) ⊆ U := by
    simpa only [sub_sub_cancel, min_comm s (1-s), dist_comm y x] using
      hB (1-s) (sliceReverse_mem hs)
  have hrevL := sliceReverse_speed hL
  rw [dist_comm x y] at hrevL
  have hleft := bridge_curve_clearance hK hρ hx h0' hrevL hrevB (sliceReverse_mem ht)
  have hright := bridge_curve_clearance hK hρ hy h1 hL hB ht
  rw [sub_sub_cancel] at hleft
  rcases le_total (1/2:ℝ) t with h | h
  · refine (ball_subset_ball ?_).trans hright
    have hh := mul_le_mul_of_nonneg_right h (div_nonneg hρ.le (by positivity : 0 ≤ 2*K^2))
    convert hh using 1
    ring
  · refine (ball_subset_ball ?_).trans hleft
    have hh := mul_le_mul_of_nonneg_right (by linarith : (1/2:ℝ) ≤ 1-t)
      (div_nonneg hρ.le (by positivity : 0 ≤ 2*K^2))
    convert hh using 1
    ring

/-- Local phase curves glue across a common core when different labels
admit nearby core anchors with clearance comparable to the endpoint gap. -/
theorem uniformPhaseCurves_of_core_bridges {ι : Type*} {U V : Set E}
    (L : ι → Set E) (label : E → ι → Prop) {K : ℝ} (hK : 1 ≤ K)
    (hLocal : ∀ i, UniformPhaseCurves (L i) K) (hCore : UniformPhaseCurves V K)
    (hIncludes : ∀ i, V ⊆ L i ∧ L i ⊆ U)
    (hCover : ∀ x ∈ U, ∃ i, label x i ∧ x ∈ L i)
    (hBridge : ∀ x y i j, label x i → label y j → x ∈ L i → y ∈ L j → i ≠ j →
      ∃ u v, dist x u ≤ 2*dist x y ∧ dist y v ≤ 2*dist x y ∧
        ball u (dist x y/2) ⊆ V ∧ ball v (dist x y/2) ⊆ V) :
    UniformPhaseCurves U (20*K^2) := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => x, rfl, rfl, ?_, ?_⟩ <;> simp
  obtain ⟨i, hxi, hxL⟩ := hCover x hx
  obtain ⟨j, hyj, hyL⟩ := hCover y hy
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hk2 : K ≤ 20*K^2 := by nlinarith
  by_cases hij : i = j
  · subst j
    obtain ⟨p, hp0, hp1, hpL, hpB⟩ := hLocal i x hxL y hyL
    refine ⟨p,hp0,hp1,slice_curve_speed_mono hpL (mul_le_mul_of_nonneg_right hk2 dist_nonneg),?_⟩
    intro t ht
    have hh : 0 ≤ min t (1-t)*dist x y :=
      mul_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2)) dist_nonneg
    exact (ball_subset_ball (div_le_div_of_nonneg_left hh hK₀ hk2)).trans
      ((hpB t ht).trans (hIncludes i).2)
  obtain ⟨u,v,hxu,hyv,hu,hv⟩ := hBridge x y i j hxi hyj hxL hyL hij
  let d := dist x y
  let ρ := d/2
  let c := ρ/(4*K^2)
  have hd : 0 < d := dist_pos.mpr hxy
  have hρ : 0 < ρ := half_pos hd
  have hc : 0 ≤ c := div_nonneg hρ.le (by positivity)
  have huV := hu (mem_ball_self hρ)
  have hvV := hv (mem_ball_self hρ)
  obtain ⟨p,hp0,hp1,hpL,hpB⟩ := hLocal i x hxL u ((hIncludes i).1 huV)
  obtain ⟨q,hq0,hq1,hqL,hqB⟩ := hCore u huV v hvV
  obtain ⟨w,hw0,hw1,hwL,hwB⟩ := hLocal j y hyL v ((hIncludes j).1 hvV)
  let w' := fun t : ℝ => w (1-t)
  let l := sliceJoin p q
  have hw'0 : w' 0 = v := by simpa [w'] using hw1
  have hw'1 : w' 1 = y := by simpa [w'] using hw0
  have hl0 : l 0 = x := (sliceJoin_start p q).trans hp0
  have hl1 : l 1 = v := (sliceJoin_end p q).trans hq1
  have huv : dist u v ≤ 5*d := by
    linarith [dist_triangle u x v, dist_triangle x y v, dist_comm u x, dist_comm y v]
  let C := 5*K*d
  have hC₁ : K*dist x u ≤ C :=
    (mul_le_mul_of_nonneg_left hxu hK₀.le).trans (by dsimp [C]; nlinarith)
  have hC₂ : K*dist u v ≤ C := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left huv hK₀.le]
  have hC₃ : K*dist y v ≤ C :=
    (mul_le_mul_of_nonneg_left hyv hK₀.le).trans (by dsimp [C]; nlinarith)
  have hlL := sliceJoin_speed (hp1.trans hq0.symm)
    (slice_curve_speed_mono hpL hC₁) (slice_curve_speed_mono hqL hC₂)
  have hw'L := sliceReverse_speed (slice_curve_speed_mono hwL hC₃)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hK₀.le) hd.le
  have hspeed := sliceJoin_speed (hl1.trans hw'0.symm) hlL
    (slice_curve_speed_mono hw'L (by linarith : C ≤ 2*C))
  have hV : V ⊆ U := (hIncludes i).1.trans (hIncludes i).2
  have hlB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ball (l t) (t*c) ⊆ U := by
    dsimp only [l, sliceJoin]
    by_cases h : t ≤ 1/2
    · rw [ite_eq_left h]
      have htm : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hp' := bridge_curve_clearance hK hρ (hu.trans (hIncludes i).1) hp1 hpL hpB htm
      refine (ball_subset_ball ?_).trans (hp'.trans (hIncludes i).2)
      have he : ρ/(2*K^2) = 2*c := by dsimp [c]; ring
      rw [he]
      nlinarith [mul_nonneg ht.1 hc]
    · rw [ite_eq_right h]
      have htm : 2*t-1 ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith [lt_of_not_ge h], by linarith [ht.2]⟩
      have hq' := central_curve_clearance hK hρ hu hv hq0 hq1 hqL hqB htm
      exact (ball_subset_ball (mul_le_of_le_one_left hc ht.2)).trans (hq'.trans hV)
  refine ⟨sliceJoin l w', (sliceJoin_start l w').trans hl0, (sliceJoin_end l w').trans hw'1,
    slice_curve_speed_mono hspeed ?_, ?_⟩
  · dsimp [C,d]
    have hkk : K ≤ K^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hkk (dist_nonneg (x := x) (y := y))]
  · intro t ht
    have hmin : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
    have hmin' : min t (1-t)*d/(20*K^2) ≤ min t (1-t)*c := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hmin
      dsimp [c,ρ]
      rw [div_div]
      exact div_le_div_of_nonneg_left hd.le (by positivity) (by nlinarith)
    unfold sliceJoin
    by_cases h : t ≤ 1/2
    · rw [ite_eq_left h]
      have htm : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      exact (ball_subset_ball (hmin'.trans (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (by linarith [ht.1])) hc))).trans (hlB (2*t) htm)
    · rw [ite_eq_right h]
      have ht' : 1-(2*t-1) ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith [ht.2], by linarith [lt_of_not_ge h]⟩
      have hw'B := bridge_curve_clearance hK hρ (hv.trans (hIncludes j).1) hw1 hwL hwB ht'
      refine (ball_subset_ball (hmin'.trans ?_)).trans (hw'B.trans (hIncludes j).2)
      have hle : min t (1-t) ≤ 1-(2*t-1) := (min_le_right _ _).trans (by linarith [ht.2])
      exact (mul_le_mul_of_nonneg_right hle hc).trans
        (mul_le_mul_of_nonneg_left (by dsimp [c]; gcongr; nlinarith) ht'.1)

end CurveAssembly

section Shear

variable {n : ℕ}

private theorem down_down_array (x : Ambient (n+1)) (s t : ℝ) :
    down (down x s) t = down x (s+t) := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change down (down x s) t (Fin.last n) = down x (s+t) (Fin.last n)
    rw [down_last, down_last, down_last]
    ring
  · simp [down, dropLast]

private theorem down_zero_array (x : Ambient (n+1)) : down x 0 = x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [down]
  · simp [down,dropLast]

private theorem down_dist_same_shift (x y : Ambient (n+1)) (s : ℝ) :
    dist (down x s) (down y s) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp [down, dropLast, Real.dist_eq]

private theorem down_dist_shift_difference (x : Ambient (n+1)) (s t : ℝ) :
    dist (down x s) (down x t) = |s-t| := by
  rw [show down x s = down (down x t) (s-t) by rw [down_down_array]; ring_nf]
  exact resetFrame_normal_dist _ _

/-- Translate each vertical line by the value of a horizontal height function. -/
def arrayShear (g : Ambient n → ℝ) (x : Ambient (n+1)) : Ambient (n+1) :=
  down x (g (dropLast x))

private theorem arrayShear_apply_apply_neg (g : Ambient n → ℝ) (x : Ambient (n+1)) :
    arrayShear g (arrayShear (fun u => -g u) x) = x := by
  simp [arrayShear, down_drop, down_down_array, down_zero_array]

private theorem arrayShear_apply_neg_apply (g : Ambient n → ℝ) (x : Ambient (n+1)) :
    arrayShear (fun u => -g u) (arrayShear g x) = x := by
  simp [arrayShear, down_drop, down_down_array, down_zero_array]

private theorem arrayShear_dist_le {g : Ambient n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ u v, |g u-g v| ≤ B*dist u v) (x y : Ambient (n+1)) :
    dist (arrayShear g x) (arrayShear g y) ≤ (1+B)*dist x y := by
  let s := g (dropLast x)
  let t := g (dropLast y)
  calc
    _ ≤ dist (down x s) (down y s) + dist (down y s) (down y t) :=
      dist_triangle _ _ _
    _ = dist x y + |s-t| := by rw [down_dist_same_shift, down_dist_shift_difference]
    _ ≤ dist x y + B*dist x y := add_le_add le_rfl
      ((hg _ _).trans (mul_le_mul_of_nonneg_left (dropLast_dist_le x y) hB))
    _ = _ := by ring

/-- Vertical Lipschitz shears preserve uniform phase curves with an explicit
constant. The square of the Lipschitz factor pays for both directions. -/
theorem uniformPhaseCurves_arrayShear {U : Set (Ambient (n+1))} {K B : ℝ}
    (hU : UniformPhaseCurves U K) (hK : 0 < K) (hB : 0 ≤ B)
    {g : Ambient n → ℝ} (hg : ∀ u v, |g u-g v| ≤ B*dist u v) :
    UniformPhaseCurves (arrayShear g '' U) ((1+B)^2*K) := by
  rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩
  let D := 1+B
  have hD : 0 < D := by dsimp [D]; linarith
  have hD₀ : 0 ≤ D := hD.le
  have hg' : ∀ u v, |(-g u)-(-g v)| ≤ B*dist u v := by
    intro u v
    simpa only [neg_sub_neg, abs_sub_comm (g v) (g u)] using hg u v
  have hdist := arrayShear_dist_le hB hg
  have hdist' (u v : Ambient (n+1)) :
      dist (arrayShear (fun a => -g a) u) (arrayShear (fun a => -g a) v) ≤ D*dist u v :=
    arrayShear_dist_le hB hg' u v
  have hinv : dist x y ≤ D*dist (arrayShear g x) (arrayShear g y) := by
    simpa only [arrayShear_apply_neg_apply] using hdist' (arrayShear g x) (arrayShear g y)
  obtain ⟨p,hp0,hp1,hpL,hpB⟩ := hU x hx y hy
  refine ⟨fun t => arrayShear g (p t), congrArg (arrayShear g) hp0, congrArg (arrayShear g) hp1, ?_, ?_⟩
  · intro s hs t ht
    calc
      _ ≤ D*dist (p s) (p t) := hdist _ _
      _ ≤ D*(K*dist x y*|s-t|) := mul_le_mul_of_nonneg_left (hpL s hs t ht) hD₀
      _ ≤ D*(K*(D*dist (arrayShear g x) (arrayShear g y))*|s-t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv hK.le) (abs_nonneg _)) hD₀
      _ = _ := by dsimp [D]; ring
  · intro t ht z hz
    let w := arrayShear (fun a => -g a) z
    refine ⟨w, hpB t ht ?_, arrayShear_apply_apply_neg g z⟩
    have hforward : dist (arrayShear g x) (arrayShear g y) ≤ D*dist x y := hdist x y
    have hdw : dist w (p t) ≤ D*dist z (arrayShear g (p t)) := by
      simpa only [w, arrayShear_apply_neg_apply] using hdist' z (arrayShear g (p t))
    have hz' : dist z (arrayShear g (p t)) <
        min t (1-t)*dist (arrayShear g x) (arrayShear g y)/(D^2*K) := hz
    have hm : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
    change dist w (p t) < min t (1-t)*dist x y/K
    calc
      _ ≤ D*dist z (arrayShear g (p t)) := hdw
      _ < D*(min t (1-t)*dist (arrayShear g x) (arrayShear g y)/(D^2*K)) :=
        mul_lt_mul_of_pos_left hz' hD
      _ ≤ D*(min t (1-t)*(D*dist x y)/(D^2*K)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hforward hm) (by positivity)) hD₀
      _ = _ := by field_simp

private theorem lower_halfSpace_eq_exterior (n : ℕ) :
    (closure (upperHalfSpace n))ᶜ = {x : Ambient (n+1) | x (Fin.last n) < 0} := by
  have hcl : closure (upperHalfSpace n) = {x : Ambient (n+1) | 0 ≤ x (Fin.last n)} := by
    refine subset_antisymm (closure_minimal (fun x hx => (show 0 < x (Fin.last n) from hx).le)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ _))) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨down x (-(ε/2)), ?_, ?_⟩
    · change 0 < down x (-(ε/2)) (Fin.last n)
      rw [down_last]
      linarith [(show 0 ≤ x (Fin.last n) from hx)]
    · rw [dist_comm, resetFrame_normal_dist, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  rw [hcl]
  ext x
  change ¬ (0:ℝ) ≤ x (Fin.last n) ↔ x (Fin.last n) < 0
  exact not_le

private theorem undergraph_eq_shear (g : Ambient n → ℝ) :
    {x : Ambient (n+1) | x (Fin.last n) < -g (dropLast x)} =
      arrayShear g '' (closure (upperHalfSpace n))ᶜ := by
  rw [lower_halfSpace_eq_exterior]
  ext x
  constructor
  · intro hx
    refine ⟨arrayShear (fun u => -g u) x, ?_, arrayShear_apply_apply_neg g x⟩
    change arrayShear (fun u => -g u) x (Fin.last n) < 0
    rw [arrayShear, down_last]
    linarith [(show x (Fin.last n) < -g (dropLast x) from hx)]
  · rintro ⟨y,hy,rfl⟩
    change arrayShear g y (Fin.last n) < -g (dropLast (arrayShear g y))
    rw [arrayShear, down_last]
    simp only [down_drop]
    linarith [(show y (Fin.last n) < 0 from hy)]


/-- A vertical graph shear preserves both uniform phases and the two
corkscrews. Its bi-Lipschitz bound enters the new aperture quadratically. -/
theorem UniformPhaseModel.arrayShear_image {U : Set (Ambient (n+1))} {K B : ℝ}
    {g : Ambient n → ℝ} (hU : UniformPhaseModel U K) (hK : 0 < K) (hB : 0 ≤ B)
    (hg : ∀ u v, |g u-g v| ≤ B*dist u v) :
    UniformPhaseModel (arrayShear g '' U) ((1+B)^2*K) := by
  let C := 1+B
  have hC : 0 < C := by dsimp [C]; linarith
  have hg' : ∀ u v, |(-g u)-(-g v)| ≤ B*dist u v := by
    intro u v
    simpa only [neg_sub_neg,abs_sub_comm (g v) (g u)] using hg u v
  have hLip {f : Ambient (n+1) → Ambient (n+1)} (h : ∀ x y, dist (f x) (f y) ≤ C*dist x y) :
      LipschitzWith C.toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.coe_toNNReal C hC.le] using h x y
  let e : Ambient (n+1) ≃ₜ Ambient (n+1) :=
    { toFun := arrayShear g
      invFun := arrayShear (fun u ↦ -g u)
      left_inv := arrayShear_apply_neg_apply g
      right_inv := arrayShear_apply_apply_neg g
      continuous_toFun := (hLip (arrayShear_dist_le hB hg)).continuous
      continuous_invFun := (hLip (arrayShear_dist_le hB hg')).continuous }
  change UniformPhaseModel (e '' U) (C^2*K)
  have hComp : e '' (closure U)ᶜ = (closure (e '' U))ᶜ := by
    rw [← e.image_closure]
    exact e.toEquiv.image_compl _
  refine ⟨e.isOpenMap _ hU.isOpen, uniformPhaseCurves_arrayShear hU.fluid hK hB hg, ?_, ?_⟩
  · rw [← hComp]
    exact uniformPhaseCurves_arrayShear hU.exterior hK hB hg
  · intro z hz r hr
    rw [← e.image_frontier] at hz
    obtain ⟨z₀,hz₀,rfl⟩ := hz
    obtain ⟨p,q,hp,hq⟩ := hU.corkscrews z₀ hz₀ (r/C) (div_pos hr hC)
    have hBall (a : Ambient (n+1)) {x : Ambient (n+1)}
        (hx : x ∈ ball (e a) (1/(C^2*K)*r)) :
        e.symm x ∈ ball a (1/K*(r/C)) := by
      have hh : dist (e.symm x) a ≤ C*dist x (e a) := by
        have hd := arrayShear_dist_le hB hg' x (e a)
        change dist (e.symm x) (e.symm (e a)) ≤ C*dist x (e a) at hd
        rwa [e.symm_apply_apply] at hd
      have hx' : dist x (e a) < 1/(C^2*K)*r := hx
      have hEq : C*(1/(C^2*K)*r) = 1/K*(r/C) := by field_simp
      exact hh.trans_lt (hEq ▸ mul_lt_mul_of_pos_left hx' hC)
    have hCenter {x : Ambient (n+1)} (hx : e.symm x ∈ ball z₀ (r/C)) : x ∈ ball (e z₀) r := by
      have hd : dist x (e z₀) ≤ C*dist (e.symm x) z₀ := by
        have hd := arrayShear_dist_le hB hg (e.symm x) z₀
        change dist (e (e.symm x)) (e z₀) ≤ C*dist (e.symm x) z₀ at hd
        rwa [e.apply_symm_apply] at hd
      have he : C*(r/C) = r := by field_simp
      exact hd.trans_lt (he ▸ mul_lt_mul_of_pos_left (show dist (e.symm x) z₀ < r/C from hx) hC)
    refine ⟨e p,e q,?_,?_⟩
    · intro x hx
      have hh := hp (hBall p hx)
      exact ⟨⟨e.symm x,hh.1,e.apply_symm_apply x⟩,hCenter hh.2⟩
    · intro x hx
      have hh := hq (hBall q hx)
      exact ⟨hComp ▸ ⟨e.symm x,hh.1,e.apply_symm_apply x⟩,hCenter hh.2⟩



/-- A downward shear supported over flat fibers inserts exactly the
graph-shaped fluid extension. It leaves all other fibers unchanged. -/
theorem arrayShear_image_eq_union_of_flat_fibers
    (U : Set (Ambient (n+1))) (g : Ambient n → ℝ)
    (hU : upperHalfSpace n ⊆ U) (hg : ∀ u, 0 ≤ g u)
    (hFlat : ∀ x, g (dropLast x) ≠ 0 → (x ∈ U ↔ x ∈ upperHalfSpace n)) :
    arrayShear g '' U = U ∪ {x | -g (dropLast x) < x (Fin.last n)} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases h : g (dropLast x) = 0
    · exact Or.inl (by simpa only [arrayShear,h,down_zero_array] using hx)
    · have hPos : 0 < x (Fin.last n) := (hFlat x h).mp hx
      refine Or.inr ?_
      change -g (dropLast (down x (g (dropLast x)))) <
        down x (g (dropLast x)) (Fin.last n)
      rw [down_drop,down_last]
      linarith
  · intro hy
    let x := arrayShear (fun u ↦ -g u) y
    refine ⟨x,?_,arrayShear_apply_apply_neg g y⟩
    rcases hy with hy | hy
    · by_cases h : g (dropLast y) = 0
      · simpa only [x,arrayShear,h,neg_zero,down_zero_array] using hy
      · have hPos : 0 < y (Fin.last n) := (hFlat y h).mp hy
        apply hU
        change 0 < down y (-g (dropLast y)) (Fin.last n)
        rw [down_last]
        linarith [hg (dropLast y)]
    · apply hU
      change -g (dropLast y) < y (Fin.last n) at hy
      change 0 < down y (-g (dropLast y)) (Fin.last n)
      rw [down_last]
      linarith


end Shear

section DisjointArray

variable {n : ℕ} {ι : Type*}

private def arrayCellLabel (Q : ι → Set (Ambient n)) (x : Ambient (n+1)) : Option ι → Prop
  | none => ∀ i, dropLast x ∉ Q i
  | some i => dropLast x ∈ Q i

private theorem arrayCellLabel_exists (Q : ι → Set (Ambient n)) (x : Ambient (n+1)) :
    ∃ i, arrayCellLabel Q x i := by
  by_cases h : ∃ i, dropLast x ∈ Q i
  · obtain ⟨i,hi⟩ := h
    exact ⟨some i,hi⟩
  · exact ⟨none,fun i hi => h ⟨i,hi⟩⟩

private theorem ne_of_different_cell_labels {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    {x y : Ambient (n+1)} {i j : Option ι}
    (hx : arrayCellLabel Q x i) (hy : arrayCellLabel Q y j) (hij : i ≠ j) : x ≠ y := by
  intro h
  subst y
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j => exact hx j hy
  | some i =>
    cases j with
    | none => exact hy i hx
    | some j => exact Set.disjoint_left.mp (hdis (fun he => hij (congrArg some he))) hx hy

private theorem arrayEnvelope_zero {Q : ι → Set (Ambient n)} {u : Ambient n}
    (h : ∀ i, u ∉ Q i) : wallEnvelope Q u = 0 := by
  have hn : ¬ ∃ i, u ∈ Q i := fun ⟨i,hi⟩ => h i hi
  simp [wallEnvelope, hn]

private theorem arrayEnvelope_abs (Q : ι → Set (Ambient n))
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (x y : Ambient n) :
    |wallEnvelope Q x-wallEnvelope Q y| ≤ (1/8:ℝ)*dist x y := by
  rw [abs_sub_le_iff]
  exact ⟨wallEnvelope_lipschitz Q hdis x y,
    (dist_comm y x ▸ wallEnvelope_lipschitz Q hdis y x)⟩

private theorem wallEnvelope_le_of_different_cells {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    {x y : Ambient (n+1)} {i j : Option ι}
    (hx : arrayCellLabel Q x i) (hy : arrayCellLabel Q y j) (hij : i ≠ j) :
    wallEnvelope Q (dropLast x) ≤ dist x y/8 := by
  cases i with
  | none =>
    rw [arrayEnvelope_zero hx]
    positivity
  | some i =>
    have hyNot : dropLast y ∉ Q i := by
      cases j with
      | none => exact hy i
      | some j =>
        have hij' : i ≠ j := fun he => hij (congrArg some he)
        exact fun h => Set.disjoint_left.mp (hdis hij') h hy
    rw [wallEnvelope_at Q hdis hx]
    exact div_le_div_of_nonneg_right
      ((infDist_le_dist_of_mem hyNot).trans (dropLast_dist_le x y)) (by norm_num)

private theorem height_change_le_dist (x y : Ambient (n+1)) :
    x (Fin.last n)-y (Fin.last n) ≤ dist x y :=
  (le_abs_self _).trans (by simpa only [Real.dist_eq] using PiLp.dist_apply_le x y (Fin.last n))

private theorem arrayEnvelope_fluid_lower {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    {x : Ambient (n+1)} (hx : x ∈ sliceFluid (upperHalfSpace n) F) :
    -wallEnvelope Q (dropLast x) ≤ x (Fin.last n) := by
  rcases hx with hx | hx
  · exact (neg_nonpos.mpr (wallEnvelope_nonneg Q _)).trans (show 0 < x (Fin.last n) from hx).le
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [wallEnvelope_at Q hdis (hsupp i x hi)]
    exact hdepth i x hi

private theorem fluid_bridge_point {g : Ambient n → ℝ} {x : Ambient (n+1)} {r : ℝ}
    (hr : 0 < r) (hdepth : -g (dropLast x) ≤ x (Fin.last n))
    (hwall : g (dropLast x) ≤ r/8) :
    ∃ u, dist x u ≤ 2*r ∧ ball u (r/2) ⊆ upperHalfSpace n := by
  let d := max 0 (r-x (Fin.last n))
  let u := down x (-d)
  have hd : 0 ≤ d := le_max_left _ _
  have hdu : dist x u = d := by
    rw [dist_comm]
    dsimp [u]
    rw [resetFrame_normal_dist, abs_neg, abs_of_nonneg hd]
  have huz : r ≤ u (Fin.last n) := by
    dsimp [u]
    rw [down_last]
    linarith [le_max_right (0:ℝ) (r-x (Fin.last n))]
  refine ⟨u, ?_, ?_⟩
  · rw [hdu]
    exact max_le (by linarith) (by linarith)
  · intro z hz
    have hzd : dist u z < r/2 := by simpa [dist_comm] using hz
    change 0 < z (Fin.last n)
    linarith [height_change_le_dist u z]

private theorem exterior_bridge_point {g : Ambient n → ℝ} {x : Ambient (n+1)} {r : ℝ}
    (hr : 0 < r) (hg : ∀ a b, g a-g b ≤ (1/8:ℝ)*dist a b)
    (hx : x (Fin.last n) ≤ 0) (hwall : g (dropLast x) ≤ r/8) :
    ∃ u, dist x u ≤ 2*r ∧ ball u (r/2) ⊆
      {y : Ambient (n+1) | y (Fin.last n) < -g (dropLast y)} := by
  let d := max 0 (x (Fin.last n)+g (dropLast x)+r)
  let u := down x d
  have hd : 0 ≤ d := le_max_left _ _
  have hdu : dist x u = d := by
    rw [dist_comm]
    exact down_dist x d hd
  have huz : u (Fin.last n) ≤ -g (dropLast u)-r := by
    dsimp [u]
    rw [down_last, down_drop]
    linarith [le_max_right (0:ℝ) (x (Fin.last n)+g (dropLast x)+r)]
  refine ⟨u, ?_, ?_⟩
  · rw [hdu]
    exact max_le (by linarith) (by linarith)
  · intro z hz
    have hzd : dist z u < r/2 := hz
    have hh := height_change_le_dist z u
    have hgw := (hg (dropLast z) (dropLast u)).trans
      (mul_le_mul_of_nonneg_left (dropLast_dist_le z u) (by norm_num))
    change z (Fin.last n) < -g (dropLast z)
    linarith

private theorem uniformPhaseCurves_mono_array {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {K L : ℝ} (h : UniformPhaseCurves U K) (hK : 0 < K) (hKL : K ≤ L) :
    UniformPhaseCurves U L := by
  intro x hx y hy
  obtain ⟨p,hp0,hp1,hpL,hpB⟩ := h x hx y hy
  refine ⟨p,hp0,hp1,slice_curve_speed_mono hpL (mul_le_mul_of_nonneg_right hKL dist_nonneg),?_⟩
  intro t ht
  have hh : 0 ≤ min t (1-t)*dist x y :=
    mul_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2)) dist_nonneg
  exact (ball_subset_ball (div_le_div_of_nonneg_left hh hK hKL)).trans (hpB t ht)

private theorem array_fluid_eq_isolated_on_cell {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    {x : Ambient (n+1)} {i : ι} (hx : dropLast x ∈ Q i) :
    x ∈ sliceFluid (upperHalfSpace n) F ↔ x ∈ upperHalfSpace n ∪ F i := by
  constructor
  · rintro (hh | hh)
    · exact Or.inl hh
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      have hji : j = i := by
        by_contra he
        exact Set.disjoint_left.mp (hdis he) (hsupp j x hj) hx
      exact Or.inr (hji ▸ hj)
  · rintro (hh | hh)
    · exact Or.inl hh
    · exact Or.inr (mem_iUnion.mpr ⟨i,hh⟩)

private theorem isolated_subset_array {F : ι → Set (Ambient (n+1))} (i : ι) :
    upperHalfSpace n ∪ F i ⊆ sliceFluid (upperHalfSpace n) F := by
  rintro x (h | h)
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)

/-- Fluid curves in an arbitrary disjoint array use the isolated model
within one cell and enter a cleared upper half-space between distinct cells. -/
theorem uniformPhaseCurves_sliceFluid {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} {K : ℝ} (hK : 3 ≤ K)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (hModel : ∀ i, UniformPhaseCurves (upperHalfSpace n ∪ F i) K) :
    UniformPhaseCurves (sliceFluid (upperHalfSpace n) F) (20*K^2) := by
  let U := sliceFluid (upperHalfSpace n) F
  let V := upperHalfSpace n
  let L : Option ι → Set (Ambient (n+1))
    | none => V
    | some i => V ∪ F i
  have hV : UniformPhaseCurves V K :=
    uniformPhaseCurves_mono_array (uniformPhaseModel_upperHalfSpace n).fluid (by norm_num) hK
  have hs i : V ⊆ L i ∧ L i ⊆ U := by
    cases i with
    | none => exact ⟨Subset.rfl, fun _ hx => Or.inl hx⟩
    | some i => exact ⟨fun _ hx => Or.inl hx, isolated_subset_array i⟩
  refine uniformPhaseCurves_of_core_bridges L (arrayCellLabel Q) (by linarith) ?_ hV hs ?_ ?_
  · intro i
    cases i with
    | none => exact hV
    | some i => exact hModel i
  · intro x hx
    obtain ⟨i,hi⟩ := arrayCellLabel_exists Q x
    refine ⟨i,hi,?_⟩
    cases i with
    | none =>
      rcases hx with hx | hx
      · exact hx
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact (hi j (hsupp j x hj)).elim
    | some i => exact (array_fluid_eq_isolated_on_cell hdis hsupp hi).mp hx
  · intro x y i j hx hy hxL hyL hij
    have hr : 0 < dist x y := dist_pos.mpr (ne_of_different_cell_labels hdis hx hy hij)
    obtain ⟨u,hu,huc⟩ := fluid_bridge_point hr
      (arrayEnvelope_fluid_lower hdis hsupp hdepth ((hs i).2 hxL))
      (wallEnvelope_le_of_different_cells hdis hx hy hij)
    obtain ⟨v,hv,hvc⟩ := fluid_bridge_point (by simpa [dist_comm] using hr)
      (arrayEnvelope_fluid_lower hdis hsupp hdepth ((hs j).2 hyL))
      (wallEnvelope_le_of_different_cells hdis hy hx hij.symm)
    exact ⟨u,v,hu,by simpa [dist_comm] using hv,huc,by simpa [dist_comm] using hvc⟩

private noncomputable def wallEnvelopeExcept (Q : ι → Set (Ambient n)) (i : ι) (x : Ambient n) : ℝ :=
  wallEnvelope (fun j : {j // j ≠ i} => Q j) x

private theorem wallEnvelopeExcept_disjoint {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (i : ι) :
    Pairwise (fun j k : {j // j ≠ i} => Disjoint (Q j) (Q k)) := by
  intro j k h
  exact hdis (fun he => h (Subtype.ext he))

private theorem wallEnvelopeExcept_zero {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) {i : ι} {u : Ambient n}
    (hu : u ∈ Q i) : wallEnvelopeExcept Q i u = 0 :=
  arrayEnvelope_zero (fun j h => Set.disjoint_left.mp (hdis j.property) h hu)

private theorem wallEnvelopeExcept_eq {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) {i : ι} {u : Ambient n}
    (hu : u ∉ Q i) : wallEnvelopeExcept Q i u = wallEnvelope Q u := by
  by_cases hh : ∃ j, u ∈ Q j
  · obtain ⟨j,hj⟩ := hh
    have hji : j ≠ i := fun e => hu (e ▸ hj)
    rw [wallEnvelope_at Q hdis hj]
    exact wallEnvelope_at _ (wallEnvelopeExcept_disjoint hdis i) (i := ⟨j,hji⟩) hj
  · rw [arrayEnvelope_zero (fun j hm => hh ⟨j,hm⟩)]
    exact arrayEnvelope_zero (fun j hm => hh ⟨j,hm⟩)

private theorem wallEnvelope_sub_except {Q : ι → Set (Ambient n)}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (i : ι) (u : Ambient n) :
    wallEnvelope Q u-wallEnvelopeExcept Q i u = infDist u (Q i)ᶜ/8 := by
  by_cases h : u ∈ Q i
  · rw [wallEnvelopeExcept_zero hdis h, sub_zero, wallEnvelope_at Q hdis h]
  · rw [wallEnvelopeExcept_eq hdis h, sub_self, infDist_zero_of_mem h, zero_div]

private theorem arrayExterior_height_neg {U : Set (Ambient (n+1))}
    (hU : upperHalfSpace n ⊆ U) {x : Ambient (n+1)} (hx : x ∈ (closure U)ᶜ) :
    x (Fin.last n) < 0 := by
  have hn : x ∈ (closure (upperHalfSpace n))ᶜ := fun h => hx (closure_mono hU h)
  rwa [lower_halfSpace_eq_exterior] at hn

private theorem array_undergraph_subset_exterior {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n)) :
    {x : Ambient (n+1) | x (Fin.last n) < -wallEnvelope Q (dropLast x)} ⊆
      (closure (sliceFluid (upperHalfSpace n) F))ᶜ := by
  have hcont : Continuous (wallEnvelope Q) := by
    let L : ℝ≥0 := ⟨1/8, by norm_num⟩
    apply LipschitzWith.continuous (K := L)
    exact lipschitzWith_iff_dist_le_mul.mpr (fun u v => arrayEnvelope_abs Q hdis u v)
  have hc : IsClosed {x : Ambient (n+1) | -wallEnvelope Q (dropLast x) ≤ x (Fin.last n)} :=
    isClosed_le (hcont.comp (continuous_dropLast n)).neg (PiLp.continuous_apply 2 _ _)
  intro x hx hxc
  have hh := closure_minimal (fun _ hz => arrayEnvelope_fluid_lower hdis hsupp hdepth hz) hc hxc
  exact (not_le_of_gt (show x (Fin.last n) < -wallEnvelope Q (dropLast x) from hx)) hh

private theorem array_undergraph_subset_sheared_isolated {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (i : ι) : {x : Ambient (n+1) | x (Fin.last n) < -wallEnvelope Q (dropLast x)} ⊆
      arrayShear (wallEnvelopeExcept Q i) '' (closure (upperHalfSpace n ∪ F i))ᶜ := by
  let g := wallEnvelopeExcept Q i
  have hc : IsClosed {x : Ambient (n+1) | -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n)} :=
    isClosed_le (((continuous_infDist_pt _).comp (continuous_dropLast n)).div_const 8).neg
      (PiLp.continuous_apply 2 _ _)
  have hh : ∀ x ∈ closure (upperHalfSpace n ∪ F i),
      -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n) :=
    fun x hx => closure_minimal (fun x hx => by
      rcases hx with hx | hx
      · exact (neg_nonpos.mpr (div_nonneg infDist_nonneg (by norm_num))).trans
          (show 0 < x (Fin.last n) from hx).le
      · exact hdepth i x hx) hc hx
  intro x hx
  let y := arrayShear (fun u => -g u) x
  refine ⟨y, ?_, arrayShear_apply_apply_neg g x⟩
  intro hy
  have hyl := hh y hy
  dsimp [y, arrayShear] at hyl
  rw [down_last, down_drop] at hyl
  have hcancel : wallEnvelope Q (dropLast x)-g (dropLast x) =
      infDist (dropLast x) (Q i)ᶜ/8 := wallEnvelope_sub_except hdis i (dropLast x)
  linarith [(show x (Fin.last n) < -wallEnvelope Q (dropLast x) from hx)]

private theorem array_sheared_isolated_subset_exterior {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hQ : ∀ i, IsOpen (Q i)) (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (i : ι) : arrayShear (wallEnvelopeExcept Q i) '' (closure (upperHalfSpace n ∪ F i))ᶜ ⊆
      (closure (sliceFluid (upperHalfSpace n) F))ᶜ := by
  rintro _ ⟨x,hx,rfl⟩
  by_cases hxQ : dropLast x ∈ Q i
  · rw [arrayShear, wallEnvelopeExcept_zero hdis hxQ, down_zero_array]
    let A := dropLast ⁻¹' Q i
    have hA : IsOpen A := (hQ i).preimage (continuous_dropLast n)
    have hlocal : sliceFluid (upperHalfSpace n) F ⊆ closure (upperHalfSpace n ∪ F i) ∪ Aᶜ := by
      intro y hy
      by_cases hyQ : dropLast y ∈ Q i
      · exact Or.inl (subset_closure ((array_fluid_eq_isolated_on_cell hdis hsupp hyQ).mp hy))
      · exact Or.inr hyQ
    intro hxc
    rcases closure_minimal hlocal (isClosed_closure.union hA.isClosed_compl) hxc with h | h
    · exact hx h
    · exact h hxQ
  · apply array_undergraph_subset_exterior hdis hsupp hdepth
    have hh := arrayExterior_height_neg (fun _ hh => Or.inl hh) hx
    change arrayShear (wallEnvelopeExcept Q i) x (Fin.last n) <
      -wallEnvelope Q (dropLast (arrayShear (wallEnvelopeExcept Q i) x))
    rw [arrayShear, down_last, down_drop, wallEnvelopeExcept_eq hdis hxQ]
    linarith

/-- Shearing each isolated exterior down by the envelope of the other
cells supplies a local exterior model. All these models contain the same
undergraph, where bridge points have clearance proportional to the gap. -/
theorem uniformPhaseCurves_sliceExterior {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} {K : ℝ} (hK : 3 ≤ K)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (hQ : ∀ i, IsOpen (Q i))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (hModel : ∀ i, UniformPhaseCurves (closure (upperHalfSpace n ∪ F i))ᶜ K) :
    UniformPhaseCurves (closure (sliceFluid (upperHalfSpace n) F))ᶜ (80*K^2) := by
  let U := (closure (sliceFluid (upperHalfSpace n) F))ᶜ
  let V := {x : Ambient (n+1) | x (Fin.last n) < -wallEnvelope Q (dropLast x)}
  let L : Option ι → Set (Ambient (n+1))
    | none => V
    | some i => arrayShear (wallEnvelopeExcept Q i) '' (closure (upperHalfSpace n ∪ F i))ᶜ
  have hs i : V ⊆ L i ∧ L i ⊆ U := by
    cases i with
    | none => exact ⟨Subset.rfl, array_undergraph_subset_exterior hdis hsupp hdepth⟩
    | some i => exact ⟨array_undergraph_subset_sheared_isolated hdis hdepth i,
        array_sheared_isolated_subset_exterior hdis hQ hsupp hdepth i⟩
  have hK₀ : 0 < K := by linarith
  have expand : (1+(1/8:ℝ))^2*K ≤ 2*K := by norm_num; linarith
  have hpos : 0 < (1+(1/8:ℝ))^2*K := by positivity
  have hV : UniformPhaseCurves V (2*K) := by
    change UniformPhaseCurves {x : Ambient (n+1) | x (Fin.last n) <
      -wallEnvelope Q (dropLast x)} (2*K)
    rw [undergraph_eq_shear]
    have hH := uniformPhaseCurves_mono_array (uniformPhaseModel_upperHalfSpace n).exterior
      (by norm_num) hK
    exact uniformPhaseCurves_mono_array
      (uniformPhaseCurves_arrayShear hH hK₀ (by norm_num) (arrayEnvelope_abs Q hdis)) hpos expand
  have hmod : UniformPhaseCurves U (20*(2*K)^2) := by
    refine uniformPhaseCurves_of_core_bridges L (arrayCellLabel Q) (by linarith) ?_ hV hs ?_ ?_
    · intro i
      cases i with
      | none => exact hV
      | some i =>
        exact uniformPhaseCurves_mono_array
          (uniformPhaseCurves_arrayShear (hModel i) hK₀ (by norm_num)
            (arrayEnvelope_abs _ (wallEnvelopeExcept_disjoint hdis i))) hpos expand
    · intro x hx
      obtain ⟨i,hi⟩ := arrayCellLabel_exists Q x
      refine ⟨i,hi,?_⟩
      cases i with
      | none =>
        change x (Fin.last n) < -wallEnvelope Q (dropLast x)
        rw [arrayEnvelope_zero hi, neg_zero]
        exact arrayExterior_height_neg (fun _ hh => Or.inl hh) hx
      | some i =>
        refine ⟨x, fun hh => hx (closure_mono (isolated_subset_array i) hh), ?_⟩
        rw [arrayShear, wallEnvelopeExcept_zero hdis hi, down_zero_array]
    · intro x y i j hx hy hxL hyL hij
      have hr : 0 < dist x y := dist_pos.mpr (ne_of_different_cell_labels hdis hx hy hij)
      obtain ⟨u,hu,huc⟩ := exterior_bridge_point hr (wallEnvelope_lipschitz Q hdis)
        (arrayExterior_height_neg (fun _ hh => Or.inl hh) ((hs i).2 hxL)).le
        (wallEnvelope_le_of_different_cells hdis hx hy hij)
      obtain ⟨v,hv,hvc⟩ := exterior_bridge_point (by simpa [dist_comm] using hr)
        (wallEnvelope_lipschitz Q hdis) (arrayExterior_height_neg (fun _ hh => Or.inl hh)
          ((hs j).2 hyL)).le (wallEnvelope_le_of_different_cells hdis hy hx hij.symm)
      exact ⟨u,v,hu,by simpa [dist_comm] using hv,huc,by simpa [dist_comm] using hvc⟩
  convert hmod using 1
  ring


private theorem array_frontier_height_nonpos {F : ι → Set (Ambient (n+1))}
    (hOpen : IsOpen (sliceFluid (upperHalfSpace n) F)) {z : Ambient (n+1)}
    (hz : z ∈ frontier (sliceFluid (upperHalfSpace n) F)) : z (Fin.last n) ≤ 0 := by
  apply le_of_not_gt
  intro hp
  exact hz.2 (hOpen.interior_eq.symm ▸ Or.inl hp)

private theorem array_fluid_ball {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} {K : ℝ}
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (hIsolated : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F i) K)
    {z : Ambient (n+1)} (hz : z ∈ frontier (sliceFluid (upperHalfSpace n) F))
    {r : ℝ} (hr : 0 < r) :
    ∃ x, ball x (min (1/4) (1/K)*r) ⊆ sliceFluid (upperHalfSpace n) F ∩ ball z r := by
  let g := wallEnvelope Q
  by_cases hnear : g (dropLast z) ≤ r/4
  · let x := down z (-(r/2))
    have hxD : dist x z = r/2 := by rw [resetFrame_normal_dist, abs_neg, abs_of_pos (half_pos hr)]
    have hzLow : -g (dropLast z) ≤ z (Fin.last n) := by
      by_contra! h
      exact array_undergraph_subset_exterior hdis hsupp hdepth h (frontier_subset_closure hz)
    have hxH : r/4 ≤ x (Fin.last n) := by
      rw [down_last]
      linarith
    have hr' : min (1/4) (1/K)*r ≤ r/4 := by
      have h := mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (1/K)) hr.le
      linarith
    refine ⟨x,?_⟩
    intro y hy
    have hyd : dist y x < r/4 := (show dist y x < _ from hy).trans_le hr'
    refine ⟨Or.inl ?_,?_⟩
    · change 0 < y (Fin.last n)
      linarith [height_change_le_dist x y, dist_comm x y]
    · change dist y z < r
      exact (dist_triangle y x z).trans_lt (by linarith)
  · obtain ⟨i,hi⟩ := wallEnvelope_clearance Q hdis (dropLast z) (by
      change 0 < g (dropLast z)
      linarith)
    let B := ball z r
    have hloc : sliceFluid (upperHalfSpace n) F ∩ B = (upperHalfSpace n ∪ F i) ∩ B := by
      ext y
      constructor
      · rintro ⟨hy,hyB⟩
        have hyQ : dropLast y ∈ Q i := by
          by_contra h
          have htest := (hi (dropLast y) h).trans (dropLast_dist_le y z)
          have hb : dist y z < r := hyB
          have hnear' : r/4 < g (dropLast z) := lt_of_not_ge hnear
          change 8*g (dropLast z) ≤ dist y z at htest
          linarith
        exact ⟨(array_fluid_eq_isolated_on_cell hdis hsupp hyQ).mp hy,hyB⟩
      · rintro ⟨hy,hyB⟩
        exact ⟨isolated_subset_array i hy,hyB⟩
    have hB : IsOpen B := isOpen_ball
    have hfr : frontier (sliceFluid (upperHalfSpace n) F) ∩ B =
        frontier (upperHalfSpace n ∪ F i) ∩ B := by
      rw [← frontier_inter_open_inter hB, hloc, frontier_inter_open_inter hB]
    have hmem : z ∈ frontier (sliceFluid (upperHalfSpace n) F) ∩ B :=
      ⟨hz, mem_ball_self hr⟩
    rw [hfr] at hmem
    obtain ⟨x,_,hx,_⟩ := (hIsolated i).corkscrews z hmem.1 r hr
    refine ⟨x,?_⟩
    intro y hy
    have hy' := hx (ball_subset_ball
      (mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) (1/K)) hr.le) hy)
    exact ⟨isolated_subset_array i hy'.1,hy'.2⟩

private theorem array_corkscrews {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} {K : ℝ} (hK : 3 ≤ K)
    (hOpen : IsOpen (sliceFluid (upperHalfSpace n) F))
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (hIsolated : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F i) K) :
    TwoSidedPhaseBalls (sliceFluid (upperHalfSpace n) F) (1/(80*K^2)) := by
  intro z hz r hr
  have hK₀ : 0 < K := by linarith
  have hKK : 1/(80*K^2) ≤ 1/K := one_div_le_one_div_of_le hK₀ (by nlinarith)
  have hKK₂ : 2*(1/(80*K^2)) ≤ 1/K := by
    rw [show 2*(1/(80*K^2)) = 1/(40*K^2) by ring]
    exact one_div_le_one_div_of_le hK₀ (by nlinarith)
  have hquarter : 1/(80*K^2) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hExt : 2*(1/(80*K^2)) ≤ (2/9:ℝ) := by
    rw [show 2*(1/(80*K^2)) = 1/(40*K^2) by ring]
    calc
      _ ≤ 1/(5:ℝ) := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      _ ≤ _ := by norm_num
  obtain ⟨x,hx⟩ := array_fluid_ball hdis hsupp hdepth hIsolated hz hr
  have hIsolatedHole (i : ι) (hzi : z ∈ frontier (upperHalfSpace n ∪ F i)) (s : ℝ)
      (hs : 0 < s) :
      ∃ y, dist y z ≤ s ∧ ball y ((1/K)*s) ⊆ (upperHalfSpace n ∪ F i)ᶜ := by
    obtain ⟨_,y,_,hy⟩ := (hIsolated i).corkscrews z hzi s hs
    have hmid := hy (mem_ball_self (mul_pos (one_div_pos.mpr hK₀) hs))
    exact ⟨y,hmid.2.le,fun v hv hvD => (hy hv).1 (subset_closure hvD)⟩
  have hK₁ : 1/K ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith : (1:ℝ) ≤ K)
  obtain ⟨y,hdy,hy⟩ := disjoint_array_hole (upperHalfSpace n) F Q
    (fun _ hx => le_of_lt hx) hdis hsupp hdepth z hz (array_frontier_height_nonpos hOpen hz)
    (half_pos hr) hK₁ (fun i hi => hIsolatedHole i hi (r/2) (half_pos hr))
  have hys : Disjoint (ball y (min (1/K) (2/9)*(r/2)))
      (closure (sliceFluid (upperHalfSpace n) F)) :=
    (Set.disjoint_left.mpr (fun _ hy' hv => hy hy' hv)).closure_right isOpen_ball
  have hhalf : (1/(80*K^2))*r ≤ min (1/K) (2/9)*(r/2) := by
    have h := mul_le_mul_of_nonneg_right (le_min hKK₂ hExt) (half_pos hr).le
    linarith
  refine ⟨x,y,(ball_subset_ball (mul_le_mul_of_nonneg_right (le_min hquarter hKK) hr.le)).trans hx,?_⟩
  intro v hv
  have hv' := ball_subset_ball hhalf hv
  have hvR : dist v y < (1/(80*K^2))*r := hv
  have hrad : (1/(80*K^2))*r ≤ r/4 := by
    linarith [mul_le_mul_of_nonneg_right hquarter hr.le]
  exact ⟨Set.disjoint_left.mp hys hv',(dist_triangle v y z).trans_lt (by linarith)⟩

/-- The fixed slice has a two-sided uniform model derived solely from
its disjoint supported sites and the corresponding isolated models.
The constant is independent of the number and lengths of the sites. -/
theorem uniformPhaseModel_sliceFluid {F : ι → Set (Ambient (n+1))}
    {Q : ι → Set (Ambient n)} {K : ℝ} (hK : 3 ≤ K)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j))) (hQ : ∀ i, IsOpen (Q i))
    (hsupp : ∀ i x, x ∈ F i → dropLast x ∈ Q i)
    (hdepth : ∀ i x, x ∈ F i → -(infDist (dropLast x) (Q i)ᶜ/8) ≤ x (Fin.last n))
    (hIsolated : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F i) K) :
    UniformPhaseModel (sliceFluid (upperHalfSpace n) F) (80*K^2) := by
  have he : sliceFluid (upperHalfSpace n) F = upperHalfSpace n ∪ ⋃ i, upperHalfSpace n ∪ F i := by
    ext x
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨i,Or.inr hi⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact isolated_subset_array i hi
  have hOpen : IsOpen (sliceFluid (upperHalfSpace n) F) := by
    rw [he]
    exact (isOpen_upperHalfSpace n).union (isOpen_iUnion (fun i => (hIsolated i).isOpen))
  refine ⟨hOpen, ?_, uniformPhaseCurves_sliceExterior hK hdis hQ hsupp hdepth
      (fun i => (hIsolated i).exterior), array_corkscrews hK hOpen hdis hsupp hdepth hIsolated⟩
  have hK₀ : 0 < K := by linarith
  exact uniformPhaseCurves_mono_array
    (uniformPhaseCurves_sliceFluid hK hdis hsupp hdepth (fun i => (hIsolated i).fluid))
    (by positivity) (by nlinarith [sq_nonneg K])

end DisjointArray

namespace FrozenCapArray

variable {n : ℕ} {ι : Type*} {a C : ℝ}

/-- Uniform isolated frozen predecessors give the physical slice models
required in the direct swept-cap phase comparison theorem. -/
theorem uniform_physicalSlices_of_isolated (F : FrozenCapArray n ι a C)
    (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hIsolated : ∀ t i, UniformPhaseModel (upperHalfSpace n ∪ physicalCapSite
      F.centers F.prototypes (capAmplitude F.lo F.hi F.width) t i) K)
    (t : ℝ) : UniformPhaseModel (physicalCapSlice (upperHalfSpace n) F.centers
      F.prototypes (capAmplitude F.lo F.hi F.width) t) (80*K^2) := by
  rw [physicalCapSlice_eq_sliceFluid]
  exact uniformPhaseModel_sliceFluid hK (F.disjoint t) (hQ t) (F.supported t)
    (F.wall_depth t) (hIsolated t)

end FrozenCapArray


section Similarity

variable {E : Type*} [NormedAddCommGroup E]

private theorem similarity_ball_transfer {e : E ≃ₜ E} {a : ℝ} (ha : 0 < a)
    (hd : ∀ x y, dist (e x) (e y) = a*dist x y) {x : E} {r : ℝ} {y : E}
    (hy : y ∈ ball (e x) (a*r)) : e.symm y ∈ ball x r := by
  have h : dist (e (e.symm y)) (e x) < a*r := by
    rw [e.apply_symm_apply]
    exact hy
  rw [hd] at h
  exact lt_of_mul_lt_mul_left h ha.le

private theorem UniformPhaseCurves.similarity_image {e : E ≃ₜ E} {U : Set E} {K a : ℝ}
    (ha : 0 < a) (hd : ∀ x y, dist (e x) (e y) = a*dist x y) (h : UniformPhaseCurves U K) :
    UniformPhaseCurves (e '' U) K := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨p,hp₀,hp₁,hpL,hpB⟩ := h x hx y hy
  refine ⟨fun t => e (p t), congrArg e hp₀, congrArg e hp₁, ?_, ?_⟩
  · intro s hs t ht
    change dist (e (p s)) (e (p t)) ≤ K*dist (e x) (e y)*|s-t|
    rw [hd, hd]
    nlinarith [mul_le_mul_of_nonneg_left (hpL s hs t ht) ha.le]
  · intro t ht z hz
    change z ∈ ball (e (p t)) (min t (1-t)*dist (e x) (e y)/K) at hz
    rw [hd, show min t (1-t)*(a*dist x y)/K = a*(min t (1-t)*dist x y/K) by ring] at hz
    exact ⟨e.symm z, hpB t ht (similarity_ball_transfer ha hd hz), e.apply_symm_apply z⟩

/-- A positive similarity preserves the uniform phase constant exactly. -/
theorem UniformPhaseModel.similarity_image {e : E ≃ₜ E} {U : Set E} {K a : ℝ}
    (ha : 0 < a) (hd : ∀ x y, dist (e x) (e y) = a*dist x y) (h : UniformPhaseModel U K) :
    UniformPhaseModel (e '' U) K := by
  have hcomp : e '' (closure U)ᶜ = (closure (e '' U))ᶜ := by
    rw [← e.image_closure]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
      exact hx (e.injective hyx ▸ hy)
    · intro hz
      exact ⟨e.symm z, fun hc => hz ⟨e.symm z,hc,e.apply_symm_apply z⟩, e.apply_symm_apply z⟩
  refine ⟨e.isOpenMap _ h.isOpen, h.fluid.similarity_image ha hd, ?_, ?_⟩
  · rw [← hcomp]
    exact h.exterior.similarity_image ha hd
  · intro z hz r hr
    rw [← e.image_frontier] at hz
    obtain ⟨z₀,hz₀,rfl⟩ := hz
    obtain ⟨u,v,hu,hv⟩ := h.corkscrews z₀ hz₀ (r/a) (div_pos hr ha)
    have hr' : a*(r/a) = r := by field_simp
    have hc : a*((1/K)*(r/a)) = (1/K)*r := by field_simp
    refine ⟨e u,e v,?_,?_⟩
    · intro x hx
      have hy := hu (similarity_ball_transfer ha hd (show x ∈ ball (e u) (a*((1/K)*(r/a))) by
        simpa only [hc] using hx))
      refine ⟨⟨e.symm x,hy.1,e.apply_symm_apply x⟩, ?_⟩
      have hdx : dist x (e z₀) = a*dist (e.symm x) z₀ := by rw [← hd, e.apply_symm_apply]
      rw [mem_ball, hdx, ← hr']
      exact mul_lt_mul_of_pos_left hy.2 ha
    · intro x hx
      have hy := hv (similarity_ball_transfer ha hd (show x ∈ ball (e v) (a*((1/K)*(r/a))) by
        simpa only [hc] using hx))
      refine ⟨hcomp ▸ ⟨e.symm x,hy.1,e.apply_symm_apply x⟩, ?_⟩
      have hdx : dist x (e z₀) = a*dist (e.symm x) z₀ := by rw [← hd, e.apply_symm_apply]
      rw [mem_ball, hdx, ← hr']
      exact mul_lt_mul_of_pos_left hy.2 ha

variable [NormedSpace ℝ E]

private noncomputable def arrayHomothety (c : E) {a : ℝ} (ha : 0 < a) : E ≃ₜ E where
  toFun x := c+a • x
  invFun y := a⁻¹ • (y-c)
  left_inv x := by
    change a⁻¹ • (c+a • x-c) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  right_inv y := by
    change c+a • (a⁻¹ • (y-c)) = y
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_const_smul a)
  continuous_invFun := (continuous_id.sub continuous_const).const_smul a⁻¹

private theorem arrayHomothety_dist (c : E) {a : ℝ} (ha : 0 < a) (x y : E) :
    dist (arrayHomothety c ha x) (arrayHomothety c ha y) = a*dist x y := by
  change dist (c+a • x) (c+a • y) = a*dist x y
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, ← dist_eq_norm]

end Similarity

namespace FrozenCapArray

variable {n : ℕ} {ι : Type*} {a C : ℝ}

/-- A physical site at positive amplitude is a homothetic isolated
prototype. At zero amplitude its isolated fluid is the flat half-space. -/
theorem uniformIsolatedSites_of_prototypes (F : FrozenCapArray n ι a C)
    {K : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K) (t : ℝ) (i : ι) :
    UniformPhaseModel (upperHalfSpace n ∪ physicalCapSite F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) t i) K := by
  let a := capAmplitude F.lo F.hi F.width t
  by_cases ha : 0 < a
  · let e := arrayHomothety (F.centers i) ha
    have he (x : Ambient (n+1)) : e x ∈ upperHalfSpace n ↔ x ∈ upperHalfSpace n := by
      change 0 < (F.centers i+a • x) (Fin.last n) ↔ 0 < x (Fin.last n)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F.center_height, zero_add]
      exact mul_pos_iff_of_pos_left ha
    have heq : upperHalfSpace n ∪ physicalCapSite F.centers F.prototypes
        (capAmplitude F.lo F.hi F.width) t i = e '' (upperHalfSpace n ∪ F.prototypes i) := by
      ext x
      constructor
      · intro hx
        rcases hx with hx | ⟨_,v,hv,rfl⟩
        · refine ⟨e.symm x, Or.inl ((he _).mp ?_), e.apply_symm_apply x⟩
          simpa only [e.apply_symm_apply] using hx
        · exact ⟨v,Or.inr hv,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        rcases hv with hv | hv
        · exact Or.inl ((he v).mpr hv)
        · exact Or.inr ⟨ha,v,hv,rfl⟩
    rw [heq]
    exact (hModel i).similarity_image ha (arrayHomothety_dist _ ha)
  · have heq : physicalCapSite F.centers F.prototypes (capAmplitude F.lo F.hi F.width) t i = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun z hz => ha hz.1)
    rw [heq, union_empty]
    exact (uniformPhaseModel_upperHalfSpace n).mono_constant (by norm_num) hK

/-- A single uniform predecessor model per prototype suffices throughout
the amplitude ramp, with a constant independent of all cutoff lengths. -/
theorem uniform_physicalSlices_of_prototypes (F : FrozenCapArray n ι a C)
    (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K)
    (t : ℝ) : UniformPhaseModel (physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) t) (80*K^2) :=
  F.uniform_physicalSlices_of_isolated hQ hK (F.uniformIsolatedSites_of_prototypes hK hModel) t

/-- Sufficiently wide ramps inherit two-sided corkscrews and chains
directly from the isolated predecessor prototypes. -/
theorem phase_geometry_of_uniform_prototypes (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i)) {K : ℝ} (hK : 3 ≤ K)
    (hwide : (4*F.radius/F.width)*((80*K^2+8)*(32*(80*K^2))) ≤ 1/(64*(80*K^2)^2))
    (hModel : ∀ i, UniformPhaseModel (upperHalfSpace n ∪ F.prototypes i) K) :
    TwoSidedPhaseBalls F.domain (1/(4*(80*K^2))) ∧
    ∀ ratio ≥ (1:ℝ), ∃ bound : ℕ, ∀ r > 0, ∀ x y : Ambient ((n+1)+1), dist x y ≤ ratio*r →
      (ball x r ⊆ F.domain → ball y r ⊆ F.domain →
        ∃ m ≤ bound, VariableClearedBallChain F.domain x y m) ∧
      (ball x r ⊆ (closure F.domain)ᶜ → ball y r ⊆ (closure F.domain)ᶜ →
        ∃ m ≤ bound, VariableClearedBallChain (closure F.domain)ᶜ x y m) :=
  F.phase_geometry_of_uniform_physicalSlices hR hQ (by nlinarith) hwide
    (F.uniform_physicalSlices_of_prototypes hQ hK hModel)

end FrozenCapArray

end ABG5
