module

public import ABG5.LocalReturnGeometry
import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite path with speed at most one in its own time interval. -/
private structure PhaseTravel (x y : E) (T : ℝ) where
  path : ℝ → E
  start : path 0 = x
  finish : path T = y
  speed : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → dist (path s) (path t) ≤ t - s

omit [NormedSpace ℝ E] in
private def PhaseTravel.join {x y z : E} {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (p : PhaseTravel x y S) (q : PhaseTravel y z T) :
    PhaseTravel x z (S+T) where
  path t := if t ≤ S then p.path t else q.path (t-S)
  start := by simp [hS, p.start]
  finish := by
    by_cases h : S+T ≤ S
    · have h₀ : T = 0 := by linarith
      simpa [h, h₀, p.finish, q.start] using (q.start.symm.trans (by simpa [h₀] using q.finish))
    · simpa [h] using q.finish
  speed s t hs hst ht := by
    by_cases hsc : s ≤ S
    · rw [ite_eq_left hsc]
      by_cases htc : t ≤ S
      · rw [ite_eq_left htc]
        exact p.speed s t hs hst htc
      · rw [ite_eq_right htc]
        have hp := p.speed s S hs hsc le_rfl
        have hq := q.speed 0 (t-S) le_rfl (by linarith) (by linarith)
        rw [p.finish] at hp
        rw [q.start] at hq
        linarith [dist_triangle (p.path s) y (q.path (t-S))]
    · have htc : ¬ t ≤ S := fun h ↦ hsc (hst.trans h)
      rw [ite_eq_right hsc, ite_eq_right htc]
      have h := q.speed (s-S) (t-S) (by linarith) (by linarith) (by linarith)
      linarith

omit [NormedSpace ℝ E] in
private theorem PhaseTravel.join_left {x y z : E} {S T : ℝ}
    {hS : 0 ≤ S} {hT : 0 ≤ T} {p : PhaseTravel x y S} {q : PhaseTravel y z T}
    {t : ℝ} (ht : t ≤ S) : (p.join hS hT q).path t = p.path t := by
  simp [PhaseTravel.join, ht]

omit [NormedSpace ℝ E] in
private theorem PhaseTravel.join_right {x y z : E} {S T : ℝ}
    {hS : 0 ≤ S} {hT : 0 ≤ T} {p : PhaseTravel x y S} {q : PhaseTravel y z T}
    {t : ℝ} (ht : S ≤ t) : (p.join hS hT q).path t = q.path (t-S) := by
  rcases eq_or_lt_of_le ht with rfl | h
  · simp [PhaseTravel.join, p.finish, q.start]
  · simp [PhaseTravel.join, h.not_ge]

omit [NormedSpace ℝ E] in
private def PhaseTravel.reverse {x y : E} {T : ℝ} (p : PhaseTravel x y T) :
    PhaseTravel y x T where
  path t := p.path (T-t)
  start := by simpa using p.finish
  finish := by simpa using p.start
  speed s t hs hst ht := by
    have h := p.speed (T-t) (T-s) (by linarith) (by linarith) (by linarith)
    rw [dist_comm]
    linarith

private def phaseSegment {x y : E} {r : ℝ} (hr : 0 < r) (hd : dist x y ≤ r) :
    PhaseTravel x y r where
  path t := AffineMap.lineMap x y (t/r)
  start := by simp
  finish := by simp [hr.ne']
  speed s t hs hst ht := by
    rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact (mul_le_mul_of_nonneg_left hd (div_nonneg (sub_nonneg.mpr hst) hr.le)).trans
      (le_of_eq (by field_simp))

private theorem phaseSegment_clearance {x y : E} {r : ℝ} (hr : 0 < r) (hd : dist x y ≤ r)
    {U : Set E} (hx : ball x (4*r) ⊆ U) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ball ((phaseSegment hr hd).path t) (3*r) ⊆ U := by
  refine (ball_subset_ball' ?_).trans hx
  have h := (phaseSegment hr hd).speed 0 t le_rfl ht.1 ht.2
  rw [(phaseSegment hr hd).start, dist_comm, sub_zero] at h
  linarith [ht.2]

/-- Each equal-radius chain becomes a unit-speed polygonal path with
clearance three times the step scale. Repeated centers are allowed. -/
private theorem ClearedBallChain.phaseTravel {U : Set E} {x y : E} {r : ℝ} {N : ℕ}
    (hr : 0 < r) (hchain : ClearedBallChain U x y r N) :
    ∃ p : PhaseTravel x y ((N:ℝ)*r), ∀ t ∈ Icc (0:ℝ) ((N:ℝ)*r),
      ball (p.path t) (3*r) ⊆ U := by
  obtain ⟨f, rfl, rfl, hstep, hball⟩ := hchain
  induction N with
  | zero =>
    refine ⟨⟨fun _ => f 0, rfl, rfl, fun s t _ hst _ => by simpa using sub_nonneg.mpr hst⟩, ?_⟩
    exact fun _ _ => (ball_subset_ball (by linarith)).trans (hball 0 le_rfl)
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hball i (Nat.le_succ_of_le hi))
    let q := phaseSegment hr (hstep N (Nat.lt_succ_self _))
    have hN : 0 ≤ (N:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.le
    have hlen : (↑(N+1):ℝ)*r = (N:ℝ)*r+r := by push_cast; ring
    rw [hlen]
    refine ⟨p.join hN hr.le q, ?_⟩
    intro t ht
    by_cases h : t ≤ (N:ℝ)*r
    · rw [PhaseTravel.join_left h]
      exact hp t ⟨ht.1,h⟩
    · rw [PhaseTravel.join_right (le_of_not_ge h)]
      exact phaseSegment_clearance hr _ (hball N (Nat.le_succ _))
        ⟨by linarith, by linarith [ht.2]⟩

private theorem timed_dyadic_corkscrews {U S : Set E} {A a aperture : ℝ} {N : ℕ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a) (hap : 0 < aperture)
    (hchain : BoundedPhaseChainTest U S A aperture N)
    (hcork : ∀ z ∈ S, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ U)
    {x z : E} (hz : z ∈ S) {ρ : ℝ} (hρ : 0 < ρ)
    (hxz : dist x z ≤ ρ) (hx : ball x ρ ⊆ U) (j : ℕ) :
    let scale := (2:ℝ)^j*ρ
    let T := (N:ℝ)*(aperture*(a*scale))
    ∃ y : E, dist y z ≤ scale ∧ ball y (a*scale) ⊆ U ∧
      ∃ p : PhaseTravel x y T, ∀ t ∈ Icc (0:ℝ) T, ball (p.path t) (t/((N:ℝ)+1)) ⊆ U := by
  let scale (i : ℕ) := (2:ℝ)^i*ρ
  let step (i : ℕ) := aperture*(a*scale i)
  let time (i : ℕ) := (N:ℝ)*step i
  have hscale (i : ℕ) : 0 < scale i := mul_pos (pow_pos (by norm_num) _) hρ
  have hstep (i : ℕ) : 0 < step i := mul_pos hap (mul_pos ha (hscale i))
  have htime (i : ℕ) : 0 ≤ time i := mul_nonneg (Nat.cast_nonneg _) (hstep i).le
  have hscale₀ : scale 0 = ρ := by simp [scale]
  have hscale₂ (i : ℕ) : scale (i+1) = 2*scale i := by dsimp [scale]; rw [pow_succ']; ring
  choose y hdist hball using fun i => hcork z hz (scale i) (hscale i)
  have hmul (r : ℝ) (hr : 0 ≤ r) : 8*r ≤ A*(a*r) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hA hr
  have hinit : ClearedBallChain U x (y 0) (step 0) N := by
    have hsep := dist_triangle x z (y 0)
    rw [dist_comm z] at hsep
    have hy := hdist 0
    rw [hscale₀] at hy
    exact hchain z hz _ (mul_pos ha (hscale 0)) x (y 0)
      (by rw [hscale₀]; linarith [hmul ρ hρ.le])
      (by rw [hscale₀]; linarith [hmul ρ hρ.le])
      ((ball_subset_ball (by rw [hscale₀]; exact mul_le_of_le_one_left hρ.le ha₁)).trans hx)
      (hball 0)
  have hlinks (i : ℕ) : ClearedBallChain U (y i) (y (i+1)) (step i) N := by
    have hsep := dist_triangle (y i) z (y (i+1))
    rw [dist_comm z] at hsep
    have hy := hdist (i+1)
    rw [hscale₂] at hy
    have hbig : 3*scale i ≤ A*(a*scale i) :=
      (by linarith [(hscale i).le] : 3*scale i ≤ 8*scale i).trans (hmul _ (hscale i).le)
    have hs₁ : dist (y i) z ≤ 3*scale i := by linarith only [hdist i, (hscale i).le]
    have hs₂ : dist (y i) (y (i+1)) ≤ 3*scale i := by linarith only [hsep, hy, hdist i]
    exact hchain z hz _ (mul_pos ha (hscale i)) _ _
      (hs₁.trans hbig) (hs₂.trans hbig)
      (hball i)
      ((ball_subset_ball (mul_le_mul_of_nonneg_left (by rw [hscale₂]; linarith [(hscale i).le]) ha.le)).trans
        (hball (i+1)))
  have hare (i : ℕ) (t : ℝ) (ht : t ≤ time i + time i) :
      t/((N:ℝ)+1) ≤ 3*step i := by
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr
    dsimp [time] at ht
    nlinarith [(hstep i).le, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (hstep i).le]
  have htravel (i : ℕ) : ∃ p : PhaseTravel x (y i) (time i),
      ∀ t ∈ Icc (0:ℝ) (time i), ball (p.path t) (t/((N:ℝ)+1)) ⊆ U := by
    induction i with
    | zero =>
      obtain ⟨p, hp⟩ := hinit.phaseTravel (hstep 0)
      exact ⟨p, fun t ht => (ball_subset_ball (hare 0 t (by linarith [ht.2, htime 0]))).trans (hp t ht)⟩
    | succ i ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, hq⟩ := (hlinks i).phaseTravel (hstep i)
      have he : time (i+1) = time i + time i := by dsimp [time, step]; rw [hscale₂]; ring
      rw [he]
      refine ⟨p.join (htime i) (htime i) q, ?_⟩
      intro t ht
      by_cases ht' : t ≤ time i
      · rw [PhaseTravel.join_left ht']
        exact hp t ⟨ht.1,ht'⟩
      · have hu := le_of_not_ge ht'
        rw [PhaseTravel.join_right hu]
        exact (ball_subset_ball (hare i t ht.2)).trans (hq _ ⟨by linarith, by linarith [ht.2]⟩)
  exact ⟨y j, hdist j, hball j, htravel j⟩

omit [NormedSpace ℝ E] in
private theorem phase_ball_infDist {U : Set E} {x : E} : ball x (infDist x Uᶜ) ⊆ U := by
  intro p hp
  by_contra hn
  have h : dist p x < infDist x Uᶜ := hp
  rw [dist_comm] at h
  exact h.not_ge (infDist_le_dist_of_mem hn)

private theorem phase_nearest_frontier [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {x : E} (hx : x ∈ U) :
    ∃ z ∈ frontier U, dist x z = infDist x Uᶜ := by
  obtain ⟨y, hy, hdist⟩ := hU.isClosed_compl.exists_infDist_eq_dist hne x
  have hd : 0 < infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hy' : y ∈ closure U := by
    apply closure_mono (phase_ball_infDist (U := U) (x := x))
    rw [closure_ball x hd.ne', mem_closedBall, dist_comm, hdist]
  exact ⟨y, ⟨hy', by simpa only [hU.interior_eq, mem_compl_iff] using hy⟩, hdist.symm⟩

omit [NormedSpace ℝ E] in
private theorem PhaseTravel.to_uniform {U : Set E} {x y : E} {T C B : ℝ}
    (hB : 0 < B) (hBC : B ≤ C) (hT : 0 < T) (hTC : T ≤ C*dist x y)
    (p : PhaseTravel x y T)
    (hp : ∀ t ∈ Icc (0:ℝ) T, ball (p.path t) (min t (T-t)/B) ⊆ U) :
    ∃ q : ℝ → E, q 0 = x ∧ q 1 = y ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (q s) (q t) ≤ C*dist x y*|s-t|) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ball (q t) (min t (1-t)*dist x y/C) ⊆ U := by
  have hscale (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*T ∈ Icc 0 T :=
    ⟨mul_nonneg ht.1 hT.le, mul_le_of_le_one_left hT.le ht.2⟩
  have hdist := p.speed 0 T le_rfl hT.le le_rfl
  rw [p.start, p.finish, sub_zero] at hdist
  refine ⟨fun t ↦ p.path (t*T), by simpa using p.start, by simpa using p.finish, ?_, ?_⟩
  · have ordered (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
        (hst : s ≤ t) : dist (p.path (s*T)) (p.path (t*T)) ≤ C*dist x y*|s-t| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      refine (p.speed _ _ (hscale _ hs).1 (mul_le_mul_of_nonneg_right hst hT.le) (hscale _ ht).2).trans ?_
      calc
        t*T-s*T = T*(t-s) := by ring
        _ ≤ C*dist x y*(t-s) := mul_le_mul_of_nonneg_right hTC (sub_nonneg.mpr hst)
    intro s hs t ht
    rcases le_total s t with h | h
    · exact ordered s t hs ht h
    · simpa only [dist_comm (p.path (t*T)), abs_sub_comm t s] using ordered t s ht hs h
  · intro t ht
    refine (ball_subset_ball ?_).trans (hp _ (hscale _ ht))
    have hmin : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
    rw [show T-t*T = (1-t)*T by ring, ← min_mul_of_nonneg _ _ hT.le]
    exact (div_le_div_of_nonneg_left (mul_nonneg hmin dist_nonneg) hB hBC).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hmin) hB.le)

/-- A fixed-ratio chain test and corkscrews give global uniform curves.
Dyadic links get time proportional to their physical scale. The accumulated
time is geometric, which controls both speed and distance to the boundary. -/
theorem uniformPhaseCurves_of_bounded_phase_test [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {A a aperture L : ℝ} {N : ℕ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 8 ≤ A*a) (hap : 0 < aperture)
    (hLN : (N:ℝ)+1 ≤ L) (hL : 20*(N:ℝ)*aperture*a ≤ L)
    (hchain : BoundedPhaseChainTest U (frontier U) A aperture N)
    (hcork : ∀ z ∈ frontier U, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ U) :
    UniformPhaseCurves U L := by
  intro x hx y hy
  by_cases heq : x = y
  · subst y
    refine ⟨fun _ => x, rfl, rfl, ?_, ?_⟩ <;> simp
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr heq
  let ρx := infDist x Uᶜ
  let ρy := infDist y Uᶜ
  have hρx : 0 < ρx := (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hx)
  have hρy : 0 < ρy := (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr hy)
  have hN₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hL₁ : 1 ≤ L := by linarith
  by_cases hfar : 4*d ≤ ρx ∧ 4*d ≤ ρy
  · let p := phaseSegment hd (le_refl d)
    refine p.to_uniform (B := 1) zero_lt_one hL₁ hd ?_ ?_
    · exact le_mul_of_one_le_left hd.le hL₁
    · intro t ht
      refine (ball_subset_ball ?_).trans
        (phaseSegment_clearance hd (le_refl d) ((ball_subset_ball hfar.1).trans phase_ball_infDist) ht)
      rw [div_one]
      linarith [min_le_left t (d-t), ht.2]
  obtain ⟨z₁, hz₁, hd₁⟩ := phase_nearest_frontier hU hne hx
  obtain ⟨z₂, hz₂, hd₂⟩ := phase_nearest_frontier hU hne hy
  have hLip : |ρx-ρy| ≤ d := by
    simpa only [ρx, ρy, d, Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitz_infDist_pt Uᶜ).dist_le_mul x y
  have hnear : ρx ≤ 5*d ∧ ρy ≤ 5*d := by
    have h₁ := (le_abs_self (ρx-ρy)).trans hLip
    have h₂ := (neg_le_abs (ρx-ρy)).trans hLip
    by_cases h : 4*d ≤ ρx
    · have hy' : ρy < 4*d := lt_of_not_ge (fun hy' => hfar ⟨h,hy'⟩)
      exact ⟨by linarith, by linarith⟩
    · have hx' := lt_of_not_ge h
      exact ⟨by linarith, by linarith⟩
  let R := 8*d
  have hR : 0 < R := by dsimp [R]; positivity
  have chooseScale (ρ : ℝ) (hρ : 0 < ρ) (hnear : ρ ≤ 5*d) :
      ∃ i : ℕ, (2:ℝ)^i*ρ ≤ R ∧ R/2 < (2:ℝ)^i*ρ := by
    have hle : ρ ≤ R := by dsimp [R]; linarith [hd.le]
    obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hρ).mpr (by simpa using hle)) (by norm_num : (1:ℝ) < 2)
    refine ⟨i, (le_div_iff₀ hρ).mp hi, ?_⟩
    have h := (div_lt_iff₀ hρ).mp hi'
    rw [pow_succ'] at h
    linarith
  obtain ⟨i, hiR, hiHalf⟩ := chooseScale ρx hρx hnear.1
  obtain ⟨j, hjR, hjHalf⟩ := chooseScale ρy hρy hnear.2
  obtain ⟨p₁, hp₁z, hp₁ball, p, hp⟩ :=
    timed_dyadic_corkscrews ha ha₁ hA hap hchain hcork hz₁ hρx hd₁.le phase_ball_infDist i
  obtain ⟨p₂, hp₂z, hp₂ball, q, hq⟩ :=
    timed_dyadic_corkscrews ha ha₁ hA hap hchain hcork hz₂ hρy hd₂.le phase_ball_infDist j
  have hsep : dist p₁ p₂ ≤ 4*R := by
    have hzsep : dist z₁ z₂ ≤ ρx+d+ρy := by
      linarith [dist_triangle z₁ x z₂, dist_triangle x y z₂, dist_comm z₁ x, hd₁, hd₂]
    dsimp [R] at *
    linarith [dist_triangle p₁ z₁ p₂, dist_triangle z₁ z₂ p₂, dist_comm z₂ p₂, hnear.1, hnear.2]
  have hAstep : 4*R ≤ A*(a*(R/2)) := by
    linarith [mul_le_mul_of_nonneg_right hA (half_pos hR).le]
  have hrstep : 0 < a*(R/2) := mul_pos ha (half_pos hR)
  let mainStep := aperture*(a*(R/2))
  have hmainStep : 0 < mainStep := mul_pos hap hrstep
  have hmain : ClearedBallChain U p₁ p₂ mainStep N := by
    refine hchain z₁ hz₁ _ hrstep p₁ p₂ (by linarith) (hsep.trans hAstep) ?_ ?_
    · exact (ball_subset_ball (mul_le_mul_of_nonneg_left hiHalf.le ha.le)).trans hp₁ball
    · exact (ball_subset_ball (mul_le_mul_of_nonneg_left hjHalf.le ha.le)).trans hp₂ball
  obtain ⟨m, hm⟩ := hmain.phaseTravel hmainStep
  let S := (N:ℝ)*(aperture*(a*((2:ℝ)^i*ρx)))
  let T := (N:ℝ)*mainStep
  let V := (N:ℝ)*(aperture*(a*((2:ℝ)^j*ρy)))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hT : 0 ≤ T := mul_nonneg hN₀ hmainStep.le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hcompare (r : ℝ) (hrR : r ≤ R) : (N:ℝ)*(aperture*(a*r)) ≤ 2*T := by
    calc
      _ ≤ (N:ℝ)*(aperture*(a*R)) := by gcongr
      _ = _ := by dsimp [T,mainStep]; ring
  have hSTV : S+T+V ≤ 5*T := by linarith [hcompare _ hiR, hcompare _ hjR]
  let first : PhaseTravel x p₂ (S+T) := p.join hS hT m
  let travel : PhaseTravel x y (S+T+V) := first.join (add_nonneg hS hT) hV q.reverse
  have hpos : 0 < S+T+V := by
    by_contra! h
    have hzero : S+T+V = 0 := by linarith
    exact heq (travel.start.symm.trans (hzero ▸ travel.finish))
  have hTc : S+T+V ≤ L*d := by
    calc
      _ ≤ 5*T := hSTV
      _ = (20*(N:ℝ)*aperture*a)*d := by dsimp [T,mainStep,R]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL hd.le
  have hNpos : 0 < (N:ℝ)+1 := by positivity
  refine travel.to_uniform hNpos hLN hpos hTc ?_
  intro t ht
  by_cases ht₁ : t ≤ S+T
  · change ball ((first.join (add_nonneg hS hT) hV q.reverse).path t) _ ⊆ U
    rw [PhaseTravel.join_left ht₁]
    by_cases ht₂ : t ≤ S
    · change ball ((p.join hS hT m).path t) _ ⊆ U
      rw [PhaseTravel.join_left ht₂]
      exact (ball_subset_ball (div_le_div_of_nonneg_right (min_le_left _ _) hNpos.le)).trans
        (hp t ⟨ht.1,ht₂⟩)
    · change ball ((p.join hS hT m).path t) _ ⊆ U
      have ht₂' := le_of_not_ge ht₂
      rw [PhaseTravel.join_right ht₂']
      refine (ball_subset_ball ?_).trans (hm (t-S) ⟨by linarith, by linarith⟩)
      apply (div_le_iff₀ hNpos).mpr
      have hmin : 2*min t (S+T+V-t) ≤ S+T+V := by
        linarith [min_le_left t (S+T+V-t), min_le_right t (S+T+V-t)]
      dsimp [T] at hSTV
      nlinarith [hmainStep.le]
  · have ht₁' := le_of_not_ge ht₁
    change ball ((first.join (add_nonneg hS hT) hV q.reverse).path t) _ ⊆ U
    rw [PhaseTravel.join_right ht₁']
    change ball (q.path (V-(t-(S+T)))) _ ⊆ U
    have he : V-(t-(S+T)) = S+T+V-t := by ring
    rw [he]
    exact (ball_subset_ball (div_le_div_of_nonneg_right (min_le_right _ _) hNpos.le)).trans
      (hq _ ⟨by linarith [ht.2], by linarith⟩)

/-- Local bilateral models at all boundary scales give a global model,
with one uniform constant for every domain with the given model budget. -/
theorem uniformPhaseModel_of_local_models [ProperSpace E]
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L ≥ (1:ℝ), ∀ {D : Set E}, IsOpen D → D.Nonempty → (closure D)ᶜ.Nonempty →
      (∀ z ∈ frontier D, ∀ r > 0, ∃ V : Set E,
        UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball z (M*r)) (ε*r)) →
      UniformPhaseModel D L := by
  let a := 1/(4*K)
  let aperture := 1/(32*K^2)
  let A := 32*K
  let N : ℕ := ⌈32*K^3*A⌉₊
  let L := max (4*K) (max ((N:ℝ)+1) (20*(N:ℝ)*aperture*a))
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have haA : 8 ≤ A*a := by
    have he : A*a = 8 := by dsimp [A,a]; field_simp; norm_num
    rw [he]
  have hap : 0 < aperture := by dsimp [aperture]; positivity
  have hN : 32*K^3*A ≤ (N:ℝ) := Nat.le_ceil _
  have hLk : 4*K ≤ L := le_max_left _ _
  have hLN : (N:ℝ)+1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 20*(N:ℝ)*aperture*a ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hM₁ : 1 ≤ M := by
    have h := mul_le_mul (by linarith : (1:ℝ) ≤ K+3) hA zero_le_one (by positivity)
    simpa only [one_mul] using h.trans hM
  have hεsmall : ε ≤ a := hεK.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  refine ⟨L, (by linarith : 1 ≤ 4*K).trans hLk, ?_⟩
  intro D hD hInside hOutside hcmp
  have hballs := twoSidedPhaseBalls_of_local_comparison hD hK hM₁ hε hεsmall hcmp
  have hfrontier := frontier_exterior_of_twoSidedPhaseBalls hD ha hballs
  have hsteps (z : E) (hz : z ∈ frontier D) (r : ℝ) (hr : 0 < r) (x y : E)
      (hxz : dist x z ≤ A*r) (hxy : dist x y ≤ A*r) :
      (ball x r ⊆ D → ball y r ⊆ D → ClearedBallChain D x y (aperture*r) N) ∧
      (ball x r ⊆ (closure D)ᶜ → ball y r ⊆ (closure D)ᶜ →
        ClearedBallChain (closure D)ᶜ x y (aperture*r) N) := by
    obtain ⟨V, hV, hcmp⟩ := hcmp z hz r hr
    have he : aperture*r = r/(32*K^2) := by dsimp [aperture]; ring
    rw [he]
    exact ⟨fun hx hy ↦ clearedBallChain_of_local_comparison hA hK hM hε hεK hr hx hy hxz hxy
        hcmp.solid hcmp.solid_rev hV.fluid hN,
      fun hx hy ↦ clearedBallChain_of_local_comparison hA hK hM hε hεK hr hx hy hxz hxy
        (by simpa only [compl_compl] using hcmp.fluid)
        (by simpa only [compl_compl] using hcmp.fluid_rev) hV.exterior hN⟩
  have hinteriorTest : BoundedPhaseChainTest D (frontier D) A aperture N :=
    fun z hz r hr x y hxz hxy => (hsteps z hz r hr x y hxz hxy).1
  have hexteriorTest : BoundedPhaseChainTest (closure D)ᶜ (frontier (closure D)ᶜ) A aperture N :=
    fun z hz r hr x y hxz hxy => (hsteps z (hfrontier ▸ hz) r hr x y hxz hxy).2
  have hinteriorBall : ∀ z ∈ frontier D, ∀ r > 0, ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ D := by
    intro z hz r hr
    obtain ⟨p, _, hp, _⟩ := hballs z hz r hr
    exact ⟨p, ((hp (mem_ball_self (mul_pos ha hr))).2 : dist p z < r).le, hp.trans inter_subset_left⟩
  have hexteriorBall : ∀ z ∈ frontier (closure D)ᶜ, ∀ r > 0,
      ∃ p : E, dist p z ≤ r ∧ ball p (a*r) ⊆ (closure D)ᶜ := by
    intro z hz r hr
    obtain ⟨_, p, _, hp⟩ := hballs z (hfrontier ▸ hz) r hr
    exact ⟨p, ((hp (mem_ball_self (mul_pos ha hr))).2 : dist p z < r).le, hp.trans inter_subset_left⟩
  have hInsideCompl : ((closure D)ᶜ)ᶜ.Nonempty := by simpa only [compl_compl] using hInside.mono subset_closure
  refine ⟨hD,
    uniformPhaseCurves_of_bounded_phase_test hD (hOutside.mono (compl_subset_compl.mpr subset_closure))
      ha ha₁ haA hap hLN hL hinteriorTest hinteriorBall,
    uniformPhaseCurves_of_bounded_phase_test isClosed_closure.isOpen_compl hInsideCompl
      ha ha₁ haA hap hLN hL hexteriorTest hexteriorBall, ?_⟩
  intro z hz r hr
  obtain ⟨p, q, hp, hq⟩ := hballs z hz r hr
  have hsmall := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity : 0 < 4*K) hLk) hr.le
  exact ⟨p, q, (ball_subset_ball hsmall).trans hp, (ball_subset_ball hsmall).trans hq⟩

/-- The outward phase model's upper half-space and finite lower bound
supply the nonempty phases in the global uniformization theorem. -/
theorem uniformPhaseModel_of_outward_models (n : ℕ)
    {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L ≥ (1:ℝ), ∀ {D : Set (Ambient (n+1))}, IsOpen D →
      OutwardPhaseModels n K M ε D → UniformPhaseModel D L := by
  obtain ⟨L, hL, hUniform⟩ := uniformPhaseModel_of_local_models (E := Ambient (n+1)) hK hM hε hεK
  refine ⟨L, hL, fun {D} hD hModels ↦ hUniform hD hModels.connected.nonempty ?_ hModels.localModels⟩
  obtain ⟨floor, hFloor⟩ := hModels.lower
  have hclosed : closure D ⊆ {x | floor ≤ planarHeight x} :=
    closure_minimal hFloor (isClosed_Ici.preimage continuous_planarHeight)
  refine ⟨horizontalLayer (floor-1) 0, fun hmem ↦ ?_⟩
  have hFloor' := hclosed hmem
  change floor ≤ planarHeight (horizontalLayer (floor-1) (0 : Ambient n)) at hFloor'
  rw [planarHeight, horizontalLayer_height] at hFloor'
  linarith

end

end ABG5
