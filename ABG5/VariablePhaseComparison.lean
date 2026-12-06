module

public import ABG5.CapArrays
public import ABG5.PhaseChains
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

namespace ABG5

open Set Metric Harmonic
open scoped Topology

section SliceCompanions

variable {n : ℕ} {ι : Type*}

private theorem closure_companion {E : Type*} [MetricSpace E] [ProperSpace E]
    {U V : Set E} {δ : ℝ} (h : ∀ x ∈ U, ∃ y ∈ V, dist x y ≤ δ)
    {x : E} (hx : x ∈ closure U) :
    ∃ y ∈ closure V, dist x y ≤ δ := by
  have hun : U.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨u, hu⟩ := hun
  obtain ⟨v, hv, _⟩ := h u hu
  obtain ⟨y, hy, hdist⟩ := exists_mem_closure_infDist_eq_dist ⟨v, hv⟩ x
  refine ⟨y, hy, ?_⟩
  rw [← hdist]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u', hu', hxu'⟩ := (Metric.mem_closure_iff.mp hx) ε hε
  obtain ⟨v', hv', huv⟩ := h u' hu'
  exact (infDist_le_dist_of_mem hv').trans (by linarith [dist_triangle x u' v'])

/-- Closed fluid slices move at speed at most the prototype radius, even
at amplitude zero, where all collapsed centers already lie in the flat
phase closure. -/
theorem physicalCapSlice_fluid_companion (H : Set (Ambient (n+1)))
    (c : ι → Ambient (n+1)) (K : ι → Set (Ambient (n+1))) {R a b : ℝ}
    (hR : 0 ≤ R) (hK : ∀ i v, v ∈ K i → ‖v‖ ≤ R)
    (hc : ∀ i, (K i).Nonempty → c i ∈ closure H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : Ambient (n+1)} (hx : x ∈ closure (physicalCapSlice H c K id a)) :
    ∃ y ∈ closure (physicalCapSlice H c K id b), dist x y ≤ R*|a-b| := by
  rw [physicalCapSlice_closure H c K id b hb hc]
  rw [physicalCapSlice_closure H c K id a ha hc] at hx
  refine closure_companion (fun u hu => ?_) hx
  obtain ⟨v, hv, hdist⟩ := cap_slice_transport H c K id hR (show (0:ℝ) ≤ 1 by norm_num) hK
    (fun y t => by simp only [id_eq, one_mul, le_rfl]) (y := a) (t := b) hu
  exact ⟨v, hv, by simpa only [mul_one, dist_comm] using hdist⟩

theorem frontier_in_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : IsOpen F) {x y : E} (hx : x ∈ F) (hy : y ∉ F) :
    ∃ z ∈ segment ℝ x y, z ∈ frontier F := by
  classical
  by_cases hyf : y ∈ frontier F
  · exact ⟨y, right_mem_segment ℝ x y, hyf⟩
  have hyi : y ∈ interior Fᶜ := by
    rw [interior_compl]
    exact fun hyc => hyf (by
      rw [frontier, hF.interior_eq]
      exact ⟨hyc, hy⟩)
  by_contra! h
  have hcover : segment ℝ x y ⊆ interior F ∪ interior Fᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun z hz hzf => h z hz hzf
  obtain ⟨z, _, hz₁, hz₂⟩ := (convex_segment x y (𝕜 := ℝ)).isPreconnected
    _ _ isOpen_interior isOpen_interior hcover
    ⟨x, left_mem_segment ℝ x y, by rwa [hF.interior_eq]⟩
    ⟨y, right_mem_segment ℝ x y, hyi⟩
  exact interior_subset hz₂ (interior_subset hz₁)

private theorem last_nonpos_on_segment {x y z : Ambient (n+1)}
    (hx : x (Fin.last n) ≤ 0) (hy : y (Fin.last n) ≤ 0)
    (hz : z ∈ segment ℝ x y) : z (Fin.last n) ≤ 0 := by
  obtain ⟨a, b, ha, hb, _, rfl⟩ := hz
  change a * x (Fin.last n) + b * y (Fin.last n) ≤ 0
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

private theorem height_abs_le_radius {v : Ambient (n+1)} {R : ℝ} (hv : ‖v‖ ≤ R) :
    |v (Fin.last n)| ≤ R :=
  ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le v (Fin.last n)).trans hv

/-- Transport of the closed complement of a homothetic cap slice. Only
the target footprints need be open and disjoint. A comparable-scale
move either stays in its target footprint or meets a wall; for a large
amplitude increase a vertical descent suffices. -/
theorem physicalCapSlice_solid_companion
    (c : ι → Ambient (n+1)) (K : ι → Set (Ambient (n+1))) (Q : ι → Set (Ambient n))
    {R a b : ℝ} (hR : 0 < R) (_ha : 0 ≤ a)
    (hK : ∀ i v, v ∈ K i → ‖v‖ ≤ R) (hc : ∀ i, c i (Fin.last n) = 0)
    (hQopen : ∀ i, IsOpen (Q i)) (hQdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i v, v ∈ K i → 0 < b → dropLast (c i + b • v) ∈ Q i)
    {x : Ambient (n+1)} (hx : x ∈ (physicalCapSlice (upperHalfSpace n) c K id a)ᶜ) :
    ∃ y ∈ (physicalCapSlice (upperHalfSpace n) c K id b)ᶜ,
      dist x y ≤ (4*R)*|a-b| := by
  classical
  let S := physicalCapSlice (upperHalfSpace n) c K id b
  by_cases hxb : x ∈ S
  swap
  · exact ⟨x, hxb, by rw [dist_self]; positivity⟩
  have hxheight : x (Fin.last n) ≤ 0 := le_of_not_gt (fun hx' => hx (Or.inl hx'))
  obtain ⟨hb, i, v, hv, hxeq⟩ := hxb.resolve_left (not_lt.mpr hxheight)
  change 0 < b at hb
  change x = c i + b • v at hxeq
  by_cases hlarge : 2*a < b
  · let y := down x (2*b*R)
    have hyheight : y (Fin.last n) < -(b*R) := by
      dsimp [y]
      rw [down_last]
      linarith [mul_pos hb hR]
    refine ⟨y, ?_, ?_⟩
    · intro hy
      rcases hy with hy | ⟨_, j, w, hw, heq⟩
      · exact (not_lt_of_ge (by linarith [mul_pos hb hR] : y (Fin.last n) ≤ 0)) hy
      · have he : y (Fin.last n) = b * w (Fin.last n) := by
          simp [heq, hc]
        have hlo : -R ≤ w (Fin.last n) := by
          linarith [neg_abs_le (w (Fin.last n)), height_abs_le_radius (hK j w hw)]
        linarith [mul_le_mul_of_nonneg_left hlo hb.le]
    · rw [dist_comm, down_dist _ _ (by positivity)]
      rw [abs_of_neg (by linarith : a-b < 0)]
      nlinarith
  have hspan : b ≤ 2*a := le_of_not_gt hlarge
  have ha' : 0 < a := by linarith
  let y := c i + (b/a) • (x-c i)
  have hyheight : y (Fin.last n) ≤ 0 := by
    have he : y (Fin.last n) = (b/a)*x (Fin.last n) := by
      simp [y, hc]
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb.le ha'.le) hxheight
  have hdy : dist x y ≤ (2*R)*|a-b| := by
    have he : x-y = (1-b/a) • (x-c i) := by
      dsimp [y]
      rw [sub_smul, one_smul, sub_add_eq_sub_sub]
    rw [dist_eq_norm, he, hxeq, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hb]
    have hfactor : |1-b/a| *b = (b/a)*|a-b| := by
      rw [show 1-b/a = (a-b)/a by field_simp, abs_div, abs_of_pos ha']
      ring
    rw [← mul_assoc, hfactor]
    have hquot : b/a ≤ 2 := (div_le_iff₀ ha').mpr (by linarith)
    calc
      _ ≤ (b/a)*|a-b| *R := mul_le_mul_of_nonneg_left (hK i v hv) (by positivity)
      _ = (b/a)*(|a-b| * R) := by ring
      _ ≤ 2*(|a-b| * R) := mul_le_mul_of_nonneg_right hquot (mul_nonneg (abs_nonneg _) hR.le)
      _ = (2*R)*|a-b| := by ring
  have hdy' : dist x y ≤ (4*R)*|a-b| := hdy.trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  let F := dropLast ⁻¹' Q i
  have hF : IsOpen F := (hQopen i).preimage (continuous_dropLast n)
  have hxF : x ∈ F := by
    change dropLast x ∈ Q i
    rw [hxeq]
    exact hsupp i v hv hb
  by_cases hyF : y ∈ F
  · refine ⟨y, ?_, hdy'⟩
    intro hy
    rcases hy with hy | ⟨_, j, w, hw, hyw⟩
    · exact (not_lt_of_ge hyheight) hy
    have hwy : y = c j + b • w := hyw
    have hj : j = i := by
      by_contra hj
      have hh := hsupp j w hw hb
      rw [← hwy] at hh
      exact Set.disjoint_left.mp (hQdis hj) hh hyF
    subst j
    have hsolve : x = c i + a • w := by
      have h := congrArg (fun u : Ambient (n+1) => (a/b) • (u-c i)) hwy
      calc
        x = c i + (a/b) • (y-c i) := by
          simp only [y, add_sub_cancel_left, smul_smul]
          rw [show a/b*(b/a) = 1 by field_simp, one_smul, add_sub_cancel]
        _ = c i + (a/b) • ((c i+b • w)-c i) := congrArg (c i + ·) h
        _ = c i + a • w := by rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb.ne']
    exact hx (Or.inr ⟨ha', i, w, hw, hsolve⟩)
  · obtain ⟨z, hz, hzf⟩ := frontier_in_segment hF hxF hyF
    have hdx : dist x z ≤ dist x y := by
      have hh : z ∈ closedBall x (dist x y) :=
        (convex_closedBall x (dist x y)).segment_subset (by simp) (by rw [mem_closedBall, dist_comm]) hz
      simpa only [dist_comm z x] using (show dist z x ≤ dist x y from hh)
    refine ⟨z, ?_, hdx.trans hdy'⟩
    intro hzS
    rcases hzS with hh | ⟨_, j, w, hw, heq⟩
    · exact (not_lt_of_ge (last_nonpos_on_segment hxheight hyheight hz)) hh
    have hmem : z ∈ dropLast ⁻¹' Q j := by
      change dropLast z ∈ Q j
      rw [show z = c j + b • w from heq]
      exact hsupp j w hw hb
    by_cases hij : i = j
    · subst j
      exact hzf.2 (by rw [hF.interior_eq]; exact hmem)
    · have hdis : Disjoint F (dropLast ⁻¹' Q j) :=
        Set.disjoint_left.mpr fun q hqi hqj => Set.disjoint_left.mp (hQdis hij) hqi hqj
      exact Set.disjoint_left.mp (hdis.closure_left ((hQopen j).preimage
        (continuous_dropLast n))) (frontier_subset_closure hzf) hmem

end SliceCompanions

section ChainTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem phase_ball_transfer {U V B : Set E} {z : E} {s δ : ℝ}
    (hnear : phaseNearOn Uᶜ Vᶜ B δ) (hV : ball z (s+δ) ⊆ V) (hB : ball z s ⊆ B) :
    ball z s ⊆ U := by
  intro p hp
  by_contra hpU
  obtain ⟨q, hq, hpq⟩ := hnear p (hB hp) hpU
  have hp' : dist p z < s := hp
  exact hq (hV (show dist q z < s+δ by linarith [dist_triangle q p z, dist_comm q p]))

/-- Refine each model chain link at its midpoint before moving it across
a phase comparison. This leaves clearance for the comparison error. -/
private theorem cleared_chain_transfer {U V : Set E} {x y z : E} {s δ ρ : ℝ} {N : ℕ}
    (hs : 0 < s) (hδ : δ ≤ s) (hz : dist x z + ((N:ℝ)+4)*s ≤ ρ)
    (hnear : phaseNearOn Uᶜ Vᶜ (ball z ρ) δ)
    (h : ClearedBallChain V x y s N) :
    ClearedBallChain U x y (s/2) (2*N) := by
  obtain ⟨f, hf₀, hfN, hstep, hball⟩ := h
  let g (i : ℕ) := if i % 2 = 0 then f (i/2) else midpoint ℝ (f (i/2)) (f (i/2+1))
  have hLeft (i : ℕ) (hi : i < N) :
      dist (midpoint ℝ (f i) (f (i+1))) (f i) ≤ s/2 := by
    have hh := hstep i hi
    rw [dist_midpoint_left]
    norm_num [Real.norm_eq_abs]
    linarith
  have hRight (i : ℕ) (hi : i < N) :
      dist (midpoint ℝ (f i) (f (i+1))) (f (i+1)) ≤ s/2 := by
    have hh := hstep i hi
    rw [dist_midpoint_right]
    norm_num [Real.norm_eq_abs]
    linarith
  have htravel (i : ℕ) (hi : i ≤ N) : dist (f i) z ≤ dist x z+(i:ℝ)*s := by
    induction i with
    | zero => simp [hf₀]
    | succ i ih =>
      have hin : i < N := Nat.lt_of_succ_le hi
      have hd := hstep i hin
      have he := ih hin.le
      push_cast
      linarith [dist_triangle (f (i+1)) (f i) z, dist_comm (f (i+1)) (f i)]
  have hclose (i : ℕ) (hi : i ≤ 2*N) : dist (g i) (f (i/2)) ≤ s/2 := by
    by_cases he : i % 2 = 0
    · simp [g, he, (half_pos hs).le]
    · simpa only [g, ite_eq_right he] using hLeft (i/2) (by omega : i/2 < N)
  refine ⟨g, by simp [g, hf₀], ?_, ?_, ?_⟩
  · have hh : (2*N)/2 = N := by omega
    have hm : (2*N)%2 = 0 := by omega
    simp [g, hh, hm, hfN]
  · intro i hi
    have hk : i/2 < N := by omega
    by_cases he : i % 2 = 0
    · have hnext : (i+1)%2 ≠ 0 := by omega
      have hdiv : (i+1)/2 = i/2 := by omega
      simpa only [g, ite_eq_left he, ite_eq_right hnext, hdiv,
        dist_comm (f (i/2)) (midpoint ℝ (f (i/2)) (f (i/2+1)))] using hLeft (i/2) hk
    · have hnext : (i+1)%2 = 0 := by omega
      have hdiv : (i+1)/2 = i/2+1 := by omega
      simpa only [g, ite_eq_right he, ite_eq_left hnext, hdiv] using hRight (i/2) hk
  · intro i hi
    have hk : i/2 ≤ N := by omega
    have hkreal : ((i/2 : ℕ):ℝ) ≤ N := Nat.cast_le.mpr hk
    have ht := htravel (i/2) hk
    have hnearz : dist (g i) z ≤ dist x z+((N:ℝ)+1)*s := by
      linarith [dist_triangle (g i) (f (i/2)) z, hclose i hi, mul_le_mul_of_nonneg_right hkreal hs.le]
    apply phase_ball_transfer hnear
    · refine (ball_subset_ball' ?_).trans (hball (i/2) hk)
      linarith [hclose i hi]
    · apply ball_subset_ball'
      linarith

end ChainTransport

section SweepComparison

variable {n : ℕ} {ι : Type*}

/-- The closed fluid of the sweep has exactly the closed physical slice
as its section. This includes amplitude-zero tips. -/
theorem sweptCap_closure_iff_slice_closure {m : ℕ} (H : Set (Ambient m))
    (c : ι → Ambient m) (K : ι → Set (Ambient m)) (p : ℝ → ℝ)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hK : ∀ i u, u ∈ K i → ‖u‖ ≤ R)
    (hc : ∀ i, (K i).Nonempty → c i ∈ closure H) (hp₀ : ∀ t, 0 ≤ p t)
    (hp : ∀ y t, |p y - p t| ≤ L*|y-t|) (x : Ambient (m+1)) :
    x ∈ closure (sweptCap H c K p) ↔
      dropLast x ∈ closure (physicalCapSlice H c K p (x (Fin.last m))) := by
  constructor
  · intro hx
    rw [physicalCapSlice_closure H c K p _ (hp₀ _) hc]
    exact capSlice_closure_tag H c K p hR hL hK hp
      (U := sweptCap H c K p)
      (by
        intro y hy
        rcases hy with hy | ⟨_, hy⟩
        · exact Or.inl hy
        · exact Or.inr hy) hx
  · intro hx
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨u, hu, hdu⟩ := hx ε hε
    refine ⟨atHeight u x, ?_, ?_⟩
    · change dropLast (atHeight u x) ∈ physicalCapSlice H c K p
        (atHeight u x (Fin.last m))
      rw [atHeight_drop, show atHeight u x (Fin.last m) = x (Fin.last m) by simp [atHeight]]
      exact hu
    · rw [dist_comm, atHeight_dist, dist_comm]
      exact hdu

private theorem slice_companions_lift {m : ℕ} (S : ℝ → Set (Ambient m))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s t, ∀ x ∈ S s, ∃ y ∈ S t, dist x y ≤ C*|s-t|)
    (z : Ambient (m+1)) (r : ℝ) :
    phaseNearOn {x | dropLast x ∈ S (x (Fin.last m))} (dropLast ⁻¹' S (z (Fin.last m)))
      (ball z r) (C*r) ∧
    phaseNearOn (dropLast ⁻¹' S (z (Fin.last m))) {x | dropLast x ∈ S (x (Fin.last m))}
      (ball z r) (C*r) := by
  have hheight (x : Ambient (m+1)) (hx : x ∈ ball z r) :
      |x (Fin.last m)-z (Fin.last m)| ≤ r :=
    (show |x (Fin.last m)-z (Fin.last m)| ≤ dist x z by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le x z (Fin.last m)).trans hx.le
  constructor
  · intro x hx hxs
    obtain ⟨y, hy, hd⟩ := h (x (Fin.last m)) (z (Fin.last m)) (dropLast x) hxs
    refine ⟨atHeight y x, show dropLast (atHeight y x) ∈ S (z (Fin.last m)) by
      rwa [atHeight_drop], ?_⟩
    rw [dist_comm, atHeight_dist, dist_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left (hheight x hx) hC)
  · intro x hx hxs
    obtain ⟨y, hy, hd⟩ := h (z (Fin.last m)) (x (Fin.last m)) (dropLast x) hxs
    refine ⟨atHeight y x, ?_, ?_⟩
    · change dropLast (atHeight y x) ∈ S (atHeight y x (Fin.last m))
      rwa [atHeight_drop, show atHeight y x (Fin.last m) = x (Fin.last m) by simp [atHeight]]
    · rw [dist_comm, atHeight_dist, dist_comm]
      rw [abs_sub_comm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (hheight x hx) hC)

private theorem center_mem_upper_closure {x : Ambient (n+1)} (hx : x (Fin.last n) = 0) :
    x ∈ closure (upperHalfSpace n) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨down x (-ε/2), ?_, ?_⟩
  · change 0 < down x (-ε/2) (Fin.last n)
    rw [down_last, hx]
    linarith
  · rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    simp [down, dropLast, abs_of_pos hε, Real.sqrt_sq (show 0 ≤ ε/2 by positivity)]
    linarith

namespace FrozenCapArray

/-- The whole straight product of the frozen physical slice through the
chosen transverse coordinate. -/
noncomputable def straightSlice {a C : ℝ} (F : FrozenCapArray n ι a C) (t : ℝ) :
    Set (Ambient ((n+1)+1)) :=
  dropLast ⁻¹' physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
    (capAmplitude F.lo F.hi F.width) t

/-- On a ball of radius `r` the actual variable-amplitude swept cap and
the straight slice model have bilateral closed-phase error at most
`(4 * radius / width) * r`. -/
theorem bilateral_straightSlice {a C : ℝ} (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i))
    (z : Ambient ((n+1)+1)) (r : ℝ) :
    BilateralPhaseComparison F.domain (F.straightSlice (z (Fin.last (n+1)))) (ball z r)
      ((4*F.radius/F.width)*r) := by
  let H := upperHalfSpace n
  let p := capAmplitude F.lo F.hi F.width
  let S := physicalCapSlice H F.centers F.prototypes p
  have hp₀ (t : ℝ) : 0 ≤ p t := le_max_right _ _
  have hC : 0 ≤ 4*F.radius/F.width := by positivity [F.width_pos]
  have hc (i : ι) (_ : (F.prototypes i).Nonempty) : F.centers i ∈ closure H :=
    center_mem_upper_closure (F.center_height i)
  have hampl (s t : ℝ) : |p s-p t| ≤ F.width⁻¹*|s-t| :=
    capAmplitude_lipschitz F.lo F.hi F.width_pos s t
  have hfluid (s t : ℝ) (x : Ambient (n+1)) (hx : x ∈ closure (S s)) :
      ∃ y ∈ closure (S t), dist x y ≤ (4*F.radius/F.width)*|s-t| := by
    obtain ⟨y, hy, hh⟩ := physicalCapSlice_fluid_companion H F.centers F.prototypes
      F.radius_nonneg F.prototype_radius hc (hp₀ s) (hp₀ t) hx
    refine ⟨y, hy, hh.trans ?_⟩
    have hm := mul_le_mul_of_nonneg_left (hampl s t) F.radius_nonneg
    have hs : F.radius*F.width⁻¹ ≤ 4*F.radius/F.width := by
      apply (le_div_iff₀ F.width_pos).mpr
      rw [mul_assoc, inv_mul_cancel₀ F.width_pos.ne', mul_one]
      linarith
    exact hm.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hsolid (s t : ℝ) (x : Ambient (n+1)) (hx : x ∈ (S s)ᶜ) :
      ∃ y ∈ (S t)ᶜ, dist x y ≤ (4*F.radius/F.width)*|s-t| := by
    obtain ⟨y, hy, hh⟩ := physicalCapSlice_solid_companion F.centers F.prototypes
      (F.footprint t) hR (hp₀ s) F.prototype_radius F.center_height (hQ t) (F.disjoint t)
      (fun i v hv hpt => F.supported t i _ ⟨hpt, v, hv, rfl⟩) hx
    refine ⟨y, hy, hh.trans ?_⟩
    calc
      _ ≤ (4*F.radius)*(F.width⁻¹*|s-t|) :=
        mul_le_mul_of_nonneg_left (hampl s t) (by positivity)
      _ = _ := by ring
  have hsweep : closure F.domain =
      {x | dropLast x ∈ closure (S (x (Fin.last (n+1))))} := by
    ext x
    exact sweptCap_closure_iff_slice_closure H F.centers F.prototypes p F.radius_nonneg
      (inv_nonneg.mpr F.width_pos.le) F.prototype_radius hc hp₀ hampl x
  have hprod : closure (F.straightSlice (z (Fin.last (n+1)))) =
      dropLast ⁻¹' closure (S (z (Fin.last (n+1)))) :=
    closure_basal_product _
  have hsweepSolid : F.domainᶜ = {x | dropLast x ∈ (S (x (Fin.last (n+1))))ᶜ} := rfl
  have hprodSolid : (F.straightSlice (z (Fin.last (n+1))))ᶜ =
      dropLast ⁻¹' (S (z (Fin.last (n+1))))ᶜ := rfl
  obtain ⟨hfluid₁, hfluid₂⟩ := slice_companions_lift (fun t => closure (S t)) hC hfluid z r
  obtain ⟨hsolid₁, hsolid₂⟩ := slice_companions_lift (fun t => (S t)ᶜ) hC hsolid z r
  exact ⟨by rw [hsweep, hprod]; exact hfluid₁, by rw [hsweep, hprod]; exact hfluid₂,
    by rw [hsweepSolid, hprodSolid]; exact hsolid₁,
    by rw [hsweepSolid, hprodSolid]; exact hsolid₂⟩

private theorem domain_nonempty {a C : ℝ} (F : FrozenCapArray n ι a C) :
    F.domain.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin ((n+1)+1) => (1:ℝ)), Or.inl ?_⟩
  change (0:ℝ) < 1
  exact zero_lt_one

private theorem exterior_nonempty {a C : ℝ} (F : FrozenCapArray n ι a C) :
    (closure F.domain)ᶜ.Nonempty := by
  let x : Ambient ((n+1)+1) := WithLp.toLp 2 (fun _ => -F.radius-1)
  refine ⟨x, ?_⟩
  intro hx
  have hclosed : IsClosed {u : Ambient ((n+1)+1) | -F.radius ≤ u (Fin.castSucc (Fin.last n))} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
  have hlow := closure_minimal (fun u hu => F.lower_coordinate u hu) hclosed hx
  change -F.radius ≤ -F.radius-1 at hlow
  linarith

/-- For sufficiently wide ramps, uniform straight-slice models give
two-sided corkscrews and chains at every separation ratio for the actual
swept domain. The model assumption is on every frozen straight slice. -/
theorem phase_geometry_of_uniform_straightSlices {a C : ℝ} (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i))
    {K : ℝ} (hK : 1 ≤ K)
    (hwide : (4*F.radius/F.width)*((K+3)*(32*K)) ≤ 1/(16*K^2))
    (hModels : ∀ t, UniformPhaseModel (F.straightSlice t) K) :
    TwoSidedPhaseBalls F.domain (1/(4*K)) ∧
    ∀ ratio ≥ (1:ℝ), ∃ bound : ℕ, ∀ r > 0, ∀ x y : Ambient ((n+1)+1), dist x y ≤ ratio*r →
      (ball x r ⊆ F.domain → ball y r ⊆ F.domain →
        ∃ m ≤ bound, VariableClearedBallChain F.domain x y m) ∧
      (ball x r ⊆ (closure F.domain)ᶜ → ball y r ⊆ (closure F.domain)ᶜ →
        ∃ m ≤ bound, VariableClearedBallChain (closure F.domain)ᶜ x y m) := by
  let M := (K+3)*(32*K)
  let ε := (4*F.radius/F.width)*M
  have hε : 0 ≤ ε := by dsimp [ε, M]; positivity [F.width_pos]
  apply two_sided_phase_geometry_of_local_models F.isOpen_domain F.domain_nonempty
    F.exterior_nonempty hK (le_rfl : (K+3)*(32*K) ≤ M) hε hwide
  intro z _ r _
  refine ⟨F.straightSlice (z (Fin.last (n+1))), hModels _, ?_⟩
  change BilateralPhaseComparison F.domain (F.straightSlice (z (Fin.last (n+1))))
    (ball z (M*r)) (ε*r)
  rw [show ε*r = (4*F.radius/F.width)*(M*r) by dsimp [ε]; ring]
  exact F.bilateral_straightSlice hR hQ z (M*r)

private theorem straightSlice_frontier_at {a C : ℝ} (F : FrozenCapArray n ι a C)
    (z : Ambient ((n+1)+1)) (hz : z ∈ frontier F.domain)
    (hS : IsOpen (physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) (z (Fin.last (n+1))))) :
    z ∈ frontier (F.straightSlice (z (Fin.last (n+1)))) := by
  let S := physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
    (capAmplitude F.lo F.hi F.width) (z (Fin.last (n+1)))
  have hAnchor : dropLast z ∈ frontier S :=
    sweptCap_frontier_tag (upperHalfSpace n) F.centers F.prototypes F.radius_nonneg
      F.prototype_radius (fun i _ => center_mem_upper_closure (F.center_height i))
      (isOpen_upperHalfSpace n) F.prototype_open F.lo F.hi F.width_pos hz
  change z ∈ frontier (dropLast ⁻¹' S)
  rw [frontier, closure_basal_product, (hS.preimage (continuous_dropLast (n+1))).interior_eq]
  rw [frontier, hS.interior_eq] at hAnchor
  exact hAnchor

private theorem projected_ball_subset {m : ℕ} {U : Set (Ambient m)} {x : Ambient (m+1)} {r : ℝ}
    (h : ball x r ⊆ dropLast ⁻¹' U) : ball (dropLast x) r ⊆ U := by
  intro y hy
  have hh : atHeight y x ∈ ball x r := by
    rw [mem_ball, atHeight_dist]
    exact hy
  have hmem := h hh
  change dropLast (atHeight y x) ∈ U at hmem
  rwa [atHeight_drop] at hmem

/-- Uniform models for the physical slices suffice. The chains are lifted
to each straight product, refined at their midpoints, and transferred
through the bilateral comparison. No uniform-curve hypothesis on the
products themselves is required. -/
theorem phase_geometry_of_uniform_physicalSlices {a C : ℝ} (F : FrozenCapArray n ι a C)
    (hR : 0 < F.radius) (hQ : ∀ t i, IsOpen (F.footprint t i))
    {K : ℝ} (hK : 1 ≤ K)
    (hwide : (4*F.radius/F.width)*((K+8)*(32*K)) ≤ 1/(64*K^2))
    (hModels : ∀ t, UniformPhaseModel (physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
      (capAmplitude F.lo F.hi F.width) t) K) :
    TwoSidedPhaseBalls F.domain (1/(4*K)) ∧
    ∀ ratio ≥ (1:ℝ), ∃ bound : ℕ, ∀ r > 0, ∀ x y : Ambient ((n+1)+1), dist x y ≤ ratio*r →
      (ball x r ⊆ F.domain → ball y r ⊆ F.domain →
        ∃ m ≤ bound, VariableClearedBallChain F.domain x y m) ∧
      (ball x r ⊆ (closure F.domain)ᶜ → ball y r ⊆ (closure F.domain)ᶜ →
        ∃ m ≤ bound, VariableClearedBallChain (closure F.domain)ᶜ x y m) := by
  let S := physicalCapSlice (upperHalfSpace n) F.centers F.prototypes
    (capAmplitude F.lo F.hi F.width)
  let A := 32*K
  let M := (K+8)*A
  let ε := (4*F.radius/F.width)*M
  let b := 1/(4*K)
  let N := ⌈64*K^3*A⌉₊
  let T := ⌈64*K^2*A⌉₊
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKsq : 1 ≤ K^2 := by nlinarith
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hM : A*4 ≤ M := by
    dsimp [M]
    linarith [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ K+8) (zero_le_one.trans hA)]
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have hAb : 8 ≤ A*b := by
    dsimp [A,b]
    have h : (32*K)*(1/(4*K)) = 8 := by field_simp; norm_num
    rw [h]
  have ht : 0 < T := Nat.ceil_pos.mpr (by positivity [zero_lt_one.trans_le hA])
  have hε₀ : 0 ≤ ε := by dsimp [ε,M]; positivity [F.width_pos, zero_lt_one.trans_le hA]
  have hε : ε ≤ 1/(64*K^2) := hwide
  have hεb : ε ≤ b := hε.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hεhalf : ε ≤ 1/2 := hε.trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 64*K^2))
  have hcmp (z : Ambient ((n+1)+1)) (r : ℝ) :
      BilateralPhaseComparison F.domain (F.straightSlice (z (Fin.last (n+1)))) (ball z (M*r))
        (ε*r) := by
    rw [show ε*r = (4*F.radius/F.width)*(M*r) by dsimp [ε]; ring]
    exact F.bilateral_straightSlice hR hQ z (M*r)
  have hballs : TwoSidedPhaseBalls F.domain b := by
    intro z hz r hr
    let t := z (Fin.last (n+1))
    let V := F.straightSlice t
    have hmodel := hModels t
    have hzV : z ∈ frontier V := F.straightSlice_frontier_at z hz hmodel.isOpen
    have hbModel : 0 < 1/K := by positivity
    have hbModel₁ : 1/K ≤ 1 := (div_le_iff₀ hKpos).mpr (by simpa using hK)
    obtain ⟨x, y, hx, hy⟩ :=
      (twoSidedPhaseBalls_basal_product hmodel.isOpen hbModel hbModel₁ hmodel.corkscrews) z hzV r hr
    have hδ : b*r+ε*r ≤ (1/K/2)*r := by
      have hh := mul_le_mul_of_nonneg_right hεb hr.le
      have he : (1/K/2)*r = 2*(b*r) := by dsimp [b]; ring
      linarith
    have hsmall : b*r ≤ (1/K/2)*r := by linarith [mul_nonneg hε₀ hr.le]
    have htest : ball z r ⊆ ball z (M*r) :=
      ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_right hM hr.le,
        mul_le_mul_of_nonneg_right hA hr.le])
    have h'_x := (ball_subset_ball hsmall).trans (hx.trans inter_subset_right)
    have h'_y := (ball_subset_ball hsmall).trans (hy.trans inter_subset_right)
    refine ⟨x, y, subset_inter (phase_ball_transfer (hcmp z r).solid
      ((ball_subset_ball hδ).trans (hx.trans inter_subset_left)) (h'_x.trans htest)) h'_x, ?_⟩
    refine subset_inter (phase_ball_transfer ?_
      ((ball_subset_ball hδ).trans (hy.trans inter_subset_left)) (h'_y.trans htest)) h'_y
    have hf : phaseNearOn (closure F.domain) (closure V) (ball z (M*r)) (ε*r) :=
      (hcmp z r).fluid
    simpa only [compl_compl, V, straightSlice, S, t] using hf
  have hfrontier := frontier_exterior_of_twoSidedPhaseBalls F.isOpen_domain hb hballs
  have hbounded {U : Set (Ambient ((n+1)+1))} {W : Set (Ambient (n+1))}
      (hcurve : UniformPhaseCurves W K)
      (z x y : Ambient ((n+1)+1)) (r : ℝ) (hr : 0 < r) (hxz : dist x z ≤ A*r)
      (hxy : dist x y ≤ A*r) (hx : ball x r ⊆ U) (hy : ball y r ⊆ U)
      (hnear : phaseNearOn Uᶜ (dropLast ⁻¹' W)ᶜ (ball z (M*r)) (ε*r))
      (hrev : phaseNearOn (dropLast ⁻¹' W)ᶜ Uᶜ (ball z (M*r)) (ε*r)) :
      ClearedBallChain U x y ((1/(128*K^2))*r) (2*(N+T)) := by
    let s := r/(64*K^2)
    have hs : 0 < s := by dsimp [s]; positivity
    have hsr : s ≤ r := by
      dsimp [s]
      apply (div_le_iff₀ (by positivity : 0 < 64*K^2)).mpr
      exact le_mul_of_one_le_right hr.le (by linarith)
    have hδ : ε*r ≤ s := by
      dsimp [s]
      rw [← one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right hε hr.le
    have hyz : dist y z ≤ 2*A*r := by linarith [dist_triangle y x z, dist_comm y x]
    have hend {p : Ambient ((n+1)+1)} (hp : ball p r ⊆ U) (hpz : dist p z ≤ 2*A*r) :
        ball (dropLast p) (r/2) ⊆ W := by
      apply projected_ball_subset
      apply phase_ball_transfer hrev
      · refine (ball_subset_ball ?_).trans hp
        have hh := mul_le_mul_of_nonneg_right hεhalf hr.le
        linarith
      · apply ball_subset_ball'
        have hh := mul_le_mul_of_nonneg_right hM hr.le
        have ha := mul_le_mul_of_nonneg_right hA hr.le
        linarith
    have hxW := hend hx (hxz.trans (by linarith [mul_nonneg (zero_le_one.trans hA) hr.le]))
    have hyW := hend hy hyz
    let nearSelf : phaseNearOn Wᶜ Wᶜ (ball (dropLast z) (((K+3)*(2*A))*(r/2))) (0*(r/2)) :=
      fun p _ hp => ⟨p, hp, by simp⟩
    have hN : 32*K^3*(2*A) ≤ (N:ℝ) := by
      have hh := Nat.le_ceil (64*K^3*A)
      dsimp [N]
      linarith
    have hA' : 1 ≤ 2*A := by linarith
    have he : (2*A)*(r/2) = A*r := by ring
    have horizontal : ClearedBallChain W (dropLast x) (dropLast y) s N := by
      have hh := clearedBallChain_of_local_comparison hA' hK
        (le_rfl : (K+3)*(2*A) ≤ (K+3)*(2*A)) (le_refl (0:ℝ))
        (show (0:ℝ) ≤ 1/(16*K^2) by positivity) (half_pos hr) hxW hyW
        (z := dropLast z)
        ((dropLast_dist_le _ _).trans (he.symm ▸ hxz))
        ((dropLast_dist_le _ _).trans (he.symm ▸ hxy)) nearSelf nearSelf hcurve hN
      convert hh using 1
      dsimp [s]
      ring
    have hT : A*r ≤ (T:ℝ)*s := by
      calc
        A*r = (64*K^2*A)*s := by dsimp [s]; field_simp
        _ ≤ (T:ℝ)*s := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hs.le
    have hheight : |x (Fin.last (n+1)) - y (Fin.last (n+1))| ≤ (T:ℝ)*s :=
      ((show |x (Fin.last (n+1)) - y (Fin.last (n+1))| ≤ dist x y by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x y (Fin.last (n+1))).trans hxy).trans hT
    have hproduct := clearedBallChain_basal_product hs ht hheight horizontal
    have hPad : dist x z + (((N+T:ℕ):ℝ)+4)*s ≤ M*r := by
      have hN' : (N:ℝ) ≤ 64*K^3*A+1 := (Nat.ceil_lt_add_one (by positivity [hApos] : 0 ≤ 64*K^3*A)).le
      have hT' : (T:ℝ) ≤ 64*K^2*A+1 := (Nat.ceil_lt_add_one (by positivity [hApos] : 0 ≤ 64*K^2*A)).le
      have hsum : (((N+T:ℕ):ℝ)+4)*s ≤ (64*K^3*A+64*K^2*A+6)*s := by
        apply mul_le_mul_of_nonneg_right _ hs.le
        push_cast
        linarith
      have hsumEq : (64*K^3*A+64*K^2*A+6)*s = (K+1)*A*r+6*s := by
        dsimp [s]
        field_simp
      rw [hsumEq] at hsum
      dsimp [M]
      linarith [mul_le_mul_of_nonneg_right hA hr.le]
    have hfinal := cleared_chain_transfer hs hδ hPad hnear hproduct
    convert hfinal using 1
    dsimp [s]
    ring
  let aperture := 1/(128*K^2)
  have hap : 0 < aperture := by dsimp [aperture]; positivity
  have hInterior : BoundedPhaseChainTest F.domain (frontier F.domain) A aperture (2*(N+T)) := by
    intro z _ r hr x y hxz hxy hx hy
    exact hbounded (hModels (z (Fin.last (n+1)))).fluid z x y r hr hxz hxy hx hy
      (hcmp z r).solid (hcmp z r).solid_rev
  have hExterior : BoundedPhaseChainTest (closure F.domain)ᶜ (frontier (closure F.domain)ᶜ)
      A aperture (2*(N+T)) := by
    intro z _ r hr x y hxz hxy hx hy
    have hV : (closure (F.straightSlice (z (Fin.last (n+1)))))ᶜ =
        dropLast ⁻¹' (closure (S (z (Fin.last (n+1)))))ᶜ := by
      change (closure (dropLast ⁻¹' S (z (Fin.last (n+1)))))ᶜ = _
      rw [closure_basal_product, preimage_compl]
    refine hbounded (hModels (z (Fin.last (n+1)))).exterior z x y r hr hxz hxy hx hy ?_ ?_
    · change phaseNearOn ((closure F.domain)ᶜ)ᶜ
        (dropLast ⁻¹' (closure (S (z (Fin.last (n+1)))))ᶜ)ᶜ (ball z (M*r)) (ε*r)
      rw [← hV, compl_compl, compl_compl]
      exact (hcmp z r).fluid
    · change phaseNearOn (dropLast ⁻¹' (closure (S (z (Fin.last (n+1)))))ᶜ)ᶜ
        ((closure F.domain)ᶜ)ᶜ (ball z (M*r)) (ε*r)
      rw [← hV, compl_compl, compl_compl]
      exact (hcmp z r).fluid_rev
  have hInteriorCork : ∀ z ∈ frontier F.domain, ∀ r > 0, ∃ x : Ambient ((n+1)+1),
      dist x z ≤ r ∧ ball x (b*r) ⊆ F.domain := by
    intro z hz r hr
    obtain ⟨x, _, hx, _⟩ := hballs z hz r hr
    exact ⟨x, ((hx (mem_ball_self (mul_pos hb hr))).2 : dist x z < r).le,
      hx.trans inter_subset_left⟩
  have hExteriorCork : ∀ z ∈ frontier (closure F.domain)ᶜ, ∀ r > 0, ∃ x : Ambient ((n+1)+1),
      dist x z ≤ r ∧ ball x (b*r) ⊆ (closure F.domain)ᶜ := by
    intro z hz r hr
    obtain ⟨_, x, _, hx⟩ := hballs z (hfrontier ▸ hz) r hr
    exact ⟨x, ((hx (mem_ball_self (mul_pos hb hr))).2 : dist x z < r).le,
      hx.trans inter_subset_left⟩
  refine ⟨hballs, ?_⟩
  intro ratio hratio
  have hU₀ : F.domainᶜ.Nonempty := F.exterior_nonempty.mono (compl_subset_compl.mpr subset_closure)
  have hU₁ : ((closure F.domain)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact F.domain_nonempty.mono subset_closure
  obtain ⟨m, hm⟩ := variable_chains_of_bounded_phase_test F.isOpen_domain hU₀ hb hb₁ hAb hap
    hInterior hInteriorCork ratio hratio
  obtain ⟨n, hn⟩ := variable_chains_of_bounded_phase_test isClosed_closure.isOpen_compl hU₁ hb hb₁ hAb hap
    hExterior hExteriorCork ratio hratio
  refine ⟨max m n, ?_⟩
  intro r hr x y hxy
  constructor
  · intro hx hy
    obtain ⟨L, hL, hchain⟩ := hm r hr x y hx hy hxy
    exact ⟨L, hL.trans (le_max_left _ _), hchain⟩
  · intro hx hy
    obtain ⟨L, hL, hchain⟩ := hn r hr x y hx hy hxy
    exact ⟨L, hL.trans (le_max_right _ _), hchain⟩

end FrozenCapArray
end SweepComparison

end ABG5
