module

public import ABG5.TiltedTerminalCoverage
public import Harmonic.VaryingDomains
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite affine arrangements on the terminal frontier

The Boolean rule for the open fluid is encoded by constancy on sign cells.
A strict exterior point at every small scale excludes a slit at a frontier
point where the active affine walls coincide.
-/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic Metric Set
open scoped InnerProductSpace

/-- A strict affine sublevel test, including constant predicates. -/
structure TerminalAffineTest (d : ℕ) where
  linear : Ambient d →L[ℝ] ℝ
  level : ℝ

namespace TerminalAffineTest

variable {d : ℕ}

/-- The signed affine value vanishes on the underlying hyperplane. -/
def eval (f : TerminalAffineTest d) (x : Ambient d) : ℝ := f.linear x - f.level

def wall (f : TerminalAffineTest d) : Set (Ambient d) := {x | f.eval x = 0}

def sign (f : TerminalAffineTest d) (x : Ambient d) : Ordering :=
  compare (f.eval x) 0

theorem continuous_eval (f : TerminalAffineTest d) : Continuous f.eval :=
  f.linear.continuous.sub continuous_const

theorem eval_eq_sub (f : TerminalAffineTest d) {x : Ambient d} (hx : x ∈ f.wall)
    (y : Ambient d) : f.eval y = f.linear (y - x) := by
  have h : f.linear x = f.level := sub_eq_zero.mp hx
  rw [eval, map_sub, h]

private theorem exists_linear_one {f : TerminalAffineTest d} (hf : f.linear ≠ 0) :
    ∃ v, f.linear v = 1 := by
  have hne : f.linear.toLinearMap ≠ 0 := by
    intro h
    apply hf
    ext v
    exact DFunLike.congr_fun h v
  have hm : (1 : ℝ) ∈ LinearMap.range f.linear.toLinearMap := by
    rw [Module.Dual.range_eq_top_of_ne_zero hne]
    trivial
  exact LinearMap.mem_range.mp hm

/-- Coincident hyperplanes give proportional sign tests, with the multiplier
allowed to have either orientation. -/
theorem eval_eq_mul_of_wall_eq {f g : TerminalAffineTest d} (hf : f.linear ≠ 0)
    (hfg : f.wall = g.wall) :
    ∃ a : ℝ, ∀ y, g.eval y = a * f.eval y := by
  obtain ⟨v, hv⟩ := exists_linear_one hf
  refine ⟨g.linear v, fun y => ?_⟩
  have hw : y - f.eval y • v ∈ f.wall := by
    change f.eval (y - f.eval y • v) = 0
    simp [eval, hv]
  have hg : y - f.eval y • v ∈ g.wall := hfg ▸ hw
  change g.eval (y - f.eval y • v) = 0 at hg
  simp only [eval, map_sub, map_smul, smul_eq_mul] at hg
  dsimp [eval]
  linear_combination hg

private theorem sign_eq_of_same_sign {f : TerminalAffineTest d} {x y : Ambient d}
    (hneg : f.eval x < 0 ↔ f.eval y < 0) (hpos : 0 < f.eval x ↔ 0 < f.eval y) :
    f.sign x = f.sign y := by
  rcases lt_trichotomy (f.eval x) 0 with h | h | h
  · exact (compare_lt_iff_lt.mpr h).trans (compare_lt_iff_lt.mpr (hneg.mp h)).symm
  · have he : f.eval y = 0 := le_antisymm
      (le_of_not_gt (fun hh => (hpos.mpr hh).ne' h))
      (le_of_not_gt (fun hh => (hneg.mpr hh).ne h))
    simp [sign, h, he]
  · exact (compare_gt_iff_gt.mpr h).trans (compare_gt_iff_gt.mpr (hpos.mp h)).symm

private theorem sign_eq_of_mul {f g : TerminalAffineTest d} {x y : Ambient d}
    (hxy : f.sign x = f.sign y) {a : ℝ} (h : ∀ u, g.eval u = a * f.eval u) :
    g.sign x = g.sign y := by
  have hn : f.eval x < 0 ↔ f.eval y < 0 := by
    rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, ← sign, ← sign, hxy]
  have hp : 0 < f.eval x ↔ 0 < f.eval y := by
    rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, ← sign, ← sign, hxy]
  apply sign_eq_of_same_sign <;> rw [h x, h y]
  · simp only [mul_neg_iff]
    simp only [hn, hp]
  · simp only [mul_pos_iff]
    simp only [hn, hp]

private theorem sign_eq_of_const {f : TerminalAffineTest d} (hf : f.linear = 0)
    (x y : Ambient d) : f.sign x = f.sign y := by
  simp [sign, eval, hf]

private theorem sign_eq_of_mem_wall {f : TerminalAffineTest d} {x y : Ambient d}
    (hx : x ∈ f.wall) (hy : y ∈ f.wall) : f.sign x = f.sign y := by
  change f.eval x = 0 at hx
  change f.eval y = 0 at hy
  simp [sign, hx, hy]

private theorem exists_two_sides {f : TerminalAffineTest d} (hf : f.linear ≠ 0)
    {z : Ambient d} (hz : z ∈ f.wall) {V : Set (Ambient d)} (hV : IsOpen V) (hzV : z ∈ V) :
    (∃ x ∈ V, f.eval x < 0) ∧ (∃ y ∈ V, 0 < f.eval y) := by
  obtain ⟨v, hv⟩ := exists_linear_one hf
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hzV
  let e := r / (‖v‖+1)
  have he : 0 < e := div_pos hr (by positivity)
  have hs : e * (‖v‖+1) = r := div_mul_cancel₀ _ (by positivity)
  have hv' : ‖e • v‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
    linarith only [hs, he]
  constructor
  · refine ⟨z - e • v, hrV ?_, ?_⟩
    · change dist (z - e • v) z < r
      rw [dist_eq_norm]
      convert hv' using 1
      rw [show z - e • v - z = -(e • v) by abel, norm_neg]
    · rw [eval_eq_sub f hz, show z - e • v - z = -(e • v) by abel]
      simpa [hv] using neg_neg_of_pos he
  · refine ⟨z + e • v, hrV ?_, ?_⟩
    · change dist (z + e • v) z < r
      rwa [dist_eq_norm, add_sub_cancel_left]
    · rw [eval_eq_sub f hz, add_sub_cancel_left]
      simpa [hv] using he

private theorem wall_eq_of_ker_eq {f g : TerminalAffineTest d} {z : Ambient d}
    (hf : z ∈ f.wall) (hg : z ∈ g.wall)
    (h : LinearMap.ker f.linear.toLinearMap = LinearMap.ker g.linear.toLinearMap) :
    f.wall = g.wall := by
  ext y
  change f.eval y = 0 ↔ g.eval y = 0
  rw [eval_eq_sub f hf, eval_eq_sub g hg]
  change y-z ∈ LinearMap.ker f.linear.toLinearMap ↔ y-z ∈ LinearMap.ker g.linear.toLinearMap
  rw [h]

/-- The intersection of distinct, nonparallel affine hyperplanes is a
terminal cut. Parallel or coincident pairs need no seam. -/
def intersectionCut (f g : TerminalAffineTest d) (hf : f.linear ≠ 0) (hg : g.linear ≠ 0)
    (hneq : f.wall ≠ g.wall) {z : Ambient d} (hzf : z ∈ f.wall) (hzg : z ∈ g.wall) :
    TerminalAffineCut d where
  direction := LinearMap.ker f.linear.toLinearMap ⊓ LinearMap.ker g.linear.toLinearMap
  anchor := z
  codim := by
    let F := LinearMap.ker f.linear.toLinearMap
    let G := LinearMap.ker g.linear.toLinearMap
    have hnF : f.linear.toLinearMap ≠ 0 := fun he => hf (by ext v; exact DFunLike.congr_fun he v)
    have hnG : g.linear.toLinearMap ≠ 0 := fun he => hg (by ext v; exact DFunLike.congr_fun he v)
    have hF : Module.finrank ℝ F + 1 = Module.finrank ℝ (Ambient d) :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hnF
    have hG : Module.finrank ℝ G + 1 = Module.finrank ℝ (Ambient d) :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hnG
    have hne : F ≠ G := fun hk => hneq (wall_eq_of_ker_eq hzf hzg hk)
    have hlt : F ⊓ G < F := by
      refine lt_of_le_of_ne inf_le_left (fun he => hne ?_)
      have hle : F ≤ G := he ▸ inf_le_right
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have hsum := Submodule.finrank_add_finrank_orthogonal (F ⊓ G)
    change 2 ≤ Module.finrank ℝ (F ⊓ G)ᗮ
    omega

theorem points_intersectionCut (f g : TerminalAffineTest d)
    (hf : f.linear ≠ 0) (hg : g.linear ≠ 0) (hneq : f.wall ≠ g.wall)
    {z : Ambient d} (hzf : z ∈ f.wall) (hzg : z ∈ g.wall) :
    (intersectionCut f g hf hg hneq hzf hzg).points = f.wall ∩ g.wall := by
  ext y
  change (f.linear (y-z) = 0 ∧ g.linear (y-z) = 0) ↔ (f.eval y = 0 ∧ g.eval y = 0)
  rw [eval_eq_sub f hzf, eval_eq_sub g hzg]

end TerminalAffineTest

variable {d : ℕ} {ι : Type*}

/-- A finite family of tests realizes the set if membership depends only on
its sign vector. Complements and weak inequalities are allowed. -/
def TerminalSignRealization (T : ι → TerminalAffineTest d) (D : Set (Ambient d)) : Prop :=
  ∀ x y, (∀ i, (T i).sign x = (T i).sign y) → (x ∈ D ↔ y ∈ D)

/-- The only pairs which give codimension-two exceptional cuts. -/
def TerminalSeamIndex (T : ι → TerminalAffineTest d) :=
  {p : ι × ι // (T p.1).linear ≠ 0 ∧ (T p.2).linear ≠ 0 ∧
    (T p.1).wall ≠ (T p.2).wall ∧ ((T p.1).wall ∩ (T p.2).wall).Nonempty}

instance [Finite ι] (T : ι → TerminalAffineTest d) : Finite (TerminalSeamIndex T) :=
  inferInstanceAs (Finite (Subtype _))

noncomputable instance [Fintype ι] (T : ι → TerminalAffineTest d) :
    Fintype (TerminalSeamIndex T) := Fintype.ofFinite _

/-- An actual affine extension for each pair which meets. -/
def terminalSeam (T : ι → TerminalAffineTest d) (p : TerminalSeamIndex T) :
    TerminalAffineCut d :=
  (T p.1.1).intersectionCut (T p.1.2) p.2.1 p.2.2.1 p.2.2.2.1
    p.2.2.2.2.choose_spec.1 p.2.2.2.2.choose_spec.2

theorem terminalSeam_points (T : ι → TerminalAffineTest d) (p : TerminalSeamIndex T) :
    (terminalSeam T p).points = (T p.1.1).wall ∩ (T p.1.2).wall :=
  (T p.1.1).points_intersectionCut _ _ _ _ _ _

private theorem wall_eq_of_avoids_seams {T : ι → TerminalAffineTest d} {z : Ambient d}
    (havoid : z ∉ ⋃ p, (terminalSeam T p).points) {i j : ι}
    (hi : (T i).linear ≠ 0) (hj : (T j).linear ≠ 0)
    (hzi : z ∈ (T i).wall) (hzj : z ∈ (T j).wall) :
    (T i).wall = (T j).wall := by
  by_contra hne
  let p : TerminalSeamIndex T := ⟨(i,j), hi, hj, hne, ⟨z, hzi, hzj⟩⟩
  apply havoid
  apply mem_iUnion.mpr
  refine ⟨p, ?_⟩
  rw [terminalSeam_points]
  exact ⟨hzi, hzj⟩

private def signNeighborhood (T : ι → TerminalAffineTest d) (z : Ambient d) :
    Set (Ambient d) :=
  ⋂ i, if (T i).eval z < 0 then {y | (T i).eval y < 0}
    else if 0 < (T i).eval z then {y | 0 < (T i).eval y} else univ

private theorem isOpen_signNeighborhood [Finite ι] (T : ι → TerminalAffineTest d)
    (z : Ambient d) : IsOpen (signNeighborhood T z) := by
  apply isOpen_iInter_of_finite
  intro i
  split_ifs
  · exact isOpen_lt (T i).continuous_eval continuous_const
  · exact isOpen_lt continuous_const (T i).continuous_eval
  · exact isOpen_univ

private theorem mem_signNeighborhood (T : ι → TerminalAffineTest d) (z : Ambient d) :
    z ∈ signNeighborhood T z := by
  refine mem_iInter.mpr fun i => ?_
  split_ifs with hn hp
  · exact hn
  · exact hp
  · trivial

private theorem sign_eq_of_mem_signNeighborhood {T : ι → TerminalAffineTest d}
    {z x : Ambient d} (hx : x ∈ signNeighborhood T z) {i : ι} (hi : z ∉ (T i).wall) :
    (T i).sign x = (T i).sign z := by
  have h := mem_iInter.mp hx i
  rcases lt_or_gt_of_ne hi with hn | hp
  · rw [ite_eq_left hn] at h
    exact (compare_lt_iff_lt.mpr h).trans (compare_lt_iff_lt.mpr hn).symm
  · rw [ite_eq_right hp.not_gt, ite_eq_left hp] at h
    exact (compare_gt_iff_gt.mpr h).trans (compare_gt_iff_gt.mpr hp).symm

private theorem signNeighborhood_same_sign_of_one_active {T : ι → TerminalAffineTest d}
    {z x y : Ambient d} (hx : x ∈ signNeighborhood T z) (hy : y ∈ signNeighborhood T z)
    (havoid : z ∉ ⋃ p, (terminalSeam T p).points)
    {i : ι} (hi : (T i).linear ≠ 0) (hzi : z ∈ (T i).wall)
    (hxy : (T i).sign x = (T i).sign y) :
    ∀ j, (T j).sign x = (T j).sign y := by
  intro j
  by_cases hj : (T j).linear = 0
  · exact TerminalAffineTest.sign_eq_of_const hj x y
  by_cases hzj : z ∈ (T j).wall
  · obtain ⟨a, ha⟩ := TerminalAffineTest.eval_eq_mul_of_wall_eq hi
      (wall_eq_of_avoids_seams havoid hi hj hzi hzj)
    exact TerminalAffineTest.sign_eq_of_mul hxy ha
  · exact (sign_eq_of_mem_signNeighborhood hx hzj).trans
      (sign_eq_of_mem_signNeighborhood hy hzj).symm

private theorem exists_active_wall [Finite ι] {T : ι → TerminalAffineTest d}
    {D : Set (Ambient d)} (hR : TerminalSignRealization T D) (hD : IsOpen D)
    {z : Ambient d} (hz : z ∈ frontier D) :
    ∃ i, (T i).linear ≠ 0 ∧ z ∈ (T i).wall := by
  by_contra! h
  rw [hD.frontier_eq] at hz
  obtain ⟨r, hr, hSubset⟩ := Metric.isOpen_iff.mp
    (isOpen_signNeighborhood T z) z (mem_signNeighborhood T z)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hz.1 r hr
  have hyN := hSubset (show y ∈ ball z r from by simpa [dist_comm] using hd)
  apply hz.2
  refine (hR y z (fun i => ?_)).mp hy
  by_cases hi : (T i).linear = 0
  · exact TerminalAffineTest.sign_eq_of_const hi y z
  · exact sign_eq_of_mem_signNeighborhood hyN (h i hi)

/-- The input corkscrew condition supplies strict exterior points in every
open neighborhood of a boundary point. -/
private theorem exists_strict_exterior_in_open {D V : Set (Ambient d)}
    (hC : HasExteriorCorkscrews D) {z : Ambient d} (hz : z ∈ frontier D)
    (hV : IsOpen V) (hzV : z ∈ V) : ∃ y ∈ V, y ∉ closure D := by
  obtain ⟨a, ha, h⟩ := hC
  obtain ⟨r₀, hr₀, hSmall⟩ := h z hz
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hzV
  let s := min (r/2) (r₀/2)
  have hs : 0 < s := lt_min (half_pos hr) (half_pos hr₀)
  obtain ⟨y, hy, hBall⟩ := hSmall s hs ((min_le_right _ _).trans_lt (half_lt_self hr₀))
  have hyV := hrV (show y ∈ ball z r from
    hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
  have hInt : ball y (a*s) ⊆ interior Dᶜ := interior_maximal hBall isOpen_ball
  rw [interior_compl] at hInt
  exact ⟨y, hyV, hInt (mem_ball_self (mul_pos ha hs))⟩

/-- A frontier point away from genuine intersections is locally exactly
one oriented halfspace on every active test through it. -/
private theorem terminal_signNeighborhood_halfspace_of_active [Finite ι] {T : ι → TerminalAffineTest d}
    {D : Set (Ambient d)} (hR : TerminalSignRealization T D) (hD : IsOpen D)
    (hC : HasExteriorCorkscrews D) {z : Ambient d} (hz : z ∈ frontier D)
    (havoid : z ∉ ⋃ p, (terminalSeam T p).points)
    {i : ι} (hi : (T i).linear ≠ 0) (hzi : z ∈ (T i).wall) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ signNeighborhood T z, (y ∈ D ↔ 0 < ε * (T i).eval y) := by
  let V := signNeighborhood T z
  let f := T i
  have hV : IsOpen V := isOpen_signNeighborhood T z
  have hzV : z ∈ V := mem_signNeighborhood T z
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z hzV
  obtain ⟨⟨p, hpV, hp⟩, ⟨q, hqV, hq⟩⟩ := TerminalAffineTest.exists_two_sides hi hzi hV hzV
  have hsame {x y : Ambient d} (hx : x ∈ V) (hy : y ∈ V) (hxy : f.sign x = f.sign y) :
      x ∈ D ↔ y ∈ D :=
    hR x y (signNeighborhood_same_sign_of_one_active hx hy havoid hi hzi hxy)
  have hwall {x : Ambient d} (hx : x ∈ V) (hxf : x ∈ f.wall) : x ∉ D :=
    fun hxD => (hD.frontier_eq ▸ hz).2
      ((hsame hx hzV (TerminalAffineTest.sign_eq_of_mem_wall hxf hzi)).mp hxD)
  have hpSide {x : Ambient d} (hx : x ∈ V) (hxf : f.eval x < 0) : x ∈ D ↔ p ∈ D :=
    hsame hx hpV ((compare_lt_iff_lt.mpr hxf).trans (compare_lt_iff_lt.mpr hp).symm)
  have hqSide {x : Ambient d} (hx : x ∈ V) (hxf : 0 < f.eval x) : x ∈ D ↔ q ∈ D :=
    hsame hx hqV ((compare_gt_iff_gt.mpr hxf).trans (compare_gt_iff_gt.mpr hq).symm)
  have hSome : p ∈ D ∨ q ∈ D := by
    obtain ⟨x, hxD, hdx⟩ :=
      Metric.mem_closure_iff.mp (frontier_subset_closure hz) r hr
    have hxV := hrV (show x ∈ ball z r from by simpa [dist_comm] using hdx)
    rcases lt_trichotomy (f.eval x) 0 with hn | he | hg
    · exact Or.inl ((hpSide hxV hn).mp hxD)
    · exact (hwall hxV he hxD).elim
    · exact Or.inr ((hqSide hxV hg).mp hxD)
  have hNotBoth : ¬ (p ∈ D ∧ q ∈ D) := by
    intro hBoth
    obtain ⟨x, hxV, hxN⟩ := exists_strict_exterior_in_open hC hz hV hzV
    rcases lt_trichotomy (f.eval x) 0 with hn | he | hg
    · exact hxN (subset_closure ((hpSide hxV hn).mpr hBoth.1))
    · let W := V ∩ (closure D)ᶜ
      obtain ⟨⟨y, hyW, hyn⟩, _⟩ := TerminalAffineTest.exists_two_sides hi he
        (hV.inter isClosed_closure.isOpen_compl) (show x ∈ W from ⟨hxV, hxN⟩)
      exact hyW.2 (subset_closure ((hpSide hyW.1 hyn).mpr hBoth.1))
    · exact hxN (subset_closure ((hqSide hxV hg).mpr hBoth.2))
  rcases hSome with hpD | hqD
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have hxV := hx
    change x ∈ D ↔ 0 < -1 * f.eval x
    rw [neg_one_mul, neg_pos]
    rcases lt_trichotomy (f.eval x) 0 with hn | he | hg
    · exact iff_of_true ((hpSide hxV hn).mpr hpD) hn
    · exact iff_of_false (hwall hxV he) (le_of_eq he.symm).not_gt
    · exact iff_of_false (fun hh => hNotBoth ⟨hpD, (hqSide hxV hg).mp hh⟩) hg.not_gt
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    have hxV := hx
    change x ∈ D ↔ 0 < 1 * f.eval x
    rw [one_mul]
    rcases lt_trichotomy (f.eval x) 0 with hn | he | hg
    · exact iff_of_false (fun hh => hNotBoth ⟨(hpSide hxV hn).mp hh, hqD⟩) hn.not_gt
    · exact iff_of_false (hwall hxV he) (le_of_eq he).not_gt
    · exact iff_of_true ((hqSide hxV hg).mpr hqD) hg

theorem terminal_local_halfspace_of_active [Finite ι] {T : ι → TerminalAffineTest d}
    {D : Set (Ambient d)} (hR : TerminalSignRealization T D) (hD : IsOpen D)
    (hC : HasExteriorCorkscrews D) {z : Ambient d} (hz : z ∈ frontier D)
    (havoid : z ∉ ⋃ p, (terminalSeam T p).points)
    {i : ι} (hi : (T i).linear ≠ 0) (hzi : z ∈ (T i).wall) :
    ∃ r : ℝ, 0 < r ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ ball z r, (y ∈ D ↔ 0 < ε * (T i).eval y) := by
  obtain ⟨ε, hε, hLocal⟩ :=
    terminal_signNeighborhood_halfspace_of_active hR hD hC hz havoid hi hzi
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp (isOpen_signNeighborhood T z) z
    (mem_signNeighborhood T z)
  exact ⟨r, hr, ε, hε, fun y hy => hLocal y (hrV hy)⟩

theorem terminal_local_halfspace [Finite ι] {T : ι → TerminalAffineTest d}
    {D : Set (Ambient d)} (hR : TerminalSignRealization T D) (hD : IsOpen D)
    (hC : HasExteriorCorkscrews D) {z : Ambient d} (hz : z ∈ frontier D)
    (havoid : z ∉ ⋃ p, (terminalSeam T p).points) :
    ∃ i, (T i).linear ≠ 0 ∧ z ∈ (T i).wall ∧
      ∃ r : ℝ, 0 < r ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ y ∈ ball z r, (y ∈ D ↔ 0 < ε * (T i).eval y) := by
  obtain ⟨i, hi, hzi⟩ := exists_active_wall hR hD hz
  exact ⟨i, hi, hzi, terminal_local_halfspace_of_active hR hD hC hz havoid hi hzi⟩


section Charts

variable {n : ℕ}

/-- Give an affine wall its chosen unit normal and flat physical coordinates. -/
theorem exists_oriented_wall_pose {f : TerminalAffineTest (n+1)}
    (hf : f.linear ≠ 0) {z : Ambient (n+1)} (hz : z ∈ f.wall)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ pose : Ambient (n+1) ≃ᵢ Ambient (n+1), ∃ c > (0 : ℝ),
      ∀ u, ε * f.eval (pose u) = c * u (Fin.last n) := by
  let g : Ambient (n+1) →L[ℝ] ℝ := ε • f.linear
  let w := (InnerProductSpace.toDual ℝ (Ambient (n+1))).symm g
  have hg : g ≠ 0 := smul_ne_zero hε hf
  have hw : w ≠ 0 := by
    intro h
    apply hg
    have hh := congrArg (InnerProductSpace.toDual ℝ (Ambient (n+1))) h
    simpa [w] using hh
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let e : Ambient (n+1) := EuclideanSpace.single (Fin.last n) 1
  let v : Ambient (n+1) := ‖w‖⁻¹ • w
  have hnorm : ‖e‖ = ‖v‖ := by
    simp [e, v, EuclideanSpace.single, PiLp.norm_single, norm_smul, hn.ne']
  let R := (ℝ ∙ (e-v))ᗮ.reflection
  have hR : R e = v := Submodule.reflection_sub hnorm
  have hw' : w = ‖w‖ • R e := by
    rw [hR]
    simp [v, smul_smul, hn.ne']
  let pose := R.toAffineIsometryEquiv.toIsometryEquiv.trans (IsometryEquiv.addLeft z)
  refine ⟨pose, ‖w‖, hn, fun u => ?_⟩
  have hpose : pose u = z + R u := rfl
  rw [f.eval_eq_sub hz, hpose, add_sub_cancel_left]
  change g (R u) = _
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Ambient (n+1))]
  change ⟪w, R u⟫_ℝ = _
  conv_lhs => rw [hw']
  rw [real_inner_smul_left, R.inner_map_map,
    show e = EuclideanSpace.single (Fin.last n) 1 from rfl, EuclideanSpace.inner_single_left]
  simp

private theorem resetFrameBasePoint_isometry :
    Isometry (@resetFrameBasePoint n) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [resetFrameBasePoint]

private theorem chartPatch_bounded {W : Set (Ambient (n+1))}
    (hW : Bornology.IsBounded W) (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    {S : Set (Ambient (n+1))} (hS : S ⊆ W) :
    Bornology.IsBounded ((pose ∘ resetFrameBasePoint) ⁻¹' S) := by
  let φ := pose ∘ @resetFrameBasePoint n
  have hφ : Isometry φ := pose.isometry.comp resetFrameBasePoint_isometry
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (φ 0)).mp hW
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨r, fun x hx => ?_⟩
  change dist x 0 ≤ r
  rw [← hφ.dist_eq]
  exact hr (hS hx)

private theorem exists_mem_compl_of_bounded_patch (hn : 0 < n) {S : Set (Ambient n)}
    (hS : Bornology.IsBounded S) : Sᶜ.Nonempty := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hS
  let i : Fin n := ⟨0, hn⟩
  refine ⟨EuclideanSpace.single i (|r|+1), fun hx => ?_⟩
  have h := hr _ hx
  simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < |r|+1)] at h
  linarith [le_abs_self r]

private theorem frontier_of_local_halfspace
    {f : TerminalAffineTest (n+1)} {D V : Set (Ambient (n+1))}
    (hD : IsOpen D) (hV : IsOpen V) (hf : f.linear ≠ 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hHalf : ∀ y ∈ V, (y ∈ D ↔ 0 < ε * f.eval y))
    {z : Ambient (n+1)} (hz : z ∈ V) (hwall : z ∈ f.wall) :
    z ∈ frontier D := by
  rw [hD.frontier_eq]
  refine ⟨?_, ?_⟩
  · apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨⟨x, hx, hn⟩, ⟨y, hy, hp⟩⟩ :=
      TerminalAffineTest.exists_two_sides hf hwall (hV.inter isOpen_ball)
        (show z ∈ V ∩ ball z δ from ⟨hz, mem_ball_self hδ⟩)
    rcases hε with rfl | rfl
    · exact ⟨y, (hHalf y hy.1).mpr (by simpa using hp), by simpa [dist_comm] using hy.2⟩
    · exact ⟨x, (hHalf x hx.1).mpr (by simp [hn]), by simpa [dist_comm] using hx.2⟩
  · intro hzD
    have h := (hHalf z hz).mp hzD
    change f.eval z = 0 at hwall
    simp [hwall] at h

/-- An active sign cell meets the frontier in the chosen open window, away
from pairwise seams. There are at most (3^{|iota|}) such cells. -/
def TerminalFacetIndex (T : ι → TerminalAffineTest (n+1)) (D W : Set (Ambient (n+1))) :=
  {σ : ι → Ordering // ∃ z ∈ frontier D ∩ W, z ∉ ⋃ p, (terminalSeam T p).points ∧
    ∀ i, (T i).sign z = σ i}

instance [Finite ι] (T : ι → TerminalAffineTest (n+1)) (D W : Set (Ambient (n+1))) :
    Finite (TerminalFacetIndex T D W) := inferInstanceAs (Finite (Subtype _))

noncomputable instance [Fintype ι] (T : ι → TerminalAffineTest (n+1)) (D W : Set (Ambient (n+1))) :
    Fintype (TerminalFacetIndex T D W) := Fintype.ofFinite _

private theorem same_sign_on_wall {T : ι → TerminalAffineTest (n+1)} {z y : Ambient (n+1)}
    (hy : y ∈ signNeighborhood T z) (havoid : z ∉ ⋃ p, (terminalSeam T p).points)
    {i : ι} (hi : (T i).linear ≠ 0) (hzi : z ∈ (T i).wall) (hyi : y ∈ (T i).wall) :
    ∀ j, (T j).sign y = (T j).sign z :=
  signNeighborhood_same_sign_of_one_active hy (mem_signNeighborhood T z) havoid hi hzi
    (TerminalAffineTest.sign_eq_of_mem_wall hyi hzi)

private theorem mem_signNeighborhood_of_same_sign {T : ι → TerminalAffineTest (n+1)}
    {z y : Ambient (n+1)} (h : ∀ j, (T j).sign y = (T j).sign z) :
    y ∈ signNeighborhood T z := by
  refine mem_iInter.mpr fun j => ?_
  split_ifs with hn hp
  · change (T j).eval y < 0
    exact compare_lt_iff_lt.mp ((h j).trans (compare_lt_iff_lt.mpr hn))
  · change 0 < (T j).eval y
    exact compare_gt_iff_gt.mp ((h j).trans (compare_gt_iff_gt.mpr hp))
  · trivial

private theorem on_wall_of_same_sign {f : TerminalAffineTest (n+1)} {z y : Ambient (n+1)}
    (hz : z ∈ f.wall) (h : f.sign y = f.sign z) : y ∈ f.wall := by
  change f.eval z = 0 at hz
  change f.eval y = 0
  exact compare_eq_iff_eq.mp (h.trans (compare_eq_iff_eq.mpr hz))

private theorem avoids_seams_of_same_sign {T : ι → TerminalAffineTest (n+1)}
    {z y : Ambient (n+1)} (havoid : z ∉ ⋃ p, (terminalSeam T p).points)
    (h : ∀ j, (T j).sign y = (T j).sign z) : y ∉ ⋃ p, (terminalSeam T p).points := by
  intro hy
  obtain ⟨p, hp⟩ := mem_iUnion.mp hy
  apply havoid
  refine mem_iUnion.mpr ⟨p, ?_⟩
  rw [terminalSeam_points] at hp ⊢
  exact ⟨on_wall_of_same_sign hp.1 (h p.1.1).symm,
    on_wall_of_same_sign hp.2 (h p.1.2).symm⟩

private theorem exists_chart_of_terminalFacet [Finite ι] (hn : 0 < n)
    {T : ι → TerminalAffineTest (n+1)} {D W : Set (Ambient (n+1))}
    (hR : TerminalSignRealization T D) (hD : IsOpen D) (hC : HasExteriorCorkscrews D)
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (p : TerminalFacetIndex T D W) :
    ∃ c : TiltedTerminalChart n, Bornology.IsBounded c.patch ∧
      c.physicalPatch = {z ∈ W | ∀ i, (T i).sign z = p.1 i} ∧
      c.physicalPatch ⊆ (frontier D ∩ W) \ ⋃ j, (terminalSeam T j).points ∧
      ∃ V : Set (Ambient (n+1)), IsOpen V ∧ c.physicalPatch ⊆ V ∧
        ∀ y ∈ V, (y ∈ D ↔ 0 < (c.pose.symm y) (Fin.last n)) := by
  obtain ⟨z, hz, havoid, hsign⟩ := p.2
  obtain ⟨i, hi, hzi⟩ := exists_active_wall hR hD hz.1
  obtain ⟨ε, hε, hHalf⟩ :=
    terminal_signNeighborhood_halfspace_of_active hR hD hC hz.1 havoid hi hzi
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨pose, a, ha, hPose⟩ := exists_oriented_wall_pose hi hzi hε₀
  let V := signNeighborhood T z
  let c₂ := (pose ∘ resetFrameBasePoint) ⁻¹' (V ∩ W)
  have hV : IsOpen V := isOpen_signNeighborhood T z
  have hcB := chartPatch_bounded hWb pose (inter_subset_right : V ∩ W ⊆ W)
  let c : TiltedTerminalChart n :=
    ⟨pose, c₂, (hV.inter hW).preimage
      (pose.continuous.comp resetFrameBasePoint_isometry.continuous),
      exists_mem_compl_of_bounded_patch hn hcB⟩
  have hWallPose {u : Ambient (n+1)} : pose u ∈ (T i).wall ↔ u (Fin.last n) = 0 := by
    change (T i).eval (pose u) = 0 ↔ u (Fin.last n) = 0
    have he := hPose u
    constructor
    · intro h
      rw [h, mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left ha.ne'
    · intro h
      rw [h, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hε₀
  have hCell : c.physicalPatch = {y ∈ W | ∀ j, (T j).sign y = p.1 j} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hy : pose (resetFrameBasePoint v) ∈ V ∩ W := hv
      have hyi : pose (resetFrameBasePoint v) ∈ (T i).wall := hWallPose.mpr (by simp [resetFrameBasePoint])
      exact ⟨hy.2, fun j => (same_sign_on_wall hy.1 havoid hi hzi hyi j).trans (hsign j)⟩
    · intro hy
      have hs : ∀ j, (T j).sign y = (T j).sign z := fun j => (hy.2 j).trans (hsign j).symm
      have hyi := on_wall_of_same_sign hzi (hs i)
      have hp : pose (pose.symm y) ∈ (T i).wall := by simpa using hyi
      have hy0 := resetFrameBasePoint_eq_of_height_zero _ (hWallPose.mp hp)
      refine ⟨dropLast (pose.symm y), ?_, ?_⟩
      · change pose (resetFrameBasePoint (dropLast (pose.symm y))) ∈ V ∩ W
        rw [hy0, pose.apply_symm_apply]
        exact ⟨mem_signNeighborhood_of_same_sign hs, hy.1⟩
      · change pose (resetFrameBasePoint (dropLast (pose.symm y))) = y
        rw [hy0, pose.apply_symm_apply]
  refine ⟨c, hcB, hCell, ?_, V, hV, ?_, ?_⟩
  · intro y hy
    rw [hCell] at hy
    have hs : ∀ j, (T j).sign y = (T j).sign z := fun j => (hy.2 j).trans (hsign j).symm
    have hyV := mem_signNeighborhood_of_same_sign hs
    exact ⟨⟨frontier_of_local_halfspace hD hV hi hε hHalf hyV
      (on_wall_of_same_sign hzi (hs i)), hy.1⟩, avoids_seams_of_same_sign havoid hs⟩
  · intro y hy
    rw [hCell] at hy
    exact mem_signNeighborhood_of_same_sign (fun j => (hy.2 j).trans (hsign j).symm)
  · intro y hy
    have he := hPose (pose.symm y)
    rw [pose.apply_symm_apply] at he
    change y ∈ D ↔ 0 < (pose.symm y) (Fin.last n)
    rw [hHalf y hy, he]
    exact mul_pos_iff_of_pos_left ha

/-- Finite marked atlas for the true frontier in an open bounded window.
The charts are entire clipped sign cells, pairwise disjoint, and carry a
positive inward coordinate on an open neighborhood of each marked patch.
The remaining frontier lies on the finite family of actual affine seams. -/
theorem exists_tiltedTerminal_atlas [Finite ι] (hn : 0 < n)
    {T : ι → TerminalAffineTest (n+1)} {D W : Set (Ambient (n+1))}
    (hR : TerminalSignRealization T D) (hD : IsOpen D) (hC : HasExteriorCorkscrews D)
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) :
    ∃ c : TerminalFacetIndex T D W → TiltedTerminalChart n,
      (∀ p, Bornology.IsBounded (c p).patch) ∧
      (∀ p, (c p).physicalPatch = {z ∈ W | ∀ i, (T i).sign z = p.1 i}) ∧
      Pairwise (fun p q => Disjoint (c p).physicalPatch (c q).physicalPatch) ∧
      (⋃ p, (c p).physicalPatch) = (frontier D ∩ W) \ ⋃ j, (terminalSeam T j).points ∧
      (∀ p, ∃ V : Set (Ambient (n+1)), IsOpen V ∧ (c p).physicalPatch ⊆ V ∧
        ∀ y ∈ V, (y ∈ D ↔ 0 < ((c p).pose.symm y) (Fin.last n))) := by
  choose c hb hc hsub horient using
    fun p => exists_chart_of_terminalFacet hn hR hD hC hW hWb p
  refine ⟨c, hb, hc, ?_, ?_, horient⟩
  · intro p q hpq
    rw [hc p, hc q]
    refine Set.disjoint_left.mpr fun x hx hy => hpq ?_
    apply Subtype.ext
    funext i
    exact (hx.2 i).symm.trans (hy.2 i)
  · apply Set.Subset.antisymm (iUnion_subset hsub)
    intro z hz
    let p : TerminalFacetIndex T D W := ⟨fun i => (T i).sign z, z, hz.1, hz.2, fun _ => rfl⟩
    refine mem_iUnion.mpr ⟨p, ?_⟩
    rw [hc p]
    exact ⟨hz.1.2, fun _ => rfl⟩

/-- The atlas provides the marking inclusion used by the tilted coverage
theorem on any aperture contained in the chosen open window. -/
theorem tiltedTerminal_marking_of_atlas {D W U : Set (Ambient (n+1))}
    {T : ι → TerminalAffineTest (n+1)}
    {c : TerminalFacetIndex T D W → TiltedTerminalChart n}
    (hU : U ⊆ W)
    (hCover : (⋃ p, (c p).physicalPatch) = (frontier D ∩ W) \ ⋃ j, (terminalSeam T j).points) :
    frontier D ∩ U ⊆ (⋃ p, (c p).physicalPatch) ∪ ⋃ j, (terminalSeam T j).points := by
  intro z hz
  by_cases h : z ∈ ⋃ j, (terminalSeam T j).points
  · exact Or.inr h
  · rw [hCover]
    exact Or.inl ⟨⟨hz.1, hU hz.2⟩, h⟩


/-- Inside the observation window, every relative boundary point of a
whole active sign cell lies on a genuine intersection of hyperplanes. -/
theorem terminalFacet_relativeBoundary_subset_seams [Finite ι]
    {T : ι → TerminalAffineTest (n+1)} {D W : Set (Ambient (n+1))}
    (hR : TerminalSignRealization T D) (hD : IsOpen D)
    (p : TerminalFacetIndex T D W) (c : TiltedTerminalChart n)
    (hc : c.physicalPatch = {z ∈ W | ∀ i, (T i).sign z = p.1 i})
    {v : Ambient n} (hv : v ∈ frontier c.patch)
    (hyW : c.pose (resetFrameBasePoint v) ∈ W) :
    c.pose (resetFrameBasePoint v) ∈ ⋃ j, (terminalSeam T j).points := by
  obtain ⟨z, hz, _, hsign⟩ := p.2
  obtain ⟨i, hi, hzi⟩ := exists_active_wall hR hD hz.1
  let y := c.pose (resetFrameBasePoint v)
  let Cell := {x ∈ W | ∀ j, (T j).sign x = p.1 j}
  have hyCl : y ∈ closure Cell := by
    have hCont : Continuous (c.pose ∘ @resetFrameBasePoint n) :=
      c.pose.continuous.comp resetFrameBasePoint_isometry.continuous
    change y ∈ closure {x ∈ W | ∀ j, (T j).sign x = p.1 j}
    rw [← hc]
    exact image_closure_subset_closure_image hCont
      ⟨v, frontier_subset_closure hv, rfl⟩
  rw [c.isOpen_patch.frontier_eq] at hv
  have hyNot : y ∉ Cell := by
    intro hy
    have hy' : y ∈ c.physicalPatch := hc.symm ▸ hy
    obtain ⟨u, hu, he⟩ := hy'
    have huv : u = v := resetFrameBasePoint_isometry.injective (c.pose.injective he)
    exact hv.2 (huv ▸ hu)
  have hyFalse : ¬ ∀ j, (T j).sign y = (T j).sign z := fun h =>
    hyNot ⟨hyW, fun j => (h j).trans (hsign j)⟩
  push Not at hyFalse
  obtain ⟨j,hj⟩ := hyFalse
  have preserve_wall (l : ι) (hzl : z ∈ (T l).wall) : y ∈ (T l).wall := by
    have hClosed : IsClosed (T l).wall := isClosed_eq (T l).continuous_eval continuous_const
    apply closure_minimal ?_ hClosed hyCl
    intro x hx
    exact on_wall_of_same_sign hzl ((hx.2 l).trans (hsign l).symm)
  have hyi := preserve_wall i hzi
  have hNz : z ∉ (T j).wall := fun h => hj
    (TerminalAffineTest.sign_eq_of_mem_wall (preserve_wall j h) h)
  have hNj : (T j).linear ≠ 0 := fun h => hj (TerminalAffineTest.sign_eq_of_const h y z)
  have hyj : y ∈ (T j).wall := by
    change (T j).eval y = 0
    rcases lt_or_gt_of_ne hNz with hn | hp
    · have hle : (T j).eval y ≤ 0 := by
        refine closure_minimal ?_ (isClosed_le (T j).continuous_eval continuous_const) hyCl
        intro x hx
        change (T j).eval x ≤ 0
        exact (compare_lt_iff_lt.mp ((hx.2 j).trans
          ((hsign j).symm.trans (compare_lt_iff_lt.mpr hn)))).le
      refine le_antisymm hle (le_of_not_gt (fun h => hj ?_))
      exact (compare_lt_iff_lt.mpr h).trans (compare_lt_iff_lt.mpr hn).symm
    · have hle : 0 ≤ (T j).eval y := by
        refine closure_minimal ?_ (isClosed_le continuous_const (T j).continuous_eval) hyCl
        intro x hx
        change 0 ≤ (T j).eval x
        exact (compare_gt_iff_gt.mp ((hx.2 j).trans
          ((hsign j).symm.trans (compare_gt_iff_gt.mpr hp)))).le
      refine le_antisymm (le_of_not_gt (fun h => hj ?_)) hle
      exact (compare_gt_iff_gt.mpr h).trans (compare_gt_iff_gt.mpr hp).symm
  have hneq : (T i).wall ≠ (T j).wall := fun h => hNz (h ▸ hzi)
  let q : TerminalSeamIndex T := ⟨(i,j), hi, hNj, hneq, y, hyi, hyj⟩
  refine mem_iUnion.mpr ⟨q, ?_⟩
  rw [terminalSeam_points]
  exact ⟨hyi, hyj⟩

end Charts

end

end ABG5
