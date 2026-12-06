module

public import ABG5.FrameTiling
public import ABG5.PhysicalTerminalTail
public import ABG5.FrameFlatResetSources

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

variable {d : ℕ}

def frameUnitOpenCube (d : ℕ) : Set (Ambient d) :=
  {p | ∀ i, 0 < p i ∧ p i < 1}

/-- The relative octadic Whitney rule for a raw frame cube. The minimum
level fixes the maximal relative side. -/
def FrameWhitneyMaximal (minLevel k : ℕ) (i : Grid d) (A : ℝ) : Prop :=
  ResetOctadicMaximal (fun p => infDist p (frameUnitOpenCube d)ᶜ) A minLevel k i

private theorem frameWhitneySide_antitone : Antitone resetOctadicSide := by
  intro k l h
  have hl : l = k + (l-k) := by omega
  rw [hl, resetOctadicSide, resetOctadicSide, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- If the admissibility cutoff is inactive at the immediate parent, the
rejected parent puts every point of the terminal cube near a coordinate
wall of the original unit cube. -/
theorem FrameWhitneyMaximal.near_unit_wall [NeZero d]
    {A : ℝ} (hA : 0 < A) {minLevel k : ℕ} {i : Grid d}
    (h : FrameWhitneyMaximal minLevel k i A) (hk : minLevel < k)
    {p : Ambient d} (hp : p ∈ resetOctadicCube k i) :
    p ∈ frameUnitOpenCube d ∧
      ∃ (j : Fin d) (v : ℝ), v ∈ ({0, 1} : Set ℝ) ∧
        |p j - v| < 8*(A+Real.sqrt d)*resetOctadicSide k := by
  have hpUnit : p ∈ frameUnitOpenCube d := by
    by_contra hu
    have hz : infDist p (frameUnitOpenCube d)ᶜ = 0 := infDist_zero_of_mem hu
    have hle := h.1.2 p hp
    change A * resetOctadicSide k ≤ infDist p (frameUnitOpenCube d)ᶜ at hle
    rw [hz] at hle
    exact (mul_pos hA (resetOctadicSide_pos k)).not_ge hle
  refine ⟨hpUnit, ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    let j := resetOctadicParent i
    have hsubset := resetOctadicCube_subset_parent k i
    have hNot : ¬ ResetOctadicAdmissible (fun p => infDist p (frameUnitOpenCube d)ᶜ)
        A minLevel k j :=
      fun hj => h.2 k (Nat.lt_succ_self k) j hj hsubset
    have hFail : ∃ y ∈ resetOctadicCube k j,
        infDist y (frameUnitOpenCube d)ᶜ < A*resetOctadicSide k := by
      by_contra! hAll
      exact hNot ⟨by omega, hAll⟩
    obtain ⟨y, hy, hyClear⟩ := hFail
    have hNear : infDist p (frameUnitOpenCube d)ᶜ <
        8*(A+Real.sqrt d)*resetOctadicSide (k+1) := by
      calc
        _ ≤ infDist y (frameUnitOpenCube d)ᶜ + dist p y := infDist_le_infDist_add_dist
        _ < (A+Real.sqrt d)*resetOctadicSide k := by
          linarith [resetOctadicCube_dist_le (hsubset hp) hy]
        _ = _ := by
          simp only [resetOctadicSide, pow_succ, show (8:ℝ)⁻¹ = 1/8 by norm_num]
          ring
    have hNonempty : ((frameUnitOpenCube d)ᶜ).Nonempty := by
      let i : Fin d := ⟨0, NeZero.pos d⟩
      exact ⟨0, fun h => lt_irrefl 0 (h i).1⟩
    obtain ⟨q, hq, hdist⟩ := (infDist_lt_iff hNonempty).mp hNear
    have hq' : ∃ j : Fin d, q j ≤ 0 ∨ 1 ≤ q j := by
      by_contra! hNo
      exact hq (fun j => ⟨hNo j |>.1, hNo j |>.2⟩)
    obtain ⟨j, hqj⟩ := hq'
    have hCoord := (PiLp.dist_apply_le p q j).trans_lt hdist
    rw [Real.dist_eq] at hCoord
    rcases hqj with hL | hU
    · refine ⟨j, 0, by simp, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (hL.trans (hpUnit j).1.le))] at hCoord
      rw [sub_zero, abs_of_pos (hpUnit j).1]
      linarith
    · refine ⟨j, 1, by simp, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ((hpUnit j).2.le.trans hU))] at hCoord
      rw [abs_of_neg (sub_neg.mpr (hpUnit j).2)]
      linarith

/-- Strictly below the cutoff side, a physical relative Whitney cell lies
within a fixed multiple of its side of a wall of the raw cube. -/
theorem FrameWhitneyMaximal.near_physical_wall [NeZero d]
    {A s u : ℝ} (hA : 0 < A) (hs : 0 < s) {minLevel k : ℕ} {i : Grid d}
    (h : FrameWhitneyMaximal minLevel k i A)
    (hu : s*resetOctadicSide k ≤ u) (hCap : u < s*resetOctadicSide minLevel)
    (c : Fin d → ℝ) {p : Ambient d} (hp : p ∈ resetOctadicCube k i) :
    ∃ j : Fin d, ∃ wall ∈ ({c j, c j+s} : Set ℝ),
      |(c j+s*p j)-wall| < 8*(A+Real.sqrt d)*u := by
  have hk : minLevel < k := by
    by_contra! hk
    exact (hu.trans_lt hCap).not_ge
      (mul_le_mul_of_nonneg_left (frameWhitneySide_antitone hk) hs.le)
  obtain ⟨_, j, v, hv, hDist⟩ := h.near_unit_wall hA hk hp
  refine ⟨j, c j+s*v, ?_, ?_⟩
  · rcases (mem_insert_iff.mp hv) with hv | hv
    · subst v; simp
    · have hv' : v = 1 := hv
      subst v; simp
  · calc
      |(c j+s*p j)-(c j+s*v)| = s * |p j-v| := by
        rw [show c j+s*p j-(c j+s*v) = s*(p j-v) by ring, abs_mul, abs_of_pos hs]
      _ < s*(8*(A+Real.sqrt d)*resetOctadicSide k) := mul_lt_mul_of_pos_left hDist hs
      _ ≤ 8*(A+Real.sqrt d)*u := by
        rw [show s*(8*(A+Real.sqrt d)*resetOctadicSide k) =
          8*(A+Real.sqrt d)*(s*resetOctadicSide k) by ring]
        exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- The physical base of an aligned relative site of a raw cube. -/
def frameWhitneyBase (c : Fin d → ℝ) (s : ℝ) (k : ℕ) (i : Grid d) : Set (Ambient d) :=
  (fun p : Ambient d => WithLp.toLp 2 c+s • p) '' resetOctadicCube k i

theorem FrameWhitneyMaximal.support_subset_raw_cube {a A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (b : Box (Fin d)) (hWidth : ∀ i, b.width i = s)
    {minLevel k : ℕ} {i : Grid d} (h : FrameWhitneyMaximal minLevel k i A) :
    resetDoublePyramid (frameWhitneyBase b.corner s k i) a ⊆ frameCylinder b := by
  intro x hx
  obtain ⟨p, hp, he⟩ := dropLast_mem_of_frameResetPyramid hx
  have hpUnit : p ∈ frameUnitOpenCube d := by
    by_contra hOut
    have hZero : infDist p (frameUnitOpenCube d)ᶜ = 0 := infDist_zero_of_mem hOut
    exact (mul_pos hA (resetOctadicSide_pos k)).not_ge ((h.1.2 p hp).trans_eq hZero)
  intro j
  have hProj := congrArg (fun p : Ambient d => p j) he
  change b.corner j+s*p j = x j.castSucc at hProj
  change b.corner j < x j.castSucc ∧ x j.castSucc < b.corner j+b.width j
  rw [← hProj, hWidth j]
  exact ⟨by linarith [mul_pos hs (hpUnit j).1],
    by linarith [mul_lt_mul_of_pos_left (hpUnit j).2 hs]⟩

theorem frameWhitneyBase_wall_le [NeZero d] (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (k : ℕ) (i : Grid d) {z : Ambient (d+1)}
    (hz : dropLast z ∈ frameWhitneyBase c s k i) :
    resetWall (frameWhitneyBase c s k i) z ≤ s*resetOctadicSide k := by
  obtain ⟨p, hp, hProj⟩ := hz
  let j : Fin d := ⟨0, NeZero.pos d⟩
  let a := s*(p j-(i j:ℝ)*resetOctadicSide k)
  let q := dropLast z - EuclideanSpace.single j a
  have hqj : q j = c j+s*((i j:ℝ)*resetOctadicSide k) := by
    have he := congrArg (fun q : Ambient d => q j) hProj
    change c j+s*p j = (dropLast z) j at he
    simp [q, PiLp.sub_apply, ← he, EuclideanSpace.single, a]
    ring
  have hOutside : q ∉ frameWhitneyBase c s k i := by
    rintro ⟨v, hv, hvq⟩
    have he := congrArg (fun q : Ambient d => q j) hvq
    change c j+s*v j = q j at he
    rw [hqj] at he
    have hlt := mul_lt_mul_of_pos_left (hv j).1 hs
    linarith
  calc
    _ ≤ dist (dropLast z) q := infDist_le_dist_of_mem hOutside
    _ = |a| := by
      rw [dist_eq_norm, show dropLast z - q = EuclideanSpace.single j a by simp [q],
        EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    _ ≤ _ := by
      have hα : 0 ≤ p j-(i j:ℝ)*resetOctadicSide k := sub_nonneg.mpr (hp j).1.le
      have hβ : p j-(i j:ℝ)*resetOctadicSide k ≤ resetOctadicSide k := by
        have hUpper := (hp j).2
        linarith
      simpa [a, abs_of_nonneg (mul_nonneg hs.le hα)] using mul_le_mul_of_nonneg_left hβ hs.le

/-- A small physical terminal support is near a flat coordinate wall of
its raw cube, with a bound on both horizontal separation and height. -/
theorem FrameWhitneyMaximal.physical_support_near_wall [NeZero d]
    {A a s u : ℝ} (hA : 0 < A) (ha : 0 < a) (hs : 0 < s)
    {minLevel k : ℕ} {i : Grid d} (h : FrameWhitneyMaximal minLevel k i A)
    (hu : s*resetOctadicSide k ≤ u) (hCap : u < s*resetOctadicSide minLevel)
    (c : Fin d → ℝ) {z : Ambient (d+1)} (hz : z ∈ resetDoublePyramid (frameWhitneyBase c s k i) a) :
    ∃ j : Fin d, ∃ wall ∈ ({c j, c j+s} : Set ℝ),
      |z j.castSucc-wall| + |planarHeight z| < (8*(A+Real.sqrt d)+a)*u := by
  have hProj := dropLast_mem_of_frameResetPyramid hz
  have hAperture := mul_le_mul_of_nonneg_left
    ((frameWhitneyBase_wall_le c hs k i hProj).trans hu) ha.le
  obtain ⟨p, hp, he⟩ := hProj
  obtain ⟨j, v, hv, hWall⟩ := h.near_physical_wall hA hs hu hCap c hp
  have hCoord := congrArg (fun q : Ambient d => q j) he
  change c j+s*p j = z j.castSucc at hCoord
  have hHeight : |planarHeight z| < a*resetWall (frameWhitneyBase c s k i) z := hz
  refine ⟨j, v, hv, ?_⟩
  rw [← hCoord, add_mul]
  exact add_lt_add hWall (hHeight.trans_le hAperture)

end

end ABG5
