module

public import ABG5.FrameTiling
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace ABG5

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem framePitch_le_width (b : Box ι) (i : ι) : pitch b ≤ b.width i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem framePitch_nonneg (b : Box ι) (hb : ∀ i, 0 ≤ b.width i) : 0 ≤ pitch b :=
  Finset.le_inf' _ _ fun i _ ↦ hb i

private theorem frameChild_width_nonneg (b : Box ι) (j : FrameIndex ι) (i : ι) :
    0 ≤ (subdivide b j.val).width i := le_max_left _ _

private theorem frameChild_width_le_pitch (b : Box ι) (hb : ∀ i, 0 ≤ b.width i)
    (j : FrameIndex ι) (i : ι) : (subdivide b j.val).width i ≤ pitch b :=
  max_le (framePitch_nonneg b hb) (min_le_left _ _)

private theorem frameChild_pitch_le (b : Box ι) (hb : ∀ i, 0 ≤ b.width i)
    (j : FrameIndex ι) : pitch (subdivide b j.val) ≤ pitch b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (framePitch_le_width _ i).trans (frameChild_width_le_pitch b hb j i)

private theorem framePitch_pos_of_mem {b : Box ι} {x : ι → ℝ} (hx : x ∈ frameInterior b) :
    0 < pitch b := by
  change 0 < Finset.univ.inf' Finset.univ_nonempty b.width
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ by linarith [(hx i).1, (hx i).2]

omit [Nonempty ι] in
theorem isOpen_frameInterior (b : Box ι) : IsOpen (frameInterior b) := by
  have h : frameInterior b = univ.pi fun i ↦ Ioo (b.corner i) (b.corner i + b.width i) := by
    ext x
    simp [frameInterior, Set.mem_pi]
  rw [h]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- Stop a frame call the first time its minimum side is at most `u`.
Only positive, genuinely partial children can continue at a larger pitch. -/
noncomputable def frameSmallRegion (u : ℝ) : ℕ → Box ι → Set (ι → ℝ)
  | 0, _ => ∅
  | n+1, b => if pitch b ≤ u then frameInterior b else
      ⋃ j : FrameIndex ι,
        if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
          frameSmallRegion u n (subdivide b j.val) else ∅

theorem isOpen_frameSmallRegion (u : ℝ) (n : ℕ) (b : Box ι) :
    IsOpen (frameSmallRegion u n b) := by
  induction n generalizing b with
  | zero => exact isOpen_empty
  | succ n ih =>
    rw [frameSmallRegion]
    split
    · exact isOpen_frameInterior b
    · apply isOpen_iUnion
      intro j
      split
      · exact ih _
      · exact isOpen_empty

theorem frameSmallRegion_mono (u : ℝ) (b : Box ι) : Monotone fun n ↦ frameSmallRegion u n b := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing b with
  | zero => exact empty_subset _
  | succ n ih =>
    by_cases h : pitch b ≤ u
    · simp only [frameSmallRegion, ite_eq_left h, subset_refl]
    · rw [frameSmallRegion, frameSmallRegion, ite_eq_right h, ite_eq_right h]
      apply iUnion_mono
      intro j
      split
      · exact ih _
      · exact subset_rfl

/-- Each positive emitted cube of side at most the threshold belongs to a
stopped call at depth at most its own depth. -/
theorem frameInterior_cube_subset_smallRegion {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    {u : ℝ} (w : FrameWord ι) (hw : frameCubeSide b w ≤ u) :
    frameInterior (frameCubeAt b w) ⊆ frameSmallRegion u (w.length+1) b := by
  induction w generalizing b with
  | nil =>
    rw [frameSmallRegion, ite_eq_left (show pitch b ≤ u from hw)]
    exact frameInterior_cube_subset hb []
  | cons j w ih =>
    rw [List.length_cons, frameSmallRegion]
    split
    · exact frameInterior_cube_subset hb (j :: w)
    · rename_i hParent
      let c := subdivide b j.val
      intro x hx
      change x ∈ frameInterior (frameCubeAt c w) at hx
      have hc : 0 < pitch c := framePitch_pos_of_mem (frameInterior_cube_subset
        (frameChild_width_nonneg b j) w hx)
      have hPos : 0 < frameCubeSide c w := by
        obtain ⟨i⟩ := ‹Nonempty ι›
        have hi := hx i
        change _ < x i ∧ x i < _ + frameCubeSide c w at hi
        linarith [hi.1, hi.2]
      have hlt : pitch c < pitch b := by
        by_contra! h
        have he : pitch c = pitch b := le_antisymm (frameChild_pitch_le b hb j) h
        have hfull (i : ι) : c.width i = pitch c := le_antisymm
          ((frameChild_width_le_pitch b hb j i).trans_eq he.symm) (framePitch_le_width c i)
        by_cases hw0 : w = []
        · subst w
          exact hParent (he ▸ hw)
        · rw [(full_frameCube_emission hfull hc.le).2 w hw0] at hPos
          exact (lt_irrefl _ hPos)
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [ite_eq_left ⟨hc, hlt⟩]
      exact ih (frameChild_width_nonneg b j) hw hx

/-- Only strict positive-pitch drops are charged. A full clipped cube is
emitted in its own call and has no further positive calls. -/
def FrameResidualBound (μ : Measure (ι → ℝ)) (β : ℝ) (b : Box ι) : Prop :=
  (∑' j : FrameIndex ι,
      if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
        ENNReal.ofReal ((pitch b / pitch (subdivide b j.val)) ^ β) *
          μ (frameInterior (subdivide b j.val)) else 0) ≤ μ (frameInterior b)

/-- The weighted mass of the partial children bounds the first call whose
pitch drops to `u`, through arbitrarily many euclidean frame subdivisions. -/
theorem frameSmallRegion_mass_le (μ : Measure (ι → ℝ)) {b : Box ι}
    (hb : ∀ i, 0 ≤ b.width i) (hs : 0 < pitch b) {u β : ℝ} (hu : 0 < u) (hβ : 0 ≤ β)
    (hResidual : ∀ w : FrameWord ι, FrameResidualBound μ β (frameBoxAt b w)) (n : ℕ) :
    μ (frameSmallRegion u n b) ≤ ENNReal.ofReal ((u / pitch b) ^ β) * μ (frameInterior b) := by
  induction n generalizing b with
  | zero => simp [frameSmallRegion]
  | succ n ih =>
    rw [frameSmallRegion]
    split
    · rename_i h
      have hpow : (1 : ℝ) ≤ (u / pitch b) ^ β :=
        Real.one_le_rpow (by rwa [le_div_iff₀ hs, one_mul]) hβ
      simpa only [ENNReal.ofReal_one, one_mul] using
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) (μ (frameInterior b)))
    · refine (measure_iUnion_le _).trans ?_
      let a := ENNReal.ofReal ((u / pitch b) ^ β)
      let f (j : FrameIndex ι) : ENNReal :=
        if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
          ENNReal.ofReal ((pitch b / pitch (subdivide b j.val)) ^ β) *
            μ (frameInterior (subdivide b j.val)) else 0
      change _ ≤ a * μ (frameInterior b)
      calc
        _ ≤ ∑' j, a * f j := by
          apply tsum_le_tsum
          intro j
          by_cases hj : 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b
          · simp only [ite_eq_left hj, f]
            have hbound := ih (frameChild_width_nonneg b j) hj.1
              (fun w ↦ hResidual (j :: w))
            refine hbound.trans_eq ?_
            rw [← mul_assoc]
            congr 1
            dsimp only [a]
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hu.le hs.le) _),
              ← Real.mul_rpow (div_nonneg hu.le hs.le) (div_nonneg hs.le hj.1.le)]
            congr 2
            field_simp
          · simp [f, hj]
        _ = a * ∑' j, f j := ENNReal.tsum_mul_left
        _ ≤ a * μ (frameInterior b) := mul_le_mul_right
          (show (∑' j, f j) ≤ μ (frameInterior b) from hResidual []) a

/-- Upper bound for the actual union of all small raw cubes. This also
handles atoms on artificial cuts since only open emitted interiors occur. -/
theorem frameSmallCubes_mass_le (μ : Measure (ι → ℝ)) {b : Box ι}
    (hb : ∀ i, 0 ≤ b.width i) (hs : 0 < pitch b) {u β : ℝ} (hu : 0 < u) (hβ : 0 ≤ β)
    (hResidual : ∀ w : FrameWord ι, FrameResidualBound μ β (frameBoxAt b w)) :
    μ (⋃ w : {w : FrameWord ι // frameCubeSide b w ≤ u}, frameInterior (frameCubeAt b w.val)) ≤
      ENNReal.ofReal ((u / pitch b) ^ β) * μ (frameInterior b) := by
  refine (measure_mono (t := ⋃ n, frameSmallRegion u n b) ?_).trans ?_
  · intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨w.val.length+1,
      frameInterior_cube_subset_smallRegion hb w.val w.property hw⟩
  · rw [(frameSmallRegion_mono u b).measure_iUnion]
    exact iSup_le (frameSmallRegion_mass_le μ hb hs hu hβ hResidual)

/-- A fixed retained mass fraction and a thin-strip bound supply a
single exponent for every residual side ratio, including ratios near one. -/
theorem exists_frame_residual_exponent {κ C γ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ ∀ z ∈ Ioo (0:ℝ) 1, min κ (C * z ^ γ) ≤ z ^ β := by
  let t : ℝ := 1 / (C + 1)
  let δ := min (1/2 : ℝ) (t ^ (2/γ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos ht _)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hl : Real.log δ < 0 := Real.log_neg hδ hδ₁
  let β := min (γ/2) (Real.log κ / Real.log δ)
  have hβ : 0 < β := lt_min (half_pos hγ) (div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁) hl)
  refine ⟨β, hβ, ?_⟩
  intro z hz
  rcases le_or_gt z δ with h | h
  · have hδpow : δ ^ (γ/2) ≤ t := calc
      _ ≤ (t ^ (2/γ)) ^ (γ/2) := Real.rpow_le_rpow hδ.le (min_le_right _ _) (half_pos hγ).le
      _ = t := by
        rw [← Real.rpow_mul ht.le, show 2/γ*(γ/2) = 1 by field_simp, Real.rpow_one]
    have hpow : C * z ^ (γ/2) ≤ 1 := calc
      _ ≤ C * δ ^ (γ/2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hz.1.le h (half_pos hγ).le) hC
      _ ≤ C * t := mul_le_mul_of_nonneg_left hδpow hC
      _ ≤ 1 := by
        dsimp [t]
        rw [mul_one_div]
        exact (div_le_one (by positivity)).mpr (by linarith)
    have hadd : z ^ γ = z ^ (γ/2) * z ^ (γ/2) := by
      rw [← Real.rpow_add hz.1]
      congr 1
      ring
    calc
      _ ≤ C * z ^ γ := min_le_right _ _
      _ = (C * z ^ (γ/2)) * z ^ (γ/2) := by rw [hadd, mul_assoc]
      _ ≤ z ^ (γ/2) := mul_le_of_le_one_left (Real.rpow_nonneg hz.1.le _) hpow
      _ ≤ z ^ β := Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (min_le_left _ _)
  · let η := Real.log κ / Real.log δ
    have hη : 0 < η := div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁) hl
    have heq : δ ^ η = κ := by
      rw [Real.rpow_def_of_pos hδ, show Real.log δ * η = Real.log κ by dsimp [η]; field_simp [hl.ne],
        Real.exp_log hκ]
    calc
      _ ≤ κ := min_le_left _ _
      _ = δ ^ η := heq.symm
      _ ≤ z ^ η := Real.rpow_le_rpow hδ.le h.le hη.le
      _ ≤ z ^ β := Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (min_le_right _ _)

/-- On the two-width frame the partial children have a common short side.
Their unweighted flux estimate therefore gives the weighted charge. -/
theorem frameResidualBound_of_common_pitch (μ : Measure (ι → ℝ)) {b : Box ι}
    {r β : ℝ} (hr : 0 < r) (hb : 0 < pitch b)
    (hchild : ∀ j : FrameIndex ι, 0 < pitch (subdivide b j.val) →
      pitch (subdivide b j.val) < pitch b → pitch (subdivide b j.val) = r)
    (hTotal : (∑' j : FrameIndex ι,
      if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
        μ (frameInterior (subdivide b j.val)) else 0) ≤
        ENNReal.ofReal ((r / pitch b) ^ β) * μ (frameInterior b)) :
    FrameResidualBound μ β b := by
  unfold FrameResidualBound
  let a := ENNReal.ofReal ((pitch b / r) ^ β)
  let f (j : FrameIndex ι) : ENNReal :=
    if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
      μ (frameInterior (subdivide b j.val)) else 0
  calc
    _ = a * ∑' j, f j := by
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext j
      by_cases hj : 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b
      · simp only [f, ite_eq_left hj, a]
        rw [hchild j hj.1 hj.2]
      · simp [f, hj]
    _ ≤ a * (ENNReal.ofReal ((r / pitch b) ^ β) * μ (frameInterior b)) :=
      mul_le_mul_right hTotal a
    _ = μ (frameInterior b) := by
      rw [← mul_assoc]
      dsimp only [a]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hb.le hr.le) _),
        ← Real.mul_rpow (div_nonneg hb.le hr.le) (div_nonneg hr.le hb.le),
        show pitch b / r * (r / pitch b) = 1 by field_simp,
        Real.one_rpow, ENNReal.ofReal_one, one_mul]

end ABG5
