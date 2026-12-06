module

public import ABG5.FrameMass
public import ABG5.FrameTwoWidth
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace ABG5

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The union of genuinely partial projected children in one frame call. -/
noncomputable def framePartialInterior (b : Box ι) : Set (ι → ℝ) :=
  ⋃ j : {j // framePartialChild b j}, frameInterior (subdivide b j.val)

private theorem framePartialChild_iff_pitch (b : Box ι) (j : ι → ℕ) :
    framePartialChild b j ↔ 0 < pitch (subdivide b j) ∧ pitch (subdivide b j) < pitch b := by
  constructor
  · rintro ⟨hpos, i, hi⟩
    exact ⟨hpos, (Finset.inf'_le _ (Finset.mem_univ i)).trans_lt hi⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨hpos, ?_⟩
    by_contra! h
    exact (not_lt_of_ge (Finset.le_inf' _ _ fun i _ ↦ h i)) hlt

private theorem framePartialChild_index_ne_zero {b : Box ι} (hs : 0 < pitch b)
    {j : ι → ℕ} (hj : framePartialChild b j) : j ≠ 0 := by
  have hb (i : ι) : 0 ≤ b.width i := hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  intro hj0
  obtain ⟨i, hi⟩ := hj.2
  rw [hj0, ← frameCubeAt_nil_eq_zero_cell hb] at hi
  exact lt_irrefl _ hi

private theorem frameChildInterior_subset {b : Box ι} (hs : 0 < pitch b) {j : ι → ℕ}
    (hj : 0 < pitch (subdivide b j)) :
    frameInterior (subdivide b j) ⊆ frameInterior b := by
  intro x hx
  apply Set.sdiff_subset (t := frameCoordinatePlanes b)
  rw [frameInterior_sdiff_coordinatePlanes_eq_positive_children b hs]
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩

private theorem finite_framePartialChildren {b : Box ι} (hs : 0 < pitch b) :
    {j | framePartialChild b j}.Finite :=
  (finite_framePositiveChildren hs).subset fun _ hj ↦ hj.1

private theorem framePartialInterior_eq_finset {b : Box ι} (hs : 0 < pitch b) :
    framePartialInterior b =
      ⋃ j ∈ (finite_framePartialChildren hs).toFinset, frameInterior (subdivide b j) := by
  ext x
  simp only [framePartialInterior, mem_iUnion, Finite.mem_toFinset, mem_ofPred_eq]
  exact ⟨fun ⟨j,hj⟩ ↦ ⟨j.val,j.property,hj⟩,
    fun ⟨j,hpart,hj⟩ ↦ ⟨⟨j,hpart⟩,hj⟩⟩

private theorem framePartialInterior_apply_eq_tsum (μ : Measure (ι → ℝ)) {b : Box ι}
    (hs : 0 < pitch b) :
    μ (framePartialInterior b) =
      ∑' j : FrameIndex ι,
        if 0 < pitch (subdivide b j.val) ∧ pitch (subdivide b j.val) < pitch b then
          μ (frameInterior (subdivide b j.val)) else 0 := by
  classical
  let f (j : FrameIndex ι) : Set (ι → ℝ) :=
    if framePartialChild b j.val then frameInterior (subdivide b j.val) else ∅
  have hunion : framePartialInterior b = ⋃ j, f j := by
    ext x
    simp only [framePartialInterior, mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨⟨j.val, framePartialChild_index_ne_zero hs j.property⟩, by simpa [f,j.property] using hj⟩
    · rintro ⟨j,hj⟩
      by_cases h : framePartialChild b j.val
      · exact ⟨⟨j.val,h⟩, by simpa [f,h] using hj⟩
      · simp [f,h] at hj
  rw [hunion, measure_iUnion]
  · congr 1
    funext j
    simp only [← framePartialChild_iff_pitch b j.val, f]
    split <;> simp
  · intro i j hij
    change Disjoint (f i) (f j)
    dsimp only [f]
    split
    · split
      · exact framePositiveChildren_pairwise_disjoint hs fun h ↦ hij (Subtype.ext h)
      · exact (empty_disjoint _).symm
    · exact empty_disjoint _
  · intro j
    dsimp only [f]
    split
    · exact (isOpen_frameInterior _).measurableSet
    · exact MeasurableSet.empty

/-- Count shared full partners for the actual clipped boxes and retain the
disjoint full mass in the parent. No mass on the grid cuts is needed here. -/
theorem framePartialInterior_mass_le_of_partner (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    {b : Box ι} (hs : 0 < pitch b) {C : ℝ} (hC : 0 ≤ C)
    (hLocal : ∀ j, framePartialChild b j →
      μ.real (frameInterior (subdivide b j)) ≤
        C * μ.real (frameInterior (subdivide b (framePartnerIndex b j)))) :
    let A := C * (2 : ℝ) ^ Fintype.card ι
    μ.real (framePartialInterior b) ≤ (A / (1 + A)) * μ.real (frameInterior b) ∧
      μ.real (framePartialInterior b) ≤ A * μ.real (frameInterior b) := by
  classical
  intro A
  let I := (finite_framePartialChildren hs).toFinset
  let partner := framePartnerIndex b
  let J := I.image partner
  let U (j : ι → ℕ) := frameInterior (subdivide b j)
  let m (j : ι → ℕ) := μ.real (U j)
  have hI (j : ι → ℕ) (hj : j ∈ I) : framePartialChild b j := by simpa [I] using hj
  have hMap : (I : Set (ι → ℕ)).MapsTo partner J :=
    fun j hj ↦ Finset.mem_image_of_mem _ hj
  have hCard (k : ι → ℕ) : (I.filter fun j ↦ partner j = k).card ≤ 2 ^ Fintype.card ι := by
    have hsub : (↑(I.filter fun j ↦ partner j = k) : Set (ι → ℕ)) ⊆ framePartnerFiber b k := by
      intro j hj
      obtain ⟨hj, hmap⟩ := Finset.mem_filter.mp hj
      exact ⟨hI j hj, hmap⟩
    have h := (Set.ncard_le_ncard hsub (finite_framePartner_fiber hs k)).trans
      (framePartner_fiber_ncard hs k).le
    simpa only [ncard_coe_finset] using h
  have hSum : (∑ j ∈ I, m (partner j)) ≤ (2 : ℝ) ^ Fintype.card ι * ∑ k ∈ J, m k := by
    rw [← Finset.sum_fiberwise_of_maps_to hMap (fun j ↦ m (partner j)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hEq : (∑ j ∈ I.filter (fun j ↦ partner j = k), m (partner j)) =
        (∑ _j ∈ I.filter (fun j ↦ partner j = k), m k) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg m (Finset.mem_filter.mp hj).2
    rw [hEq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard k) measureReal_nonneg
  have hWeighted : (∑ j ∈ I, m j) ≤ A * ∑ k ∈ J, m k := calc
    _ ≤ ∑ j ∈ I, C * m (partner j) := Finset.sum_le_sum fun j hj ↦ hLocal j (hI j hj)
    _ = C * ∑ j ∈ I, m (partner j) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by dsimp only [A]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSum hC
  have hDisjointIJ : Disjoint I J := by
    refine Finset.disjoint_left.mpr fun j hj hJ ↦ ?_
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    exact (lt_irrefl (pitch b))
      (framePartner_pitch_eq hs (hI i hi).1 ▸ ((framePartialChild_iff_pitch _ _).mp (hI _ hj)).2)
  have hParent : (∑ j ∈ I, m j) + (∑ j ∈ J, m j) ≤ μ.real (frameInterior b) := by
    rw [← Finset.sum_union hDisjointIJ]
    have hmeasure := measureReal_biUnion_finset (μ := μ) (s := I ∪ J)
      (f := U) (fun _ _ _ _ hij ↦ framePositiveChildren_pairwise_disjoint hs hij)
      (fun j _ ↦ (isOpen_frameInterior (subdivide b j)).measurableSet)
    rw [← hmeasure]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨j,hj,hx⟩ := hx
    apply frameChildInterior_subset hs _ hx
    rcases Finset.mem_union.mp hj with hi | hJ
    · exact (hI j hi).1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
      rwa [framePartner_pitch_eq hs (hI i hi).1]
  have hPart : μ.real (framePartialInterior b) = ∑ j ∈ I, m j := by
    rw [framePartialInterior_eq_finset hs]
    exact measureReal_biUnion_finset (μ := μ) (s := I) (f := U)
      (fun _ _ _ _ hij ↦ framePositiveChildren_pairwise_disjoint hs hij)
      (fun j _ ↦ (isOpen_frameInterior (subdivide b j)).measurableSet)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ ∑ j ∈ I, m j := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rw [hPart]
  refine ⟨?_, hWeighted.trans (mul_le_mul_of_nonneg_left (by linarith) hA)⟩
  have h : (∑ j ∈ I, m j) * (1+A) ≤ A * μ.real (frameInterior b) := by
    have hm := mul_le_mul_of_nonneg_left hParent hA
    nlinarith
  exact ((le_div_iff₀ (show 0 < 1+A by linarith)).2 h).trans_eq (by ring)

/-- Uniform partner estimates on the two-width frame give a single exponent
for the stopped region in every positive projected call. -/
theorem exists_frameResidualBound_of_uniform_partners
    {B C γ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ ∀ (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
      (b : Box ι) (_hs : 0 < pitch b) (a : ℝ)
      (_hTwo : ∀ i, b.width i = pitch b ∨ b.width i = a)
      (_hUniform : ∀ j, framePartialChild b j → μ.real (frameInterior (subdivide b j)) ≤
        B * μ.real (frameInterior (subdivide b (framePartnerIndex b j))))
      (_hThin : ∀ j, framePartialChild b j → μ.real (frameInterior (subdivide b j)) ≤
        C * (pitch (subdivide b j) / pitch b) ^ γ *
          μ.real (frameInterior (subdivide b (framePartnerIndex b j)))),
      FrameResidualBound μ β b := by
  let K : ℝ := 2 ^ Fintype.card ι
  let A := B*K
  let κ := (1+A)/(2+A)
  have hA : 0 ≤ A := by dsimp [A,K]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ₁ : κ < 1 := by dsimp [κ]; apply (div_lt_one (by positivity)).mpr; linarith
  have hκge : A / (1+A) ≤ κ := by
    dsimp [κ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  obtain ⟨β,hβ,hExp⟩ := exists_frame_residual_exponent hκ hκ₁
    (show 0 ≤ C*K by dsimp [K]; positivity) hγ
  refine ⟨β,hβ,?_⟩
  intro μ _ b hs a hTwo hUniform hThin
  by_cases hExists : ∃ j, framePartialChild b j
  · obtain ⟨j,hj⟩ := hExists
    let r := frameWidthRemainder b a
    obtain ⟨hr,hr₁,_,_⟩ := framePartialChild_pitch_eq_remainder hs hTwo hj
    have hMatch (i : ι → ℕ) (hi : framePartialChild b i) : pitch (subdivide b i) = r :=
      (framePartialChild_pitch_eq_remainder hs hTwo hi).2.2.1
    let z := r / pitch b
    have hz : z ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr hs,(div_lt_one hs).mpr hr₁⟩
    have hU := (framePartialInterior_mass_le_of_partner μ hs hB hUniform).1.trans
      (mul_le_mul_of_nonneg_right hκge measureReal_nonneg)
    have hT := (framePartialInterior_mass_le_of_partner μ hs
        (C := C*z^γ) (by positivity) (fun i hi ↦ by simpa only [hMatch i hi] using hThin i hi)).2
    have hT' : μ.real (framePartialInterior b) ≤ ((C*K)*z^γ)*μ.real (frameInterior b) :=
      hT.trans_eq (by dsimp [K]; ring)
    have hMin : μ.real (framePartialInterior b) ≤
        min κ ((C*K)*z^γ) * μ.real (frameInterior b) := by
      rcases le_total κ ((C*K)*z^γ) with h | h
      · simpa only [min_eq_left h] using hU
      · simpa only [min_eq_right h] using hT'
    have hCharge := hMin.trans (mul_le_mul_of_nonneg_right (hExp z hz) measureReal_nonneg)
    apply frameResidualBound_of_common_pitch μ hr hs
      (fun i hp hl ↦ hMatch i.val ((framePartialChild_iff_pitch b i.val).mpr ⟨hp,hl⟩))
    rw [← framePartialInterior_apply_eq_tsum μ hs]
    have hCharge' := ENNReal.ofReal_le_ofReal hCharge
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hz.1.le _), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hCharge'
    exact hCharge'
  · unfold FrameResidualBound
    have hnone (j : FrameIndex ι) : ¬ (0 < pitch (subdivide b j.val) ∧
        pitch (subdivide b j.val) < pitch b) :=
      fun h ↦ hExists ⟨j.val,(framePartialChild_iff_pitch b j.val).mpr h⟩
    simp [hnone]

/-- Every cut encountered at a fixed finite call label. -/
noncomputable def frameAllCoordinatePlanes (b : Box ι) : Set (ι → ℝ) :=
  ⋃ w : FrameWord ι, frameInterior (frameBoxAt b w) ∩ frameCoordinatePlanes (frameBoxAt b w)

open Classical in
/-- Supports of the calls that are still geometrically partial after the given
number of subdivisions. Full calls have already emitted their cube. -/
noncomputable def frameResidualRegion : ℕ → Box ι → Set (ι → ℝ)
  | 0, b => frameInterior b
  | n+1, b => ⋃ j : FrameIndex ι,
      if framePartialChild b j.val then frameResidualRegion n (subdivide b j.val) else ∅

private theorem frame_uncovered_subset_residualRegion (n : ℕ) {b : Box ι}
    (hs : 0 < pitch b) {x : ι → ℝ} (hx : x ∈ frameInterior b)
    (hCubes : ∀ w : FrameWord ι, x ∉ frameInterior (frameCubeAt b w))
    (hCuts : ∀ w : FrameWord ι, x ∉
      frameInterior (frameBoxAt b w) ∩ frameCoordinatePlanes (frameBoxAt b w)) :
    x ∈ frameResidualRegion n b := by
  induction n generalizing b with
  | zero => exact hx
  | succ n ih =>
    have hx' : x ∈ frameInterior b \ frameCoordinatePlanes b := ⟨hx,fun hy ↦ hCuts [] ⟨hx,hy⟩⟩
    rw [frameInterior_sdiff_coordinatePlanes_eq_positive_children b hs] at hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    have hb (i : ι) : 0 ≤ b.width i := hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hj0 : j.val ≠ 0 := by
      intro h
      exact hCubes [] (by simpa [h, frameCubeAt_nil_eq_zero_cell hb] using hj)
    let k : FrameIndex ι := ⟨j.val,hj0⟩
    let c := subdivide b k.val
    have hPart : framePartialChild b k.val := by
      refine ⟨j.property,?_⟩
      by_contra! hFull
      have ht (i : ι) : c.width i = pitch b :=
        (max_le hs.le (min_le_left _ _)).antisymm (hFull i)
      have hc : pitch c = pitch b := by
        change Finset.univ.inf' _ c.width = pitch b
        simp only [ht, Finset.inf'_const]
      have he := (full_frameCube_emission (fun i ↦ (ht i).trans hc.symm) (hc.symm ▸ hs.le)).1
      apply hCubes [k]
      change x ∈ frameInterior (frameCubeAt c [])
      rw [he]
      exact hj
    have hchild : x ∈ frameResidualRegion n c := ih j.property hj
      (fun w ↦ hCubes (k::w)) (fun w ↦ hCuts (k::w))
    rw [frameResidualRegion]
    exact mem_iUnion.mpr ⟨k,by simpa only [ite_eq_left hPart] using hchild⟩

private theorem frameResidualRegion_mass_le (μ : Measure (ι → ℝ)) {b : Box ι}
    (hs : 0 < pitch b) {κ : ℝ≥0∞}
    (hCap : ∀ w : FrameWord ι, 0 < pitch (frameBoxAt b w) →
      μ (framePartialInterior (frameBoxAt b w)) ≤ κ * μ (frameInterior (frameBoxAt b w)))
    (n : ℕ) : μ (frameResidualRegion n b) ≤ κ^n * μ (frameInterior b) := by
  classical
  induction n generalizing b with
  | zero => simp [frameResidualRegion]
  | succ n ih =>
    rw [frameResidualRegion]
    refine (measure_iUnion_le _).trans ?_
    let f (j : FrameIndex ι) : ENNReal :=
      if framePartialChild b j.val then μ (frameInterior (subdivide b j.val)) else 0
    calc
      _ ≤ ∑' j, κ^n * f j := by
        apply tsum_le_tsum
        intro j
        by_cases h : framePartialChild b j.val
        · simpa only [f,ite_eq_left h] using ih h.1 (fun w ↦ hCap (j::w))
        · simp [f,h]
      _ = κ^n * μ (framePartialInterior b) := by
        rw [ENNReal.tsum_mul_left, framePartialInterior_apply_eq_tsum μ hs]
        simp only [f, framePartialChild_iff_pitch]
      _ ≤ κ^n * (κ * μ (frameInterior b)) := mul_le_mul_right (hCap [] hs) _
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Away from the coordinate cuts, the actual raw frame cubes cover the
parent up to zero mass. Every indefinitely partial branch has vanishing mass. -/
theorem frame_uncovered_null_of_residual_contraction (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    {b : Box ι} (hs : 0 < pitch b) {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hCap : ∀ w : FrameWord ι, 0 < pitch (frameBoxAt b w) →
      μ (framePartialInterior (frameBoxAt b w)) ≤
        ENNReal.ofReal κ * μ (frameInterior (frameBoxAt b w))) :
    μ (frameInterior b \ ((⋃ w : FrameWord ι, frameInterior (frameCubeAt b w)) ∪
      frameAllCoordinatePlanes b)) = 0 := by
  let E := frameInterior b \ ((⋃ w : FrameWord ι, frameInterior (frameCubeAt b w)) ∪
    frameAllCoordinatePlanes b)
  have hSub (n : ℕ) : E ⊆ frameResidualRegion n b := by
    intro x hx
    refine frame_uncovered_subset_residualRegion n hs hx.1 ?_ ?_
    · exact fun w hw ↦ hx.2 (Or.inl (mem_iUnion.mpr ⟨w,hw⟩))
    · exact fun w hw ↦ hx.2 (Or.inr (mem_iUnion.mpr ⟨w,hw⟩))
  have hdecay (n : ℕ) : μ.real E ≤ κ^n * μ.real (frameInterior b) := by
    have h := (measure_mono (hSub n)).trans (frameResidualRegion_mass_le μ hs hCap n)
    have hfin : (ENNReal.ofReal κ)^n * μ (frameInterior b) ≠ ∞ :=
      ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hκ]
      using ENNReal.toReal_mono hfin h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ₁).mul_const (μ.real (frameInterior b))
  have hz : μ.real E ≤ 0 := ge_of_tendsto (by simpa only [zero_mul] using ht)
    (Eventually.of_forall hdecay)
  simpa only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top _ _, or_false] using
    (le_antisymm hz measureReal_nonneg)

end ABG5
