module

public import ABG5.AttenuationRootTail
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Coordinate Lebesgue volume of a full open cube. -/
theorem frameInterior_volume_of_width {b : Box (Fin d)} {s : ℝ} (hs : 0 ≤ s)
    (hWidth : ∀ i, b.width i = s) : volume (frameInterior b) = ENNReal.ofReal (s^d) := by
  have he : frameInterior b =
      pi univ (fun i => Ioo (b.corner i) (b.corner i+b.width i)) := by
    ext z
    simp [frameInterior, mem_pi]
  rw [he, Real.volume_pi_Ioo]
  simp [hWidth, Finset.prod_const, ENNReal.ofReal_pow hs]

/-- Disjoint full cubes with sides bounded below consume a positive
uniform amount of volume each. This also proves finiteness of the labels. -/
theorem finite_and_card_le_of_cube_packing {I : Type*} (large : Set I)
    (cube : I → Box (Fin d)) (side : I → ℝ) {root : Box (Fin d)} {r u : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hRoot : ∀ j, root.width j = r)
    (hWidth : ∀ i ∈ large, ∀ j, (cube i).width j = side i)
    (hSide : ∀ i ∈ large, u ≤ side i)
    (hInside : ∀ i ∈ large, frameInterior (cube i) ⊆ frameInterior root)
    (hDis : large.PairwiseDisjoint (fun i => frameInterior (cube i))) :
    large.Finite ∧ (large.ncard : ℝ) ≤ r^d/u^d := by
  classical
  have hM := frameInterior_volume_of_width hr hRoot
  have hFin : volume (frameInterior root) ≠ ∞ := hM.trans_ne ENNReal.ofReal_ne_top
  have hM' : volume.real (frameInterior root) = r^d := by
    rw [measureReal_def, hM, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  have hCard (T : Finset I) (hT : (T : Set I) ⊆ large) : (T.card : ℝ) ≤ r^d/u^d := by
    apply (le_div_iff₀ (pow_pos hu _)).mpr
    have hIn : (⋃ i ∈ T, frameInterior (cube i)) ⊆ frameInterior root :=
      iUnion₂_subset fun i hi => hInside i (hT hi)
    have hVol (i : I) (hi : i ∈ T) : volume (frameInterior (cube i)) = ENNReal.ofReal (side i^d) :=
      frameInterior_volume_of_width (hu.le.trans (hSide i (hT hi))) (hWidth i (hT hi))
    calc
      _ = ∑ _i ∈ T, u^d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, volume.real (frameInterior (cube i)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [measureReal_def, hVol i hi, ENNReal.toReal_ofReal (by positivity [hu.le.trans (hSide i (hT hi))])]
        exact pow_le_pow_left₀ hu.le (hSide i (hT hi)) _
      _ = volume.real (⋃ i ∈ T, frameInterior (cube i)) := by
        symm
        exact measureReal_biUnion_finset (fun _ hi _ hj hne => hDis (hT hi) (hT hj) hne)
          (fun _ _ => (isOpen_frameInterior _).measurableSet)
          (fun i hi => (hVol i hi).trans_ne ENNReal.ofReal_ne_top)
      _ ≤ r^d := (measureReal_mono hIn hFin).trans_eq hM'
  have hFinite : large.Finite := by
    by_contra hInf
    obtain ⟨k, hk⟩ := exists_nat_gt (r^d/u^d)
    obtain ⟨B, hB, hBF, hBk⟩ := Set.Infinite.exists_subset_ncard_eq hInf k
    have hBound := hCard hBF.toFinset (by simpa using hB)
    rw [← Set.ncard_eq_toFinset_card B hBF, hBk] at hBound
    exact hk.not_ge hBound
  refine ⟨hFinite, ?_⟩
  simpa [Set.ncard_eq_toFinset_card large hFinite] using hCard hFinite.toFinset (by simp)

/-- The octadic Whitney base in literal projected physical coordinates. -/
def frameWhitneyPhysicalBox (c : Fin d → ℝ) (s : ℝ) (k : ℕ) (i : Grid d) : Box (Fin d) :=
  ⟨fun j => c j+s*((i j:ℝ)*resetOctadicSide k), fun _ => s*resetOctadicSide k⟩

theorem frameWhitneyPhysicalBox_eq_image (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (k : ℕ) (i : Grid d) :
    frameInterior (frameWhitneyPhysicalBox c s k i) =
      (fun p : Ambient d => fun j => c j+s*p j) '' resetOctadicCube k i := by
  ext z
  constructor
  · intro hz
    let p : Ambient d := WithLp.toLp 2 (fun j => (z j-c j)/s)
    refine ⟨p, ?_, funext fun j => ?_⟩
    · intro j
      have hj := hz j
      change (i j:ℝ)*resetOctadicSide k < (z j-c j)/s ∧
        (z j-c j)/s < ((i j:ℝ)+1)*resetOctadicSide k
      constructor
      · apply (lt_div_iff₀ hs).mpr
        have hl := hj.1
        change c j+s*((i j:ℝ)*resetOctadicSide k) < z j at hl
        linarith
      · apply (div_lt_iff₀ hs).mpr
        have hu := hj.2
        change z j < c j+s*((i j:ℝ)*resetOctadicSide k)+s*resetOctadicSide k at hu
        nlinarith
    · change c j+s*((z j-c j)/s) = z j
      field_simp; ring
  · rintro ⟨p, hp, rfl⟩ j
    obtain ⟨hp₀, hp₁⟩ := hp j
    change c j+s*((i j:ℝ)*resetOctadicSide k) < c j+s*p j ∧
      c j+s*p j < c j+s*((i j:ℝ)*resetOctadicSide k)+s*resetOctadicSide k
    exact ⟨by linarith [mul_lt_mul_of_pos_left hp₀ hs], by nlinarith [mul_lt_mul_of_pos_left hp₁ hs]⟩

/-- These are the projections of the literal bases used by the physical
reset support pyramids in the entrance-flux bound. -/
theorem frameWhitneyPhysicalBox_eq_projected_base (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (k : ℕ) (i : Grid d) :
    frameInterior (frameWhitneyPhysicalBox c s k i) =
      (fun p : Ambient d => p.ofLp) '' frameWhitneyBase c s k i := by
  rw [frameWhitneyPhysicalBox_eq_image c hs, frameWhitneyBase, Set.image_image]
  rfl

/-- Different active relative Whitney labels have disjoint physical
open bases in a given positive raw cube. -/
theorem frameWhitneyPhysicalBox_disjoint (c : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    {minLevel k l : ℕ} {i j : Grid d} {A : ℝ}
    (hi : FrameWhitneyMaximal minLevel k i A) (hj : FrameWhitneyMaximal minLevel l j A)
    (hne : (k,i) ≠ (l,j)) :
    Disjoint (frameInterior (frameWhitneyPhysicalBox c s k i))
      (frameInterior (frameWhitneyPhysicalBox c s l j)) := by
  rw [frameWhitneyPhysicalBox_eq_image c hs, frameWhitneyPhysicalBox_eq_image c hs]
  have hInj : Function.Injective (fun p : Ambient d => fun m => c m+s*p m) := by
    intro p q hpq
    ext m
    have he := congrFun hpq m
    change c m+s*p m = c m+s*q m at he
    exact (mul_right_inj' hs.ne').mp (add_left_cancel he)
  exact (resetOctadicMaximal_disjoint hi hj hne).image hInj.injOn (subset_univ _) (subset_univ _)

theorem frameWhitneyPhysicalBox_subset_raw (b : Box (Fin d)) {s : ℝ} (hs : 0 < s)
    (hFull : ∀ j, b.width j = s) {minLevel k : ℕ} {i : Grid d} {A : ℝ} (hA : 0 < A)
    (h : FrameWhitneyMaximal minLevel k i A) :
    frameInterior (frameWhitneyPhysicalBox b.corner s k i) ⊆ frameInterior b := by
  rw [frameWhitneyPhysicalBox_eq_image b.corner hs]
  rintro _ ⟨p, hp, rfl⟩
  have hUnit : p ∈ frameUnitOpenCube d := by
    by_contra hOutside
    have hZero := infDist_zero_of_mem (show p ∈ (frameUnitOpenCube d)ᶜ from hOutside)
    exact (mul_pos hA (resetOctadicSide_pos k)).not_ge ((h.1.2 p hp).trans_eq hZero)
  intro j
  change b.corner j < b.corner j+s*p j ∧ b.corner j+s*p j < b.corner j+b.width j
  rw [hFull j]
  exact ⟨by linarith [mul_pos hs (hUnit j).1],
    by linarith [mul_lt_mul_of_pos_left (hUnit j).2 hs]⟩

/-- The relative octadic labels with side at least the threshold. -/
def relativeWhitneyLargeLabels (d : ℕ) (A : ℝ) (minLevel : ℕ) (u : ℝ) :
    Set (ℕ × Grid d) :=
  {ki | FrameWhitneyMaximal minLevel ki.1 ki.2 A ∧ u ≤ resetOctadicSide ki.1}

theorem relativeWhitneyLargeLabels_finite_and_count (d : ℕ) {A u : ℝ}
    (hA : 0 < A) (hu : 0 < u) (minLevel : ℕ) :
    (relativeWhitneyLargeLabels d A minLevel u).Finite ∧
      ((relativeWhitneyLargeLabels d A minLevel u).ncard : ℝ) ≤ 1/u^d := by
  let b := initialRootBox d
  let cube (ki : ℕ × Grid d) := frameWhitneyPhysicalBox b.corner 1 ki.1 ki.2
  have hWidth (j : Fin d) : b.width j = 1 := rfl
  simpa only [one_pow] using finite_and_card_le_of_cube_packing
    (relativeWhitneyLargeLabels d A minLevel u) cube (fun ki => resetOctadicSide ki.1)
    zero_le_one hu hWidth (fun _ _ _ => one_mul _) (fun _ h => h.2)
    (fun _ h => frameWhitneyPhysicalBox_subset_raw b zero_lt_one hWidth hA h.1)
    (fun _ hi _ hj hne => frameWhitneyPhysicalBox_disjoint b.corner zero_lt_one hi.1 hj.1 hne)

abbrev AttenuationFlatSite (d : ℕ) :=
  InitialFrameLabel d × FrameWord (Fin d) × ℕ × Grid d

def attenuationFlatSiteSide [NeZero d] (x : ℝ) (i : AttenuationFlatSite d) : ℝ :=
  frameCubeSide (initialFrameBox x i.1.val) i.2.1 * resetOctadicSide i.2.2.1

theorem continuous_attenuationFlatSiteSide [NeZero d] (i : AttenuationFlatSite d) :
    Continuous (fun x => attenuationFlatSiteSide x i) :=
  (continuous_frameCubeSide (continuous_initialFrameBox i.1.val) i.2.1).mul continuous_const

def attenuationFlatSiteBox [NeZero d] (x : ℝ) (i : AttenuationFlatSite d) : Box (Fin d) :=
  let b := initialFrameBox x i.1.val
  frameWhitneyPhysicalBox (frameCubeAt b i.2.1).corner
    (frameCubeSide b i.2.1) i.2.2.1 i.2.2.2

def attenuationFlatLargeSites (d : ℕ) [NeZero d] (A : ℝ) (minLevel : ℕ) (x u : ℝ) :
    Set (AttenuationFlatSite d) :=
  {i | FrameWhitneyMaximal minLevel i.2.2.1 i.2.2.2 A ∧ u ≤ attenuationFlatSiteSide x i}

private theorem resetOctadicSide_le_one (k : ℕ) : resetOctadicSide k ≤ 1 :=
  pow_le_one₀ (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ ≤ 1)

private theorem initialFrameBox_width_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (m : InitialFrameMask d) (j : Fin d) : (initialFrameBox x m).width j ≤ 1 := by
  rw [initialFrameBox_width]
  split_ifs
  · exact hx.2
  · dsimp [initialFrameOffset]
    linarith [hx.1]

theorem attenuationFlatRawSide_pos [NeZero d] {A x u : ℝ} {minLevel : ℕ}
    (hu : 0 < u) {i : AttenuationFlatSite d} (hi : i ∈ attenuationFlatLargeSites d A minLevel x u) :
    0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1 := by
  have hm : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1 *
      resetOctadicSide i.2.2.1 := hu.trans_le hi.2
  exact pos_of_mul_pos_left hm (resetOctadicSide_pos _).le

private theorem attenuationFlatSiteBox_subset_mask [NeZero d] {A x u : ℝ} (hA : 0 < A)
    (hx : x ∈ Icc (0 : ℝ) 1) (hu : 0 < u) {minLevel : ℕ} {i : AttenuationFlatSite d}
    (hi : i ∈ attenuationFlatLargeSites d A minLevel x u) :
    frameInterior (attenuationFlatSiteBox x i) ⊆ frameInterior (initialFrameBox x i.1.val) :=
  (frameWhitneyPhysicalBox_subset_raw _ (attenuationFlatRawSide_pos hu hi) (fun _ => rfl) hA hi.1).trans
    (frameInterior_cube_subset (initialFrameBox_width_nonneg hx _) _)

/-- Packing the actual site bases of all initial masks in the unit root
gives the flat-frame count with coefficient one. -/
theorem attenuationFlatLargeSites_finite_and_count [NeZero d] {A x u : ℝ}
    (hA : 0 < A) (hx : x ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (minLevel : ℕ) :
    (attenuationFlatLargeSites d A minLevel x u).Finite ∧
      ((attenuationFlatLargeSites d A minLevel x u).ncard : ℝ) ≤ 1/u^d := by
  have hInside (i : AttenuationFlatSite d) (hi : i ∈ attenuationFlatLargeSites d A minLevel x u) :
      frameInterior (attenuationFlatSiteBox x i) ⊆ frameInterior (initialRootBox d) := by
    intro z hz
    have h : z ∈ ⋃ m : InitialFrameMask d, frameInterior (initialFrameBox x m) :=
      mem_iUnion.mpr ⟨i.1.val, attenuationFlatSiteBox_subset_mask hA hx hu hi hz⟩
    rw [initialFrameBox_cover hx] at h
    exact h.1
  have hDis : (attenuationFlatLargeSites d A minLevel x u).PairwiseDisjoint
      (fun i => frameInterior (attenuationFlatSiteBox x i)) := by
    rintro ⟨m,w,k,i⟩ hli ⟨m',w',k',i'⟩ hli' hne
    by_cases hm : m = m'
    · subst m'
      by_cases hw : w = w'
      · subst w'
        exact frameWhitneyPhysicalBox_disjoint _ (attenuationFlatRawSide_pos hu hli)
          hli.1 hli'.1 (fun h => hne (by rw [h]))
      · exact (frameInterior_pairwise (initialFrameBox_width_nonneg hx m.val) hw).mono
          (frameWhitneyPhysicalBox_subset_raw _ (attenuationFlatRawSide_pos hu hli) (fun _ => rfl) hA hli.1)
          (frameWhitneyPhysicalBox_subset_raw _ (attenuationFlatRawSide_pos hu hli') (fun _ => rfl) hA hli'.1)
    · exact (initialFrameBox_pairwise_disjoint hx (fun he => hm (Subtype.ext he))).mono
        (attenuationFlatSiteBox_subset_mask hA hx hu hli)
        (attenuationFlatSiteBox_subset_mask hA hx hu hli')
  simpa only [one_pow] using finite_and_card_le_of_cube_packing
    (attenuationFlatLargeSites d A minLevel x u) (attenuationFlatSiteBox x) (attenuationFlatSiteSide x)
    zero_le_one hu (fun _ => rfl) (fun _ _ _ => rfl) (fun _ hi => hi.2) hInside hDis

/-- One finite set of flat labels works for every amplitude at the chosen
positive threshold. The word and relative grid labels are both fixed. -/
theorem finite_uniform_attenuationFlatLargeSites [NeZero d] {A u : ℝ}
    (hA : 0 < A) (hu : 0 < u) (minLevel : ℕ) :
    {i : AttenuationFlatSite d | ∃ x ∈ Icc (0 : ℝ) 1,
      i ∈ attenuationFlatLargeSites d A minLevel x u}.Finite := by
  classical
  let raw : Set (FrameWord (Fin d)) :=
    {w | ∃ b : Box (Fin d), (∀ j, 0 ≤ b.width j ∧ b.width j ≤ 1) ∧ u ≤ frameCubeSide b w}
  have hRaw : raw.Finite := finite_uniform_frameCube_labels 1 u hu
  have hRel := (relativeWhitneyLargeLabels_finite_and_count d hA hu minLevel).1
  apply (finite_univ.prod (hRaw.prod hRel)).subset
  rintro ⟨m,w,k,i⟩ ⟨x,hx,h⟩
  let b := initialFrameBox x m.val
  have hb (j : Fin d) : 0 ≤ b.width j ∧ b.width j ≤ 1 :=
    ⟨initialFrameBox_width_nonneg hx m.val j, initialFrameBox_width_le_one hx m.val j⟩
  have hs : 0 ≤ frameCubeSide b w := frameCubeSide_nonneg (fun j => (hb j).1) w
  let j : Fin d := ⟨0, NeZero.pos d⟩
  have hs₁ : frameCubeSide b w ≤ 1 := (frameCubeSide_le_pitch (fun j => (hb j).1) w).trans
    ((Finset.inf'_le _ (Finset.mem_univ j)).trans (hb j).2)
  have huRaw : u ≤ frameCubeSide b w :=
    h.2.trans (mul_le_of_le_one_right hs (resetOctadicSide_le_one k))
  have huRel : u ≤ resetOctadicSide k :=
    h.2.trans (mul_le_of_le_one_left (resetOctadicSide_pos k).le hs₁)
  exact ⟨mem_univ _, ⟨b, hb, huRaw⟩, h.1, huRel⟩

end

end ABG5
