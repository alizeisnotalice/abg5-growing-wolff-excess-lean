module

public import ABG5.HighSeedGeometry
public import ABG5.G26ActiveSeamProvenance

/-! Removing an inward cap overlap without changing the actual old cutoffs. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.OrganizedSites ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.RoundedGenerator
open ABG4.SixFaces Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- The old high prototype clipped strictly below the wider support
slope. All omitted points are already present in the inward phase. -/
def nativeClippedMotion (B : GeneratorBounds t) : ResetMotion 3 Unit (HighLabel t) :=
  { motion B with
    prototype := (motion B).prototype ∩ resetDoublePyramid (sweepUnitBase 2) (3/20)
    open_prototype := (motion B).open_prototype.inter (isOpen_resetDoublePyramid _ _)
    prototype_bound := fun z hz => (motion B).prototype_bound z hz.1
    foot_bound := fun z hz => (motion B).foot_bound z hz.1 }

theorem nativeClippedMotion_width (B : GeneratorBounds t) (w : List (HighLabel t)) :
    (nativeClippedMotion B).siteWidth () w = (motion B).siteWidth () w := rfl

theorem nativeClippedMotion_wordMap (B : GeneratorBounds t) (w : List (HighLabel t)) :
    (nativeClippedMotion B).wordMap () w = (motion B).wordMap () w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext z
    change _ + _ • (localPlacement a).frame ((nativeClippedMotion B).wordMap () w z) =
      _ + _ • (localPlacement a).frame ((motion B).wordMap () w z)
    rw [ih]
    rfl

theorem nativeClippedMotion_ratio_pos (B : GeneratorBounds t) (i : HighLabel t) :
    0 < (nativeClippedMotion B).ratio () i := octadicScale_pos _

private theorem native_motion_ratio_pos (B : GeneratorBounds t) (i : HighLabel t) :
    0 < (motion B).ratio () i := octadicScale_pos _

private theorem native_motion_piece_nil (B : GeneratorBounds t) :
    (motion B).piece () [] = (motion B).prototype := by
  ext z
  rw [ResetMotion.mem_piece_iff]
  simp [ResetMotion.physicalWidth, show (motion B).amplitude () = 1 from rfl, ResetMotion.wordMap]

private theorem native_prototype_omitted_inward (B : GeneratorBounds t)
    {z : Ambient 3} (hz : z ∈ (motion B).prototype)
    (hNot : z ∉ resetDoublePyramid (sweepUnitBase 2) (3/20)) : z ∈ upperHalfSpace 2 := by
  by_contra hUp
  have hFluid : z ∈ (motion B).fluid () := by
    rw [(motion B).fluid_eq_motionDomain]
    have hPiece : z ∈ (motion B).piece () [] := by rwa [native_motion_piece_nil]
    exact Or.inr (mem_iUnion_of_mem [] hPiece)
  have hThin := low_part_in_thin_root B ⟨hFluid,hUp⟩
  have hP : z ∈ horizontalPyramid := hz.1
  apply hNot
  apply (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3/20) z).mpr
  intro i
  have hp : |z (Fin.last 2)| < (1/5:ℝ) * (1/2 - |z i.castSucc|) := hP i
  have hg : 0 < 1/2 - |z i.castSucc| := by linarith [abs_nonneg (z (Fin.last 2))]
  have h := (hThin i).2
  simp only [pyramidHeight,pyramidWallGap,PiLp.zero_apply,sub_zero] at h
  exact h.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hg)

private theorem native_word_son_into_prototype (B : GeneratorBounds t) (a : HighLabel t)
    {z : Ambient 3} (hz : z ∈ horizontalPyramid) (hUp : z ∈ upperHalfSpace 2) :
    (motion B).wordMap () [a] z ∈ (motion B).prototype := by
  let f := localFacet B a
  have h := graphCap_inter_chart_of_affineFacet _ _ f.cell f.nested f.projected f.center
    f.normalScale_pos f.normal
  have hIn : (localPlacement a).chart z ∈ (localPlacement a).chart '' oldFluid :=
    ⟨z,⟨hz,hUp⟩,rfl⟩
  rw [← h] at hIn
  change (localPlacement a).chart z ∈ (motion B).prototype
  exact hIn.1

/-- At every literal octadic width cutoff, clipping the inward overlaps
does not change the old three-dimensional domain. -/
theorem nativeClippedMotion_widthCutoff_eq (B : GeneratorBounds t) (m : ℕ) :
    (nativeClippedMotion B).widthCutoff () m = (motion B).widthCutoff () m := by
  let G := motion B
  let H := nativeClippedMotion B
  have hPos (w : List (HighLabel t)) : 0 < G.physicalWidth () w := by
    simpa only [ResetMotion.physicalWidth, show G.amplitude () = 1 from rfl, mul_one] using
      G.positive_word_width () (native_motion_ratio_pos B) w
  have hPos' (w : List (HighLabel t)) : 0 < H.physicalWidth () w := hPos w
  have hNewPiece (w : List (HighLabel t)) (x : Ambient 3) :
      x ∈ H.piece () w ↔ ∃ z ∈ H.prototype, G.wordMap () w z = x := by
    rw [H.mem_piece_iff, nativeClippedMotion_wordMap]
    simp only [hPos' w,true_and,show H.amplitude () = 1 from rfl,one_smul,G]
  have hOldPiece (w : List (HighLabel t)) (x : Ambient 3) :
      x ∈ G.piece () w ↔ ∃ z ∈ G.prototype, G.wordMap () w z = x := by
    rw [G.mem_piece_iff]
    simp only [hPos w,true_and,show G.amplitude () = 1 from rfl,one_smul]
  have hInsert (w : List (HighLabel t)) (hw : resetOctadicSide m ≤ G.siteWidth () w)
      (z : Ambient 3) (hz : z ∈ G.prototype) : G.wordMap () w z ∈ H.widthCutoff () m := by
    induction w using List.reverseRecOn generalizing z with
    | nil =>
      by_cases h : z ∈ resetDoublePyramid (sweepUnitBase 2) (3/20)
      · exact (H.mem_widthCutoff_iff () m _).mpr
          (Or.inr ⟨[],hw,(hNewPiece [] _).mpr ⟨z,⟨hz,h⟩,rfl⟩⟩)
      · exact (H.mem_widthCutoff_iff () m _).mpr (Or.inl (native_prototype_omitted_inward B hz h))
    | append_singleton w a ih =>
      by_cases h : z ∈ resetDoublePyramid (sweepUnitBase 2) (3/20)
      · exact (H.mem_widthCutoff_iff () m _).mpr
          (Or.inr ⟨w++[a],hw,(hNewPiece _ _).mpr ⟨z,⟨hz,h⟩,rfl⟩⟩)
      · rw [G.wordMap_append]
        have hw' := hw.trans (G.width_le_of_prefix () (show w <+: w++[a] from ⟨[a],rfl⟩))
        exact ih hw' _ (native_word_son_into_prototype B a hz.1
          (native_prototype_omitted_inward B hz h))
  ext x
  constructor
  · intro hx
    rcases (H.mem_widthCutoff_iff () m x).mp hx with h | ⟨w,hw,hxw⟩
    · exact (G.mem_widthCutoff_iff () m x).mpr (Or.inl h)
    · obtain ⟨z,hz,rfl⟩ := (hNewPiece w x).mp hxw
      exact (G.mem_widthCutoff_iff () m _).mpr
        (Or.inr ⟨w,hw,(hOldPiece w _).mpr ⟨z,hz.1,rfl⟩⟩)
  · intro hx
    rcases (G.mem_widthCutoff_iff () m x).mp hx with h | ⟨w,hw,hxw⟩
    · exact (H.mem_widthCutoff_iff () m x).mpr (Or.inl h)
    · obtain ⟨z,hz,rfl⟩ := (hOldPiece w x).mp hxw
      exact hInsert w hw z hz

private theorem native_unitPyramid_eq_horizontalPyramid :
    resetDoublePyramid (sweepUnitBase 2) (1/5) = horizontalPyramid := by
  ext z
  rw [sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5)]
  rfl

private theorem nativeClippedMotion_piece_nil (B : GeneratorBounds t) :
    (nativeClippedMotion B).piece () [] = (nativeClippedMotion B).prototype := by
  ext z
  rw [ResetMotion.mem_piece_iff]
  simp [ResetMotion.physicalWidth, show (nativeClippedMotion B).amplitude () = 1 from rfl,
    ResetMotion.wordMap]

theorem nativeClippedMotion_rootFrozen_eq (B : GeneratorBounds t) :
    (nativeClippedMotion B).base ∪ (nativeClippedMotion B).piece () [] =
      (motion B).base ∪ (motion B).piece () [] := by
  rw [nativeClippedMotion_piece_nil, native_motion_piece_nil]
  ext z
  change (z ∈ upperHalfSpace 2 ∨
    (z ∈ (motion B).prototype ∧ z ∈ resetDoublePyramid (sweepUnitBase 2) (3/20))) ↔
    (z ∈ upperHalfSpace 2 ∨ z ∈ (motion B).prototype)
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hz : z ∈ resetDoublePyramid (sweepUnitBase 2) (3/20)
      · exact Or.inr ⟨h,hz⟩
      · exact Or.inl (native_prototype_omitted_inward B h hz)

private theorem native_placedWord_singleton (B : GeneratorBounds t) (a : HighLabel t) :
    ((nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) [a] :
      Ambient 3 → Ambient 3) = (localPlacement a).chart := by
  funext z
  rw [ResetMotion.placedWord, ResetMotion.wordSimilarity_apply, nativeClippedMotion_wordMap]
  rfl

/-- The native first-generation support uses the full original aperture
while the smaller cap changes no literal frozen cutoff. -/
theorem nativeClippedMotion_first_geometry (B : GeneratorBounds t) :
    let H := nativeClippedMotion B
    let R := resetDoublePyramid (sweepUnitBase 2) (1/5)
    let h := nativeClippedMotion_ratio_pos B
    (∀ a, H.placedWord () h [a] '' R ⊆ R) ∧
    Pairwise (fun a c => Disjoint (H.placedWord () h [a] '' R) (H.placedWord () h [c] '' R)) ∧
    (∀ a z, z ∈ R → (H.placedWord () h [a] z ∈ H.base ∪ H.piece () [] ↔ z ∈ H.base)) := by
  intro H R h
  have hReq : R = horizontalPyramid := native_unitPyramid_eq_horizontalPyramid
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [native_placedWord_singleton, hReq]
    exact (localFacet B a).nested
  · intro a c hac
    rw [native_placedWord_singleton, native_placedWord_singleton, hReq]
    exact (geometry B 1).siblings (highRules t).root a.val c.val
      ((high_allowed [] a.val).mpr a.property) ((high_allowed [] c.val).mpr c.property)
      (fun hh => hac (Subtype.ext hh))
  · intro a z hz
    rw [native_placedWord_singleton, nativeClippedMotion_rootFrozen_eq, native_motion_piece_nil]
    have hzP := hReq ▸ hz
    let f := localFacet B a
    have hzI : (localPlacement a).chart z ∈ (localPlacement a).chart '' horizontalPyramid :=
      mem_image_of_mem _ hzP
    have hzOut := f.nested hzI
    have h := graphCap_inter_chart_of_affineFacet _ _ f.cell f.nested f.projected f.center
      f.normalScale_pos f.normal
    change ((localPlacement a).chart z ∈ upperHalfSpace 2 ∪ graphCap (positiveProfile B)) ↔
      z ∈ upperHalfSpace 2
    constructor
    · intro hzF
      have hCap : (localPlacement a).chart z ∈ graphCap (positiveProfile B) := by
        rcases hzF with hU | hCap
        · exact ⟨hzOut,((positiveProfile B).height_nonpos _).trans_lt hU⟩
        · exact hCap
      have hp : (localPlacement a).chart z ∈ (localPlacement a).chart '' oldFluid :=
        h ▸ ⟨hCap,hzI⟩
      exact ((localPlacement a).chart.injective.mem_set_image.mp hp).2
    · intro hU
      have hp : (localPlacement a).chart z ∈ (localPlacement a).chart '' oldFluid :=
        ⟨z,⟨hzP,hU⟩,rfl⟩
      exact Or.inr ((h.symm ▸ hp).1)

/-- The old high cutoff frontier is locally a genuine activated
prototype facet or a rim of that word, in the original physical
coordinates and exact width bins. -/
theorem native_widthCutoff_active_word_provenance (B : GeneratorBounds t) (m : ℕ)
    {x : Ambient 3} (hx : x ∈ frontier ((motion B).widthCutoff () m)) :
    let H := nativeClippedMotion B
    let h := nativeClippedMotion_ratio_pos B
    let R := resetDoublePyramid (sweepUnitBase 2) (1/5)
    (∃ w, resetOctadicSide m ≤ (motion B).siteWidth () w ∧ x ∈ closure (H.piece () w) ∧
      x ∈ H.placedWord () h w '' (⋃ i : Fin 2, ⋃ e : Bool, pyramidWallEdge 0 1 i e)) ∨
    (∃ w, resetOctadicSide m ≤ (motion B).siteWidth () w ∧ x ∈ H.placedSupport () h R w ∧
      x ∈ frontier (H.placedFrozen () h w) ∧
      ∃ V : Set (Ambient 3), IsOpen V ∧ x ∈ V ∧
        (motion B).widthCutoff () m ∩ V = H.placedFrozen () h w ∩ V) := by
  intro H h R
  obtain ⟨hInside,hDis,hFlat⟩ := nativeClippedMotion_first_geometry B
  have hPiece : H.piece () [] ⊆ resetDoublePyramid (sweepUnitBase 2) (3/20) := by
    rw [nativeClippedMotion_piece_nil]
    exact inter_subset_right
  have hFront : x ∈ frontier (H.widthCutoff () m) := by
    rwa [nativeClippedMotion_widthCutoff_eq]
  have hProv := H.widthCutoff_active_word_provenance () h (by decide : 0 < 2)
    (by norm_num : (0:ℝ) < 3/20) (by norm_num : (3/20:ℝ) < 1/5)
    hPiece hInside hDis hFlat m hFront
  rcases hProv with he | ⟨w,hw,hS,hF,_,V,hV,hxV,hEq⟩
  · exact Or.inl he
  · have hCut : H.widthCutoff () m = (motion B).widthCutoff () m := nativeClippedMotion_widthCutoff_eq B m
    rw [hCut] at hEq
    exact Or.inr ⟨w,hw,hS,hF,V,hV,hxV,hEq⟩

private theorem nativeClippedMotion_piece_root_in_support (B : GeneratorBounds t) :
    (nativeClippedMotion B).piece () [] ⊆ resetDoublePyramid (sweepUnitBase 2) (1/5) := by
  rw [nativeClippedMotion_piece_nil]
  intro z hz
  have hSmall : z ∈ resetDoublePyramid (sweepUnitBase 2) (3/20) := hz.2
  apply (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5) z).mpr
  intro i
  have hi := (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 3/20) z).mp hSmall i
  have hg := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hi) (by norm_num)
  exact hi.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hg.le)

/-- Native old-chart centers in each width bin are separated in the
actual three-dimensional placement. -/
theorem native_widthBin_centers_separated (B : GeneratorBounds t) (k : ℕ)
    {v w : List (HighLabel t)} (hne : v ≠ w)
    (hv₁ : resetOctadicSide (k+1) < (motion B).siteWidth () v)
    (hv₂ : (motion B).siteWidth () v ≤ resetOctadicSide k)
    (hw₁ : resetOctadicSide (k+1) < (motion B).siteWidth () w)
    (hw₂ : (motion B).siteWidth () w ≤ resetOctadicSide k) :
    (1/160:ℝ)*resetOctadicSide k ≤
      dist ((motion B).wordMap () v 0) ((motion B).wordMap () w 0) := by
  let H := nativeClippedMotion B
  let h := nativeClippedMotion_ratio_pos B
  let R := resetDoublePyramid (sweepUnitBase 2) (1/5)
  obtain ⟨hInside,hDis,hFlat⟩ := nativeClippedMotion_first_geometry B
  let L := H.markedCutoffLayout_of_normalized_sites () h R
    (nativeClippedMotion_piece_root_in_support B) hInside hDis hFlat
  have hPair := L.widthBin_pairwiseDisjoint (show H.contraction ≤ 1/8 by
    change (1:ℝ)/8 ≤ 1/8
    rfl) k (show v ∈ _ from ⟨hv₁,hv₂⟩) (show w ∈ _ from ⟨hw₁,hw₂⟩) hne
  have hBall : ball (0 : Ambient 3) (1/20) ⊆ R := by
    intro z hz
    have hNorm : ‖z‖ < 1/20 := by simpa only [mem_ball,dist_zero_right] using hz
    have hCoord (i : Fin 3) : |z i| < 1/20 :=
      (show |z i| ≤ ‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans_lt hNorm
    change z ∈ resetDoublePyramid (sweepUnitBase 2) (1/5)
    apply (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5) z).mpr
    intro i
    linarith [hCoord i.castSucc,hCoord (Fin.last 2)]
  have hAt (u : List (HighLabel t)) (p : Ambient 3) :
      dist p (H.wordMap () u 0) < H.siteWidth () u*(1/20) → p ∈ L.support u := by
    intro hp
    cases u with
    | nil => exact L.root_support.symm ▸ mem_univ _
    | cons a u =>
      let E := H.placedWord () h (a::u)
      obtain ⟨z,rfl⟩ := E.surjective p
      change E z ∈ E '' R
      refine mem_image_of_mem E (hBall ?_)
      rw [show E z = H.wordMap () (a::u) z by simp only [E,ResetMotion.placedWord,ResetMotion.wordSimilarity_apply],
        H.wordMap_dist] at hp
      exact (lt_of_mul_lt_mul_left hp (H.siteWidth_bounds () (a::u)).1)
  have hWidth : (1/160:ℝ)*resetOctadicSide k < H.siteWidth () v*(1/20) := by
    have hv' := mul_lt_mul_of_pos_right hv₁ (show (0:ℝ) < 1/20 by norm_num)
    change resetOctadicSide (k+1)*(1/20) < H.siteWidth () v*(1/20) at hv'
    convert hv' using 1
    simp only [resetOctadicSide,pow_succ]
    ring
  by_contra! hd
  have hdist : dist (H.wordMap () w 0) (H.wordMap () v 0) < H.siteWidth () v*(1/20) := by
    rw [show H.wordMap () w = (motion B).wordMap () w from nativeClippedMotion_wordMap B w,
      show H.wordMap () v = (motion B).wordMap () v from nativeClippedMotion_wordMap B v,dist_comm]
    exact hd.trans hWidth
  have hV := hAt v _ hdist
  have hW := hAt w (H.wordMap () w 0) (by simpa only [dist_self] using
    (mul_pos (H.positive_word_width () h w) (show (0:ℝ) < 1/20 by norm_num)))
  exact (disjoint_left.mp hPair) hV hW

/-- A native rim or local prototype germ is recorded in a ball at the
corresponding old width. The physical center is the original word map. -/
theorem native_widthCutoff_recording_radius (B : GeneratorBounds t)
    (w : List (HighLabel t)) {x : Ambient 3}
    (hx : x ∈ closure ((nativeClippedMotion B).piece () w) ∨
      x ∈ (nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) w ''
        resetDoublePyramid (sweepUnitBase 2) (1/5)) :
    dist x ((motion B).wordMap () w 0) ≤ 5*(motion B).siteWidth () w := by
  have h := (nativeClippedMotion B).activated_word_recording_radius ()
    (nativeClippedMotion_ratio_pos B) (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5)
    (nativeClippedMotion_piece_root_in_support B) w hx
  rw [nativeClippedMotion_wordMap,nativeClippedMotion_width] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) ((motion B).siteWidth_bounds () w).1)

end

end ABG5.HighSeedReference
