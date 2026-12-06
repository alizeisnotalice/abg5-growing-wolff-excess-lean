module

public import ABG5.G26ActivePatchCarving
public import ABG5.G26SweptNativeChart

/-! Localization of one fixed prototype atlas to the actual retained words. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

private theorem nativeAperture_mono {d : ℕ} (Q : Set (Ambient d)) {b B : ℝ} (h : b ≤ B) :
    resetDoublePyramid Q b ⊆ resetDoublePyramid Q B := fun _ hx ↦
  hx.trans_le (mul_le_mul_of_nonneg_right h infDist_nonneg)

/-- The physical local window of a retained word after deleting its
retained immediate child aperture closures. -/
def ResetMotion.nativeCutoffCarve {d : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X I) (u : X) (h : ∀ i, 0 < G.ratio u i)
    (P : Set (Ambient (d+1))) (m : ℕ) (w : List I) : Set (Ambient (d+1)) :=
  G.placedSupport u h P w \ (⋃ v ∈ {v : List I | resetOctadicSide m ≤ G.siteWidth u v ∧
    ∃ i, v = w++[i]}, closure (G.placedSupport u h P v))

/-- In a fixed observation window, every actual cutoff frontier point
is on a retained aperture rim, or in the native open carve of a
retained word. In the latter case its native coordinates are covered
by a facet or a seam from a single fixed prototype atlas. -/
theorem ResetMotion.widthCutoff_native_atlas_cover
    {d : ℕ} {X I C S : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X I) (u : X) (h : ∀ i, 0 < G.ratio u i) (hd : 0 < d)
    {η b B : ℝ} (hη : 0 < η) (hηb : η < b) (hWide : b < B)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase d) η)
    (hIn : ∀ i, G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase d) b ⊆
      resetDoublePyramid (sweepUnitBase d) b)
    (hDis : Pairwise fun i j ↦ Disjoint (G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase d) b)
      (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase d) b))
    (hFlat : ∀ i z, z ∈ resetDoublePyramid (sweepUnitBase d) B →
      (G.placedWord u h [i] z ∈ G.base ∪ G.piece u [] ↔ z ∈ upperHalfSpace d))
    (hBase : G.base = upperHalfSpace d) (R : Set (Ambient (d+1)))
    (chart : C → TiltedTerminalChart d) (seam : S → TerminalAffineCut (d+1))
    (hAtlas : ∀ z ∈ frontier (G.base ∪ G.piece u []), z ∈ R ∪ resetDoublePyramid (sweepUnitBase d) b →
      (∃ c, z ∈ (chart c).physicalPatch) ∨ ∃ s, z ∈ (seam s).points)
    (m : ℕ) {x : Ambient (d+1)} (hx : x ∈ frontier (G.widthCutoff u m)) (hxR : x ∈ R) :
    let P := resetDoublePyramid (sweepUnitBase d) b
    let rim := ⋃ k : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 k s
    let V (w : List I) := G.nativeCutoffCarve u h P m w
    (∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧ x ∈ G.placedWord u h w '' rim ∧
      x ∈ closure (G.placedWord u h w '' P)) ∨
      ∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧
        (IsOpen (V w) ∧ x ∈ V w ∧ V w ⊆ G.placedSupport u h P w ∧
          G.widthCutoff u m ∩ V w = G.placedFrozen u h w ∩ V w ∧
          ∀ i, resetOctadicSide m ≤ G.siteWidth u (w++[i]) →
            Disjoint (V w) (closure (G.placedWord u h (w++[i]) '' P))) ∧
        ((∃ c, x ∈ G.placedWord u h w '' (chart c).physicalPatch) ∨
          ∃ s, x ∈ G.placedWord u h w '' (seam s).points) := by
  intro P rim V
  rcases G.widthCutoff_frontier_in_native_carve_or_rim u h hd hη hηb hWide hPiece hIn hDis
    hFlat hBase m hx with hRim | ⟨w,hw,hSup,hF,hCarve⟩
  · exact Or.inl hRim
  let e := G.placedWord u h w
  have hOld : e.symm x ∈ frontier (G.base ∪ G.piece u []) := by
    change x ∈ frontier (e '' (G.base ∪ G.piece u [])) at hF
    rw [← e.image_frontier] at hF
    obtain ⟨y,hy,he⟩ := hF
    rwa [← he,e.symm_apply_apply]
  have hWindow : e.symm x ∈ R ∪ P := by
    cases w with
    | nil =>
        left
        have hE : e (e.symm x) = x := e.apply_symm_apply x
        change G.placedWord u h [] (e.symm x) = x at hE
        rw [ResetMotion.placedWord,G.wordSimilarity_apply] at hE
        change e.symm x = x at hE
        rwa [hE]
    | cons i w =>
        right
        change x ∈ e '' P at hSup
        obtain ⟨z,hz,he⟩ := hSup
        rwa [← he,e.symm_apply_apply]
  have hPwide : P ⊆ resetDoublePyramid (sweepUnitBase d) B := nativeAperture_mono _ hWide.le
  have hPiece' : G.piece u [] ⊆ P := hPiece.trans (nativeAperture_mono _ hηb.le)
  let H := G.markedCutoffLayout_of_normalized_sites u h P hPiece' hIn hDis
    (fun i z hz ↦ by rw [hFlat i z (hPwide hz),hBase])
  have hSupportOpen : IsOpen (H.support w) := by
    cases w with
    | nil => exact isOpen_univ
    | cons i w => exact (G.placedWord u h (i::w)).isOpenMap _ (isOpen_resetDoublePyramid _ _)
  let A := {v : List I | resetOctadicSide m ≤ G.siteWidth u v ∧ ∃ i, v = w++[i]}
  have hRule : IsOpen (V w) ∧ G.widthCutoff u m ∩ V w = H.frozen w ∩ V w :=
    (H.widthCutoff_agrees_on_native_carve m w hSupportOpen hw).2
  have hXV : x ∈ V w := ⟨hSup,by
    intro hxA
    obtain ⟨v,⟨hv,i,rfl⟩,hvC⟩ := mem_iUnion₂.mp hxA
    apply hCarve i hv
    cases w <;> exact hvC⟩
  refine Or.inr ⟨w,hw,⟨hRule.1,hXV,sdiff_subset,hRule.2,?_⟩,?_⟩
  · intro i hi
    refine Set.disjoint_left.mpr fun y hy hyCl ↦ hy.2 (mem_iUnion₂.mpr ?_)
    refine ⟨w++[i],⟨hi,i,rfl⟩,?_⟩
    cases w <;> exact hyCl
  · rcases hAtlas _ hOld hWindow with ⟨i,hi⟩ | ⟨s,hs⟩
    · exact Or.inl ⟨i,e.symm x,hi,e.apply_symm_apply x⟩
    · exact Or.inr ⟨s,e.symm x,hs,e.apply_symm_apply x⟩

/-- Off the actual retained aperture closures, a marked native facet
supplies an affine sign germ for the cutoff itself. The normal is the
literal transport of that prototype facet's oriented normal. -/
theorem ResetMotion.widthCutoff_affine_germ_of_native_facet
    {d : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X I) (u : X) (h : ∀ i, 0 < G.ratio u i)
    (m : ℕ) (w : List I) {V : Set (Ambient (d+1))} (hV : IsOpen V)
    (hEq : G.widthCutoff u m ∩ V = G.placedFrozen u h w ∩ V)
    (c : TiltedTerminalChart d) (hC : c.InsidePositive (G.base ∪ G.piece u []))
    {x : Ambient (d+1)} (hx : x ∈ V) (hFace : x ∈ G.placedWord u h w '' c.physicalPatch) :
    ∃ W : Set (Ambient (d+1)), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∃ L : Ambient (d+1) →L[ℝ] ℝ, L ≠ 0 ∧
        ∀ y ∈ W, y ∈ G.widthCutoff u m ↔ 0 < L (y-x) := by
  let e := G.placedWord u h w
  obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hFace
  let p := resetFrameBasePoint v
  obtain ⟨r,hr,hBall⟩ := hC v hv
  let W := (e '' (c.pose '' ball p r)) ∩ V
  have hW : IsOpen W := (e.isOpenMap _ (c.pose.toHomeomorph.isOpenMap _ isOpen_ball)).inter hV
  have hX : e (c.pose p) ∈ W := ⟨mem_image_of_mem e (mem_image_of_mem c.pose (mem_ball_self hr)),hx⟩
  let T := c.pose.toRealAffineIsometryEquiv.linearIsometryEquiv
  let Q := G.wordTurn w
  let L : Ambient (d+1) →L[ℝ] ℝ := (EuclideanSpace.proj (Fin.last d)).comp
    (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hL : L ≠ 0 := by
    intro hZero
    let z := EuclideanSpace.single (Fin.last d) (1:ℝ)
    have hZ := DFunLike.congr_fun hZero (Q (T z))
    change (T.symm (Q.symm (Q (T z)))) (Fin.last d) = 0 at hZ
    rw [Q.symm_apply_apply,T.symm_apply_apply] at hZ
    simp [z,EuclideanSpace.single] at hZ
  refine ⟨W,hW,hX,inter_subset_right,L,hL,?_⟩
  rintro y ⟨⟨_,⟨z,hz,rfl⟩,rfl⟩,hy⟩
  have hAgreement : e (c.pose z) ∈ G.widthCutoff u m ↔ c.pose z ∈ G.base ∪ G.piece u [] := by
    have H := Set.ext_iff.mp hEq (e (c.pose z))
    change (_ ∧ e (c.pose z) ∈ V) ↔ (e (c.pose z) ∈ e '' (G.base ∪ G.piece u []) ∧ _) at H
    rwa [and_iff_left hy,and_iff_left hy,e.injective.mem_set_image] at H
  have hSub : c.pose z-c.pose p = T (z-p) :=
    (c.pose.toRealAffineIsometryEquiv.map_vsub z p).symm
  have hTest : L (e (c.pose z)-e (c.pose p)) = G.siteWidth u w * z (Fin.last d) := by
    have hE (v : Ambient (d+1)) : e v = G.wordMap u w 0+G.siteWidth u w • Q v := by
      change G.placedWord u h w v = _
      rw [ResetMotion.placedWord,G.wordSimilarity_apply]
      exact G.wordMap_eq u w v
    rw [hE,hE,add_sub_add_left_eq_sub,← smul_sub,← map_sub,hSub]
    change (T.symm (Q.symm (G.siteWidth u w • Q (T (z-p))))) (Fin.last d) = _
    rw [map_smul,Q.symm_apply_apply,map_smul,T.symm_apply_apply]
    have hp0 : p (Fin.last d) = 0 := by simp [p,resetFrameBasePoint]
    simp [PiLp.smul_apply,PiLp.sub_apply,hp0]
  change e (c.pose z) ∈ G.widthCutoff u m ↔ 0 < L (e (c.pose z)-e (c.pose p))
  rw [hAgreement,hBall z hz,hTest,mul_pos_iff_of_pos_left (G.positive_word_width u h w)]

end

end ABG5
