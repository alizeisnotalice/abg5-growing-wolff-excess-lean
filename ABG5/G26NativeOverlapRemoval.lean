module

public import ABG5.G26ActualNativeAtlas
public import ABG5.CenteredAttenuationWorldAddress

/-! Removing redundant inward additions before native terminal recording. -/

@[expose] public section

namespace ABG5

open Harmonic Set

noncomputable section

namespace ResetMotion

variable {d : ℕ} {X J : Type*} [TopologicalSpace X]

/-- Clip the added prototype at the fixed state, leaving the literal
word placements and widths unchanged. -/
def clipNativePrototype (G : ResetMotion (d+1) X J) (t : X)
    (P : Set (Ambient (d+1))) (hP : IsOpen P) : ResetMotion (d+1) X J := by
  let scale : Ambient (d+1) →L[ℝ] Ambient (d+1) := G.amplitude t • ContinuousLinearMap.id ℝ _
  have hScale : (scale : Ambient (d+1) → Ambient (d+1)) = (fun z ↦ G.amplitude t • z) := by
    funext z
    simp [scale]
  have hOpen : IsOpen ((fun z ↦ G.amplitude t • z) ⁻¹' P) := hScale ▸ hP.preimage scale.continuous
  exact { G with
    prototype := G.prototype ∩ (fun z ↦ G.amplitude t • z) ⁻¹' P
    open_prototype := G.open_prototype.inter hOpen
    prototype_bound := fun z hz ↦ G.prototype_bound z hz.1
    foot_bound := fun z hz ↦ G.foot_bound z hz.1 }

theorem clipNativePrototype_piece_nil (G : ResetMotion (d+1) X J) (t : X)
    {P : Set (Ambient (d+1))} (hP : IsOpen P) :
    (G.clipNativePrototype t P hP).piece t [] = G.piece t [] ∩ P := by
  ext x
  rw [mem_inter_iff,(G.clipNativePrototype t P hP).mem_piece_iff,G.mem_piece_iff]
  constructor
  · rintro ⟨h,z,⟨hz,hzP⟩,rfl⟩
    exact ⟨⟨h,z,hz,rfl⟩,hzP⟩
  · rintro ⟨⟨h,z,hz,rfl⟩,hxP⟩
    exact ⟨h,z,⟨hz,hxP⟩,rfl⟩

/-- Removing inward overlap changes neither the root phase nor any old
width cutoff when parent agreement is known on its wider apertures.
Every omitted child point is retained in an actual accepted prefix. -/
theorem clipNativePrototype_widthCutoff (G : ResetMotion (d+1) X J) (t : X)
    (h : ∀ i, 0 < G.ratio t i) {P B : Set (Ambient (d+1))} (hP : IsOpen P)
    (hPiece : G.piece t [] ⊆ B) (hOmit : G.piece t [] \ P ⊆ G.base)
    (hInside : ∀ i, G.placedWord t h [i] '' B ⊆ B)
    (hFlat : ∀ i z, z ∈ B → (G.placedWord t h [i] z ∈ G.base ∪ G.piece t [] ↔ z ∈ G.base)) :
    let H := G.clipNativePrototype t P hP
    H.base ∪ H.piece t [] = G.base ∪ G.piece t [] ∧ ∀ m, H.widthCutoff t m = G.widthCutoff t m := by
  intro H
  have hRoot : H.piece t [] = G.piece t [] ∩ P := G.clipNativePrototype_piece_nil t hP
  have hPhase : H.base ∪ H.piece t [] = G.base ∪ G.piece t [] := by
    change G.base ∪ H.piece t [] = _
    rw [hRoot]
    refine subset_antisymm (union_subset_union Subset.rfl inter_subset_left) ?_
    rintro z (hz | hz)
    · exact Or.inl hz
    · by_cases hp : z ∈ P
      · exact Or.inr ⟨hz,hp⟩
      · exact Or.inl (hOmit ⟨hz,hp⟩)
  refine ⟨hPhase,fun m ↦ ?_⟩
  have hH : ∀ i, 0 < H.ratio t i := h
  have hMap (w : List J) (z : Ambient (d+1)) : H.wordMap t w z = G.wordMap t w z := by
    induction w with
    | nil => rfl
    | cons i w ih =>
        change G.offset t i+G.ratio t i • G.turn i (H.wordMap t w z) =
          G.offset t i+G.ratio t i • G.turn i (G.wordMap t w z)
        rw [ih]
  have hWord (w : List J) : H.placedWord t hH w = G.placedWord t h w := by
    apply Homeomorph.ext
    intro z
    rw [placedWord,H.wordSimilarity_apply,placedWord,G.wordSimilarity_apply,hMap]
  have hPieceH (w : List J) : H.piece t w = G.placedWord t h w '' (G.piece t [] ∩ P) := by
    rw [← hRoot,← hWord]
    exact ((List.append_nil w) ▸ H.image_piece_wordSimilarity t w [] (H.positive_word_width t hH w)).symm
  have hPieceG (w : List J) : G.piece t w = G.placedWord t h w '' G.piece t [] :=
    ((List.append_nil w) ▸ G.image_piece_wordSimilarity t w [] (G.positive_word_width t h w)).symm
  have hInsert (w : List J) (hw : resetOctadicSide m ≤ G.siteWidth t w)
      (z : Ambient (d+1)) (hz : z ∈ B) (hzF : z ∈ G.base ∪ G.piece t []) :
      G.placedWord t h w z ∈ H.widthCutoff t m := by
    induction w using List.reverseRecOn generalizing z with
    | nil =>
        have hIn : z ∈ H.base ∪ H.piece t [] := hPhase.symm ▸ hzF
        rw [placedWord,G.wordSimilarity_apply]
        change z ∈ H.widthCutoff t m
        exact H.mem_widthCutoff_iff t m z |>.mpr (hIn.imp id (fun hR ↦ ⟨[],hw,hR⟩))
    | append_singleton w j ih =>
        by_cases hp : z ∈ G.piece t [] ∩ P
        · exact H.mem_widthCutoff_iff t m _ |>.mpr (Or.inr ⟨w++[j],hw,
            (hPieceH (w++[j])).symm ▸ mem_image_of_mem _ hp⟩)
        · have hzBase : z ∈ G.base := by
            rcases hzF with hB | hR
            · exact hB
            · exact hOmit ⟨hR,fun hP' ↦ hp ⟨hR,hP'⟩⟩
          let y := G.placedWord t h [j] z
          have hy : y ∈ B := hInside j (mem_image_of_mem _ hz)
          have hyF : y ∈ G.base ∪ G.piece t [] := (hFlat j z hz).mpr hzBase
          have hw' := hw.trans (G.width_le_of_prefix t (show w <+: w++[j] from ⟨[j],rfl⟩))
          rw [G.placedWord_append]
          exact ih hw' y hy hyF
  ext x
  rw [H.mem_widthCutoff_iff,G.mem_widthCutoff_iff]
  constructor
  · rintro (hx | ⟨w,hw,hx⟩)
    · exact Or.inl hx
    · have hSub := image_mono (f := G.placedWord t h w) (inter_subset_left : G.piece t [] ∩ P ⊆ G.piece t [])
      exact Or.inr ⟨w,hw,(hPieceG w).symm ▸ hSub (hPieceH w ▸ hx)⟩
  · rintro (hx | ⟨w,hw,hx⟩)
    · exact Or.inl hx
    · obtain ⟨z,hz,rfl⟩ := hPieceG w ▸ hx
      exact (H.mem_widthCutoff_iff t m _).mp (hInsert w hw z (hPiece hz) (Or.inr hz))

end ResetMotion

namespace ResetMotion

/-- The active native view of the actual old cutoff. Only the inward
overlap outside the smaller aperture is removed from its root prototype. -/
def g26NativeActiveView {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1+1) X J) (t : X) (η : ℝ) : ResetMotion (n+1+1) Unit (G.ActiveSite t) :=
  (G.activeMotion t).clipNativePrototype () (resetDoublePyramid (sweepUnitBase (n+1)) (3*η/2))
    (isOpen_resetDoublePyramid _ _)

/-- The actual first-generation contract already supplies the wider
flatness and narrower nested apertures needed for native cutoff recording. -/
theorem CenteredFirstGeneration.g26_nativeView_geometry {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1+1) X J} {t : X} {η B : ℝ}
    (hFirst : G.CenteredFirstGeneration t B η) (hη : 0 < η) (hB : 2*η < B)
    (hBase : G.base = upperHalfSpace (n+1)) :
    let H := G.g26NativeActiveView t η
    let h := G.activeMotion_ratio_pos t
    let P := resetDoublePyramid (sweepUnitBase (n+1)) (2*η)
    (∀ m, H.widthCutoff () m = G.widthCutoff t m) ∧
    H.base ∪ H.piece () [] = G.base ∪ G.piece t [] ∧
    H.base = upperHalfSpace (n+1) ∧
    H.piece () [] ⊆ resetDoublePyramid (sweepUnitBase (n+1)) (3*η/2) ∧
    (∀ i, H.placedWord () h [i] '' P ⊆ P) ∧
    Pairwise (fun i j ↦ Disjoint (H.placedWord () h [i] '' P) (H.placedWord () h [j] '' P)) ∧
    ∀ i z, z ∈ resetDoublePyramid (sweepUnitBase (n+1)) B →
      (H.placedWord () h [i] z ∈ H.base ∪ H.piece () [] ↔ z ∈ upperHalfSpace (n+1)) := by
  intro H h P
  let G₀ := G.activeMotion t
  let wide := resetDoublePyramid (sweepUnitBase (n+1)) B
  let clip := resetDoublePyramid (sweepUnitBase (n+1)) (3*η/2)
  have hBpos : 0 < B := (by linarith : 0 < 2*η).trans hB
  have hOmit : G₀.piece () [] \ clip ⊆ G₀.base := by
    intro x hx
    by_contra hNot
    have hNoUpper : x ∉ upperHalfSpace (n+1) := by
      intro hxUp
      apply hNot
      change x ∈ G.base
      rwa [hBase]
    have hThin := centered_closedThinPyramid_height_le_resetWall hη.le (hFirst.cap_thin ⟨hx.1,hNoUpper⟩)
    have hxWide := hFirst.cap_inside hx.1
    have hWall : 0 < resetWall (sweepUnitBase (n+1)) x := by
      change |x (Fin.last (n+1))| < B*resetWall (sweepUnitBase (n+1)) x at hxWide
      exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt hxWide) hBpos.le
    exact hx.2 (hThin.trans_lt (mul_lt_mul_of_pos_right (by linarith : η < 3*η/2) hWall))
  obtain ⟨hRoot,hWidth⟩ := G₀.clipNativePrototype_widthCutoff () h
    (isOpen_resetDoublePyramid _ _) hFirst.cap_inside hOmit hFirst.child_inside hFirst.flat
  have hRootNative : H.base ∪ H.piece () [] = G₀.base ∪ G₀.piece () [] := hRoot
  have hRootOriginal : G₀.base ∪ G₀.piece () [] = G.base ∪ G.piece t [] := by
    rw [show G₀.base = G.base from rfl,G.activeMotion_piece,List.map_nil]
  have hNative (i : G.ActiveSite t) : H.placedWord () h [i] = G₀.placedWord () h [i] := rfl
  have hPlacement (i : G.ActiveSite t) : ⇑(G₀.placedWord () h [i]) = G.wordMap t [i.val] := by
    funext z
    rw [placedWord,G₀.wordSimilarity_apply,G.activeMotion_wordMap]
    rfl
  have hRootPiece : H.piece () [] = G₀.piece () [] ∩ clip :=
    G₀.clipNativePrototype_piece_nil () (isOpen_resetDoublePyramid _ _)
  have hNarrow : P ⊆ wide := resetDoublePyramid_mono_aperture _ hB.le
  refine ⟨fun m ↦ (hWidth m).trans (G.activeMotion_widthCutoff t m),?_,hBase,
    hRootPiece.symm ▸ inter_subset_right,?_,?_,?_⟩
  · exact hRootNative.trans hRootOriginal
  · intro i
    rw [hNative,hPlacement]
    exact hFirst.wordMap_subset_narrow G hη.le (by linarith) hB.le i.val i.property
  · intro i j hij
    rw [hNative,hNative]
    exact (hFirst.siblings hij).mono (image_mono hNarrow) (image_mono hNarrow)
  · intro i z hz
    rw [hNative,hRootNative]
    exact (hFirst.flat i z hz).trans (by rw [show G₀.base = G.base from rfl,hBase])

end ResetMotion

end

end ABG5
