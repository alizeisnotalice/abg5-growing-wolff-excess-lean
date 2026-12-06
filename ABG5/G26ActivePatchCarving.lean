module

public import ABG5.G26ActiveSeamProvenance

/-! Native facet patches carved only by the actual active child apertures. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric

noncomputable section

variable {d : ℕ}

private theorem frontier_upperHalfSpace_at_height_zero {z : Ambient (d+1)}
    (hz : z ∈ frontier (upperHalfSpace d)) : z (Fin.last d) = 0 := by
  have h : frontier (upperHalfSpace d) ⊆ {x : Ambient (d+1) | 0 = x (Fin.last d)} :=
    frontier_lt_subset_eq continuous_const (PiLp.continuous_apply 2 _ _)
  exact (show 0 = z (Fin.last d) from h hz).symm

/-- Flatness on a wider signed aperture makes the boundary of the deleted
aperture meet the parent frontier only at its genuine basal rim. -/
theorem frontier_physical_aperture_on_basal_rim (hd : 0 < d)
    {V : Set (Ambient (d+1))} (pose : Ambient (d+1) ≃ₜ Ambient (d+1))
    {b B : ℝ} (hb : 0 < b) (hWide : b < B)
    (hFlat : ∀ z ∈ resetDoublePyramid (sweepUnitBase d) B,
      pose z ∈ V ↔ z ∈ upperHalfSpace d) :
    frontier V ∩ (closure (pose '' resetDoublePyramid (sweepUnitBase d) b) \
      (pose '' resetDoublePyramid (sweepUnitBase d) b)) ⊆
      pose '' (⋃ i : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 i s) := by
  intro x hx
  let P := resetDoublePyramid (sweepUnitBase d) B
  let S := resetDoublePyramid (sweepUnitBase d) b
  obtain ⟨z,rfl⟩ := pose.surjective x
  have hcl : z ∈ closure S := by
    have h := hx.2.1
    change pose z ∈ closure (pose '' S) at h
    rw [← pose.image_closure,pose.injective.mem_set_image] at h
    exact h
  have hzNot : z ∉ S := by
    intro h
    exact hx.2.2 (mem_image_of_mem pose h)
  refine ⟨z,?_,rfl⟩
  by_cases hz : z ∈ P
  · have hEq : (pose ⁻¹' V) ∩ P = upperHalfSpace d ∩ P := by
      ext y
      exact and_congr_left (hFlat y)
    have hOpen : IsOpen P := isOpen_resetDoublePyramid _ _
    have hBoundary : frontier (pose ⁻¹' V) ∩ P = frontier (upperHalfSpace d) ∩ P := by
      rw [← frontier_inter_open_inter hOpen,hEq,frontier_inter_open_inter hOpen]
    have hf : z ∈ frontier (pose ⁻¹' V) := by
      rw [← pose.preimage_frontier]
      exact hx.1
    have hzUpper : z ∈ frontier (upperHalfSpace d) :=
      (show z ∈ frontier (upperHalfSpace d) ∩ P from hBoundary ▸ ⟨hf,hz⟩).1
    have hHeight := frontier_upperHalfSpace_at_height_zero hzUpper
    exfalso
    apply hzNot
    apply (sweepUnitPyramid_mem_iff hd hb z).mpr
    intro i
    have h := (sweepUnitPyramid_mem_iff hd (hb.trans hWide) z).mp hz i
    rw [hHeight,abs_zero] at h ⊢
    exact mul_pos hb (pos_of_mul_pos_right h (hb.trans hWide).le)
  · exact closure_thin_unitPyramid_outside_support hd hb hWide ⟨hcl,hz⟩

/-- Carve a native facet by deleting only the closures of the activated
child apertures. Its relative frontier comes from the native facet
frontier or from a true transported child basal rim. -/
theorem native_facet_carve_frontier {J : Type*}
    (hd : 0 < d) {V : Set (Ambient (d+1))} (emb : Ambient d → Ambient (d+1)) (hEmb : Continuous emb)
    {patch : Set (Ambient d)} (hOpen : IsOpen patch) (hPatch : emb '' patch ⊆ frontier V)
    (active : Finset J) (pose : J → Ambient (d+1) ≃ₜ Ambient (d+1))
    {b B : ℝ} (hb : 0 < b) (hWide : b < B)
    (hFlat : ∀ j ∈ active, ∀ z ∈ resetDoublePyramid (sweepUnitBase d) B,
      pose j z ∈ V ↔ z ∈ upperHalfSpace d) :
    let S (j : J) := pose j '' resetDoublePyramid (sweepUnitBase d) b
    let carve := patch \ emb ⁻¹' (⋃ j ∈ active, closure (S j))
    IsOpen carve ∧ carve ⊆ patch ∧
      emb '' frontier carve ⊆ (emb '' frontier patch) ∪
        ⋃ j ∈ active, pose j '' (⋃ i : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 i s) := by
  intro S carve
  let Z := ⋃ j ∈ active, closure (S j)
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  refine ⟨hOpen.sdiff (hZ.preimage hEmb),sdiff_subset,?_⟩
  rintro x ⟨v,hv,rfl⟩
  have hB' : frontier carve ⊆ frontier patch ∪ frontier (emb ⁻¹' Z) := by
    change frontier (patch ∩ (emb ⁻¹' Z)ᶜ) ⊆ _
    intro q hq
    rcases frontier_inter_subset patch ((emb ⁻¹' Z)ᶜ) hq with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr (frontier_compl (emb ⁻¹' Z) ▸ hh.2)
  rcases hB' hv with h | h
  · exact Or.inl ⟨v,h,rfl⟩
  · apply Or.inr
    have hZf : emb v ∈ frontier Z := hEmb.frontier_preimage_subset Z h
    obtain ⟨j,hj,hjFront⟩ := mem_iUnion₂.mp (active.frontier_biUnion_subset (fun j ↦ closure (S j)) hZf)
    have hClosure : emb v ∈ closure (S j) := by
      have hh := hjFront.1
      rw [(isClosed_closure : IsClosed (closure (S j))).closure_eq] at hh
      exact hh
    have hSj : IsOpen (S j) := (pose j).isOpenMap _ (isOpen_resetDoublePyramid _ _)
    have hOutside : emb v ∉ S j := fun hh ↦ hjFront.2
      (interior_mono subset_closure (hSj.interior_eq.symm ▸ hh))
    have hParent : emb v ∈ frontier V := by
      have hSub : patch ⊆ emb ⁻¹' frontier V := fun z hz ↦ hPatch (mem_image_of_mem emb hz)
      exact closure_minimal hSub (isClosed_frontier.preimage hEmb)
        (closure_mono (show carve ⊆ patch from sdiff_subset) hv.1)
    exact mem_iUnion₂.mpr ⟨j,hj,frontier_physical_aperture_on_basal_rim hd (pose j) hb hWide
      (hFlat j hj) ⟨hParent,hClosure,hOutside⟩⟩

/-- Removing the closures of just the retained immediate children leaves
an open region where the cutoff is literally the parent's frozen phase.
The region discards no point due to a remote sign-plane extension. -/
theorem MarkedCutoffLayout.widthCutoff_agrees_on_native_carve
    {X I : Type*} [TopologicalSpace X] {G : ResetMotion (d+1) X I} {u : X}
    (H : MarkedCutoffLayout G u) (m : ℕ) (w : List I)
    (hOpen : IsOpen (H.support w)) (hW : resetOctadicSide m ≤ G.siteWidth u w) :
    let A := {v : List I | resetOctadicSide m ≤ G.siteWidth u v ∧ ∃ i, v = w++[i]}
    let V := H.support w \ (⋃ v ∈ A, closure (H.support v))
    A.Finite ∧ IsOpen V ∧ G.widthCutoff u m ∩ V = H.frozen w ∩ V := by
  classical
  intro A V
  have hA : A.Finite := (G.finite_widthCutoff_words u m).subset (fun _ h ↦ h.1)
  have hCl : IsClosed (⋃ v ∈ A, closure (H.support v)) := by
    rw [← hA.coe_toFinset]
    exact isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  refine ⟨hA,hOpen.sdiff hCl,?_⟩
  ext x
  apply and_congr_left
  intro hx
  rw [G.mem_widthCutoff_iff, H.frozen_iff_ancestors hx.1]
  apply or_congr_right
  constructor
  · rintro ⟨v,hv,hPiece⟩
    by_cases hP : v <+: w
    · exact ⟨v,hP,hPiece⟩
    · have hSup := H.piece_supported v hPiece
      have hP' : w <+: v := by
        by_contra hh
        exact Set.disjoint_left.mp (H.disjoint v w hP hh) hSup hx.1
      obtain ⟨s,rfl⟩ := hP'
      cases s with
      | nil => exact (hP (List.append_nil _ ▸ List.prefix_rfl)).elim
      | cons i s =>
          have hPref : w++[i] <+: w++i::s := ⟨s,by simp⟩
          have hChild : w++[i] ∈ A := ⟨hv.trans (G.width_le_of_prefix u hPref),i,rfl⟩
          exact (hx.2 (mem_iUnion₂.mpr ⟨w++[i],hChild,
            subset_closure (H.support_mono_prefix hPref hSup)⟩)).elim
  · rintro ⟨v,hv,hPiece⟩
    exact ⟨v,hW.trans (G.width_le_of_prefix u hv),hPiece⟩

/-- Apart from genuine activated rims, the actual cutoff frontier is
covered by the native frozen charts after deleting their retained child
closure apertures. Wider first-generation flatness is transported to the
larger aperture of every activated child. -/
theorem ResetMotion.widthCutoff_frontier_in_native_carve_or_rim
    {X I : Type*} [TopologicalSpace X] (G : ResetMotion (d+1) X I) (u : X)
    (h : ∀ i, 0 < G.ratio u i) (hd : 0 < d) {η b B : ℝ}
    (hη : 0 < η) (hηb : η < b) (hWide : b < B)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase d) η)
    (hIn : ∀ i, G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase d) b ⊆
      resetDoublePyramid (sweepUnitBase d) b)
    (hDis : Pairwise fun i j ↦ Disjoint (G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase d) b)
      (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase d) b))
    (hFlat : ∀ i z, z ∈ resetDoublePyramid (sweepUnitBase d) B →
      (G.placedWord u h [i] z ∈ G.base ∪ G.piece u [] ↔ z ∈ upperHalfSpace d))
    (hBase : G.base = upperHalfSpace d)
    (m : ℕ) {x : Ambient (d+1)} (hx : x ∈ frontier (G.widthCutoff u m)) :
    let P := resetDoublePyramid (sweepUnitBase d) b
    let rim := ⋃ k : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 k s
    (∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧ x ∈ G.placedWord u h w '' rim ∧
      x ∈ closure (G.placedWord u h w '' P)) ∨
      ∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧ x ∈ G.placedSupport u h P w ∧
        x ∈ frontier (G.placedFrozen u h w) ∧
        ∀ i, resetOctadicSide m ≤ G.siteWidth u (w++[i]) →
          x ∉ closure (G.placedWord u h (w++[i]) '' P) := by
  intro P rim
  have hb := hη.trans hηb
  have hP : P ⊆ resetDoublePyramid (sweepUnitBase d) B := by
    intro z hz
    have h := (sweepUnitPyramid_mem_iff hd hb z).mp hz
    apply (sweepUnitPyramid_mem_iff hd (hb.trans hWide) z).mpr
    intro i
    have hi := pos_of_mul_pos_right ((abs_nonneg _).trans_lt (h i)) hb.le
    exact (h i).trans (mul_lt_mul_of_pos_right hWide hi)
  have hSmallFlat (i : I) (z : Ambient (d+1)) (hz : z ∈ P) :
      G.placedWord u h [i] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base := by
    rw [hFlat i z (hP hz),hBase]
  have hSeen := G.widthCutoff_active_word_provenance u h hd hη hηb hPiece hIn hDis hSmallFlat m hx
  by_cases hR : ∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧ x ∈ G.placedWord u h w '' rim ∧
      x ∈ closure (G.placedWord u h w '' P)
  · exact Or.inl hR
  rcases hSeen with ⟨w,hw,hCl,hRim⟩ | ⟨w,hw,hSup,hFr,hMax,_⟩
  · have hSub : G.piece u w ⊆ G.placedWord u h w '' P := by
      have hEq : G.piece u w = G.placedWord u h w '' G.piece u [] := by
        change G.piece u w = (G.wordSimilarity u w (G.positive_word_width u h w)) '' G.piece u []
        simpa only [List.append_nil] using
          (G.image_piece_wordSimilarity u w [] (G.positive_word_width u h w)).symm
      rw [hEq]
      exact image_mono (hPiece.trans (fun z hz ↦ by
        apply (sweepUnitPyramid_mem_iff hd hb z).mpr
        intro i
        have hi := (sweepUnitPyramid_mem_iff hd hη z).mp hz i
        have hGap := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hi) hη.le
        exact hi.trans (mul_lt_mul_of_pos_right hηb hGap)))
    exact (hR ⟨w,hw,hRim,closure_mono hSub hCl⟩).elim
  · refine Or.inr ⟨w,hw,hSup,hFr,?_⟩
    intro i hi hCl
    have hOutside : x ∉ G.placedWord u h (w++[i]) '' P := by
      intro hX
      have hh := hMax (w++[i]) hi (show x ∈ G.placedSupport u h P (w++[i]) from by
        cases w <;> exact hX)
      simp at hh
    have hTransport (z : Ambient (d+1)) (hz : z ∈ resetDoublePyramid (sweepUnitBase d) B) :
        G.placedWord u h (w++[i]) z ∈ G.placedFrozen u h w ↔ z ∈ upperHalfSpace d := by
      rw [G.placedWord_append u h w [i],ResetMotion.placedFrozen,
        (G.placedWord u h w).injective.mem_set_image]
      exact hFlat i z hz
    have hRim := frontier_physical_aperture_on_basal_rim hd (G.placedWord u h (w++[i]))
      hb hWide hTransport ⟨hFr,hCl,hOutside⟩
    exact hR ⟨w++[i],hi,hRim,hCl⟩

end

end ABG5
