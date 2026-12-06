module

public import ABG5.G26AffinePrototype
public import ABG5.OctadicMarkedCutoff

/-! The finite cutoff boundary is locally carried by activated charts and their actual rims. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

variable {d : ℕ} {X I : Type*} [TopologicalSpace X]

private theorem resetOctadicSide_decreasing : Antitone resetOctadicSide := by
  intro a b hab
  have he : b = a+(b-a) := (Nat.add_sub_of_le hab).symm
  rw [he,resetOctadicSide,pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem active_side_step (k : ℕ) : resetOctadicSide k = 8*resetOctadicSide (k+1) := by
  rw [resetOctadicSide, resetOctadicSide, pow_succ]
  ring

/-- A finite-width retained predecessor word has one native octadic size
bin at depth at most `m`. The size itself can be non-octadic. -/
theorem exists_unique_activation_width_bin {m : ℕ} {s : ℝ}
    (hLow : resetOctadicSide m ≤ s) (hHigh : s ≤ 1) :
    ∃! b : ℕ, b ≤ m ∧ resetOctadicSide (b+1) < s ∧ s ≤ resetOctadicSide b := by
  let W : Set ℕ := {b | b ≤ m ∧ s ≤ resetOctadicSide b}
  have hFin : W.Finite := (Set.finite_le_nat m).subset (fun _ h ↦ h.1)
  have hW : W.Nonempty := ⟨0,Nat.zero_le m,by simpa [resetOctadicSide] using hHigh⟩
  obtain ⟨b,hb,hMax⟩ := Set.exists_max_image W id hFin hW
  have hS : resetOctadicSide (b+1) < s := by
    by_cases hb' : b+1 ≤ m
    · by_contra! h
      exact (Nat.not_succ_le_self _) (hMax (b+1) ⟨hb',h⟩)
    · have he : b = m := by have := hb.1; omega
      rw [he]
      have hPos := resetOctadicSide_pos m
      linarith [active_side_step m]
  refine ⟨b,⟨hb.1,hS,hb.2⟩,?_⟩
  intro j hj
  apply le_antisymm (hMax j ⟨hj.1,hj.2.2⟩)
  by_contra! h
  exact hj.2.1.not_ge (hb.2.trans (resetOctadicSide_decreasing (Nat.succ_le_of_lt h)))

/-- Supports of activations in the same width bin are disjoint at the
usual octadic contraction. This includes non-octadic old attenuation
widths and uses only the actual hierarchy. -/
theorem MarkedCutoffLayout.widthBin_pairwiseDisjoint
    {G : ResetMotion (d+1) X I} {t : X} (H : MarkedCutoffLayout G t)
    (hq : G.contraction ≤ 1/8) (b : ℕ) :
    {v : List I | resetOctadicSide (b+1) < G.siteWidth t v ∧ G.siteWidth t v ≤ resetOctadicSide b}.PairwiseDisjoint
      H.support := by
  have hNot {v w : List I} (hv : G.siteWidth t v ≤ resetOctadicSide b)
      (hw : resetOctadicSide (b+1) < G.siteWidth t w) (hne : v ≠ w) : ¬ v <+: w := by
    rintro ⟨s,rfl⟩
    have hs : s ≠ [] := by rintro rfl; exact hne (List.append_nil _).symm
    have hLen : 0 < s.length := List.length_pos_iff.mpr hs
    have hR : G.siteWidth t s ≤ 1/8 := by
      have hS := (G.siteWidth_bounds t s).2
      have hSq : G.contraction ^ s.length ≤ G.contraction := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hLen.ne'
        rw [hk,pow_succ']
        exact mul_le_of_le_one_right G.contraction_nonneg
          (pow_le_one₀ G.contraction_nonneg G.contraction_lt_one.le)
      exact hS.trans (hSq.trans hq)
    have hSize : G.siteWidth t (v ++ s) ≤ resetOctadicSide (b+1) := by
      rw [G.siteWidth_append]
      calc
        _ ≤ resetOctadicSide b * (1/8) := mul_le_mul hv hR (G.siteWidth_bounds t s).1
          (resetOctadicSide_pos b).le
        _ = _ := by linarith [active_side_step b]
    exact hw.not_ge hSize
  intro v hv w hw hne
  exact H.disjoint v w (hNot hv.2 hw.1 hne) (hNot hw.2 hv.1 hne.symm)

/-- Away from the rims of activated pieces, the actual finite cutoff
agrees on an open neighborhood with a deepest activated frozen chart. -/
theorem MarkedCutoffLayout.widthCutoff_frontier_provenance
    {G : ResetMotion (d+1) X I} {t : X} (H : MarkedCutoffLayout G t)
    (hOpen : ∀ w, IsOpen (H.support w)) (rim : List I → Set (Ambient (d+1)))
    (hRim : ∀ w, closure (G.piece t w) \ H.support w ⊆ rim w)
    (m : ℕ) {x : Ambient (d+1)} (hx : x ∈ frontier (G.widthCutoff t m)) :
    (∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ closure (G.piece t w) ∧ x ∈ rim w) ∨
      ∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ H.support w ∧
        x ∈ frontier (H.frozen w) ∧
        (∀ v, resetOctadicSide m ≤ G.siteWidth t v → x ∈ H.support v → v.length ≤ w.length) ∧
          ∃ V : Set (Ambient (d+1)), IsOpen V ∧ x ∈ V ∧ (G.widthCutoff t m) ∩ V = H.frozen w ∩ V := by
  classical
  by_cases hr : ∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ closure (G.piece t w) ∧ x ∈ rim w
  · exact Or.inl hr
  let W : Set (List I) := {w | resetOctadicSide m ≤ G.siteWidth t w}
  let A : Set (List I) := W ∩ {w | x ∈ H.support w}
  have hFin := G.finite_widthCutoff_words t m
  have hA : A.Nonempty := by
    refine ⟨[],?_,?_⟩
    · change resetOctadicSide m ≤ G.siteWidth t []
      simp only [ResetMotion.siteWidth, List.map_nil]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · change x ∈ H.support []
      rw [H.root_support]
      exact mem_univ _
  obtain ⟨w,hw,hMax⟩ := Set.exists_max_image A List.length (hFin.subset inter_subset_left) hA
  let T : Finset (List I) := (hFin.toFinset).filter fun v ↦ ¬ v <+: w
  let V : Set (Ambient (d+1)) := H.support w ∩ ⋂ v ∈ T, (closure (G.piece t v))ᶜ
  have hV : IsOpen V := (hOpen w).inter (isOpen_biInter_finset (fun _ _ ↦ isClosed_closure.isOpen_compl))
  have hvx (v : List I) (hv : v ∈ T) : x ∉ closure (G.piece t v) := by
    have hmem := Finset.mem_filter.mp hv
    have hvW : v ∈ W := hFin.mem_toFinset.mp hmem.1
    intro hcl
    have hvS : x ∈ H.support v := by
      by_contra hh
      exact hr ⟨v,hvW,hcl,hRim v ⟨hcl,hh⟩⟩
    by_cases hp : w <+: v
    · obtain ⟨s,hs⟩ := hp
      have he := congrArg List.length hs
      rw [List.length_append] at he
      have hL := hMax v ⟨hvW,hvS⟩
      have he' : s = [] := List.length_eq_zero_iff.mp (by omega)
      apply hmem.2
      have heq : w = v := by simpa only [he',List.append_nil] using hs
      rw [← heq]
    · exact Set.disjoint_left.mp (H.disjoint v w hmem.2 hp) hvS hw.2
  have hxV : x ∈ V := ⟨hw.2, Set.mem_iInter₂.mpr hvx⟩
  have hEq : G.widthCutoff t m ∩ V = H.frozen w ∩ V := by
    ext y
    apply and_congr_left
    intro hy
    rw [G.mem_widthCutoff_iff, H.frozen_iff_ancestors hy.1]
    apply or_congr_right
    constructor
    · rintro ⟨v,hv,hPiece⟩
      by_cases hp : v <+: w
      · exact ⟨v,hp,hPiece⟩
      · have hT : v ∈ T := Finset.mem_filter.mpr ⟨hFin.mem_toFinset.mpr hv,hp⟩
        exact ((Set.mem_iInter₂.mp hy.2 v hT) (subset_closure hPiece)).elim
    · rintro ⟨v,hv,hPiece⟩
      exact ⟨v,hw.1.trans (G.width_le_of_prefix t hv),hPiece⟩
  have hFront : frontier (G.widthCutoff t m) ∩ V = frontier (H.frozen w) ∩ V := by
    rw [← frontier_inter_open_inter hV, hEq, frontier_inter_open_inter hV]
  have hxf := (show x ∈ frontier (H.frozen w) ∩ V from hFront ▸ ⟨hx,hxV⟩).1
  exact Or.inr ⟨w,hw.1,hw.2,hxf,fun v hW hSup ↦ hMax v ⟨hW,hSup⟩,V,hV,hxV,hEq⟩

/-- A thin unit cap can leave a larger reset support in its closure
only along the basal codimension-two rim planes. -/
theorem closure_thin_unitPyramid_outside_support {η b : ℝ} (hd : 0 < d)
    (hη : 0 < η) (hηb : η < b) :
    closure (resetDoublePyramid (sweepUnitBase d) η) \
      resetDoublePyramid (sweepUnitBase d) b ⊆ ⋃ i : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 i s := by
  intro x hx
  have hClosed := closure_minimal (unitResetDoublePyramid_subset_closedThin hη)
    (isClosed_closedThinPyramid (0 : Ambient (d+1)) 1 η) hx.1
  have hNot : ¬ ∀ i : Fin d, |x (Fin.last d)| < b*(1/2-|x i.castSucc|) :=
    fun h ↦ hx.2 ((sweepUnitPyramid_mem_iff hd (hη.trans hηb) x).mpr h)
  obtain ⟨i,hi'⟩ := not_forall.mp hNot
  have hi := le_of_not_gt hi'
  have hI := hClosed i
  have hGap : 0 ≤ 1/2-|x i.castSucc| := by
    simpa [pyramidWallGap] using hI.1
  have hH : |x (Fin.last d)| ≤ η*(1/2-|x i.castSucc|) := by
    simpa [pyramidHeight,pyramidWallGap] using hI.2
  have hZero : 1/2-|x i.castSucc| = 0 := by
    by_contra hh
    have hp : 0 < 1/2-|x i.castSucc| := lt_of_le_of_ne hGap (Ne.symm hh)
    exact (mul_lt_mul_of_pos_right hηb hp).not_ge (hi.trans hH)
  have hv : x (Fin.last d) = 0 := by
    rw [hZero,mul_zero] at hH
    exact abs_eq_zero.mp (le_antisymm hH (abs_nonneg _))
  by_cases hSide : 0 ≤ x i.castSucc
  · refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨true,(mem_pyramidWallEdge_iff 0 1 i true x).mpr ?_⟩⟩
    rw [abs_of_nonneg hSide] at hZero
    simpa using And.intro (show x i.castSucc = 1/2 by linarith) hv
  · refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨false,(mem_pyramidWallEdge_iff 0 1 i false x).mpr ?_⟩⟩
    rw [abs_of_nonpos (le_of_not_ge hSide)] at hZero
    simpa using And.intro (show x i.castSucc = -(1/2) by linarith) hv

/-- In the literal outward layout, every old cutoff frontier point has
an actual activated word as provenance. Its exceptional set uses the
transported basal rims of those words. -/
theorem ResetMotion.widthCutoff_active_word_provenance
    (G : ResetMotion (d+1) X I) (t : X) (h : ∀ i, 0 < G.ratio t i)
    (hd : 0 < d) {η b : ℝ} (hη : 0 < η) (hηb : η < b)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase d) η)
    (hInside : ∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase d) b ⊆
      resetDoublePyramid (sweepUnitBase d) b)
    (hDis : Pairwise fun i j ↦ Disjoint (G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase d) b)
      (G.placedWord t h [j] '' resetDoublePyramid (sweepUnitBase d) b))
    (hFlat : ∀ i x, x ∈ resetDoublePyramid (sweepUnitBase d) b →
      (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base))
    (m : ℕ) {x : Ambient (d+1)} (hx : x ∈ frontier (G.widthCutoff t m)) :
    (∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ closure (G.piece t w) ∧
      x ∈ G.placedWord t h w '' (⋃ i : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 i s)) ∨
    (∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧
      x ∈ G.placedSupport t h (resetDoublePyramid (sweepUnitBase d) b) w ∧
      x ∈ frontier (G.placedFrozen t h w) ∧
      (∀ v, resetOctadicSide m ≤ G.siteWidth t v →
        x ∈ G.placedSupport t h (resetDoublePyramid (sweepUnitBase d) b) v → v.length ≤ w.length) ∧
        ∃ V : Set (Ambient (d+1)), IsOpen V ∧ x ∈ V ∧
          G.widthCutoff t m ∩ V = G.placedFrozen t h w ∩ V) := by
  let P := resetDoublePyramid (sweepUnitBase d) b
  have hSmallBig : G.piece t [] ⊆ P := by
    intro z hz
    apply (sweepUnitPyramid_mem_iff hd (hη.trans hηb) z).mpr
    intro i
    have hi := (sweepUnitPyramid_mem_iff hd hη z).mp (hPiece hz) i
    exact hi.trans_le (mul_le_mul_of_nonneg_right hηb.le (pos_of_mul_pos_right
      ((abs_nonneg _).trans_lt hi) hη.le).le)
  let H := G.markedCutoffLayout_of_normalized_sites t h P hSmallBig hInside hDis hFlat
  have hOpen (w : List I) : IsOpen (H.support w) := by
    change IsOpen (G.placedSupport t h P w)
    cases w with
    | nil => exact isOpen_univ
    | cons j w => exact (G.placedWord t h (j::w)).isOpenMap _ (isOpen_resetDoublePyramid _ _)
  have hRim (w : List I) : closure (G.piece t w) \ H.support w ⊆
      G.placedWord t h w '' (⋃ i : Fin d, ⋃ s : Bool, pyramidWallEdge 0 1 i s) := by
    cases w with
    | nil => rintro z ⟨_,hz⟩; exact (hz (mem_univ _)).elim
    | cons j w =>
      let v := j::w
      let E := G.placedWord t h v
      have hEq : G.piece t v = E '' G.piece t [] := by
        change G.piece t v = G.wordSimilarity t v (G.positive_word_width t h v) '' G.piece t []
        simpa only [List.append_nil] using
          (G.image_piece_wordSimilarity t v [] (G.positive_word_width t h v)).symm
      change closure (G.piece t v) \ E '' P ⊆ _
      rw [hEq,← E.image_closure]
      rintro z ⟨⟨u,hu,rfl⟩,hNot⟩
      exact ⟨u,closure_thin_unitPyramid_outside_support hd hη hηb
        ⟨closure_mono hPiece hu,fun huP ↦ hNot ⟨u,huP,rfl⟩⟩,rfl⟩
  exact H.widthCutoff_frontier_provenance hOpen _ hRim m hx

/-- Both an actual aperture and any point in the closure of its added
piece stay within one chart-radius times that word's physical width. -/
theorem ResetMotion.activated_word_recording_radius
    (G : ResetMotion (d+1) X I) (t : X) (h : ∀ i, 0 < G.ratio t i)
    (hd : 0 < d) {b : ℝ} (hb : 0 < b)
    (hCap : G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase d) b)
    (w : List I) {x : Ambient (d+1)}
    (hx : x ∈ closure (G.piece t w) ∨ x ∈ G.placedWord t h w ''
      resetDoublePyramid (sweepUnitBase d) b) :
    dist x (G.wordMap t w 0) ≤ ((d:ℝ)+2)*(1+b)*G.siteWidth t w := by
  let R := ((d:ℝ)+2)*(1+b)
  let E := G.placedWord t h w
  have hBall : resetDoublePyramid (sweepUnitBase d) b ⊆ closedBall 0 R := by
    intro z hz
    have hIn := closedThinPyramid_subset_ball hd (by norm_num) hb.le
      (unitResetDoublePyramid_subset_closedThin hb hz)
    simpa only [mem_closedBall,mul_one] using (mem_ball.mp hIn).le
  have hEq : G.piece t w = E '' G.piece t [] := by
    change G.piece t w = G.wordSimilarity t w (G.positive_word_width t h w) '' G.piece t []
    simpa only [List.append_nil] using
      (G.image_piece_wordSimilarity t w [] (G.positive_word_width t h w)).symm
  have hx' : x ∈ E '' closedBall 0 R := by
    rcases hx with h | h
    · rw [hEq,← E.image_closure] at h
      exact image_mono (closure_minimal (hCap.trans hBall) isClosed_closedBall) h
    · exact image_mono hBall h
  obtain ⟨z,hz,rfl⟩ := hx'
  rw [show E z = G.wordMap t w z from G.wordSimilarity_apply t w (G.positive_word_width t h w) z]
  change dist (G.wordMap t w z) (G.wordMap t w 0) ≤ R * G.siteWidth t w
  rw [G.wordMap_dist,mul_comm R]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (G.siteWidth_bounds t w).1

end

end ABG5
