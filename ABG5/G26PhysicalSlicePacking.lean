module

public import ABG5.G26ActiveSeamProvenance
public import ABG5.G26RecordingMesh
public import ABG5.G26TerminalPacking

/-! Physical separation of the activated charts in each swept slice. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

private theorem drop_mem_base_of_unit_aperture {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {x : Ambient (n+1)} (hx : x ∈ resetDoublePyramid (sweepUnitBase n) b) :
    dropLast x ∈ sweepUnitBase n := by
  intro i
  have h := (sweepUnitPyramid_mem_iff hn hb x).mp hx i
  have hGap := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) hb.le
  change |x i.castSucc| < 1/2
  linarith

/-- Inside either ramp, the literal transported old aperture centers at
each effective scale are uniformly separated, including across different
microcells and different (incomparable) words of one native width bin. -/
theorem g26_actual_slice_word_centers_separated
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (u : X) (h : ∀ i, 0 < G.ratio u i)
    (hn : 0 < n) (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) bP)
    (hInside : ∀ i, G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase n) bP ⊆
      resetDoublePyramid (sweepUnitBase n) bP)
    (hDis : Pairwise fun i j ↦ Disjoint (G.placedWord u h [i] '' resetDoublePyramid (sweepUnitBase n) bP)
      (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP))
    (hFlat : ∀ i x, x ∈ resetDoublePyramid (sweepUnitBase n) bP →
      (G.placedWord u h [i] x ∈ G.base ∪ G.piece u [] ↔ x ∈ G.base))
    {l p : ℝ} (hl : 0 < l) (hp : 0 < p) (hp₁ : p ≤ 1) {a b : ℕ}
    (hBand : resetOctadicSide (a+1) ≤ p) (c : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i j : g26CellIndices n l c) (v w : List I)
    (hv : resetOctadicSide (b+1) < G.siteWidth u v ∧ G.siteWidth u v ≤ resetOctadicSide b)
    (hw : resetOctadicSide (b+1) < G.siteWidth u w ∧ G.siteWidth u w ≤ resetOctadicSide b)
    (hne : (i,v) ≠ (j,w)) :
    let E (q : g26CellIndices n l c) := exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l q)
      (mul_pos hl hp) (sweepSignedOrientation (σ q) (flip q))
    (min 1 bP/4/64)*terminalBlockSide l (a+b) ≤
      dist (E i (G.wordMap u v 0)) (E j (G.wordMap u w 0)) := by
  intro E
  let P := resetDoublePyramid (sweepUnitBase n) bP
  let S (z : List I) := G.placedWord u h z '' P
  have hSub (z : List I) : S z ⊆ P := by
    induction z with
    | nil =>
        rintro x ⟨y,hy,rfl⟩
        change G.wordSimilarity u [] (G.positive_word_width u h []) y ∈ P
        rw [G.wordSimilarity_apply]
        exact hy
    | cons k z ih =>
        change G.placedWord u h ([k]++z) '' P ⊆ P
        rw [G.placedWord_image_append]
        exact (image_mono ih).trans (hInside k)
  let H := G.markedCutoffLayout_of_normalized_sites u h P hPiece hInside hDis hFlat
  have hSupport (z : List I) : S z ⊆ H.support z := by
    cases z with
    | nil => exact subset_univ _
    | cons => exact subset_rfl
  have hProj (q : g26CellIndices n l c) : E q '' P ⊆
      dropLast ⁻¹' sweepMicrocell (g26LatticeOrigin n) l q := by
    rintro z ⟨x,hx,rfl⟩
    have hPlacement : E q x = exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l q)
        hl (sweepSignedOrientation (σ q) (flip q)) (p • x) := by
      change exitSimilarity _ (mul_pos hl hp) _ x = exitSimilarity _ hl _ (p • x)
      rw [exitSimilarity_apply,exitSimilarity_apply,map_smul,smul_smul]
    rw [hPlacement, mem_preimage, sweepPlaced_mem_microcell_iff]
    have hBase := drop_mem_base_of_unit_aperture hn hbP hx
    intro k
    change |p*(dropLast x) k| < 1/2
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp₁).trans_lt (hBase k)
  have hBall (z : List I) :
      ball (G.wordMap u z 0) (G.siteWidth u z*(min 1 bP/4)) ⊆ S z := by
    have hW : 0 < G.siteWidth u z := G.positive_word_width u h z
    let e := exitSimilarity (G.wordMap u z 0) hW (G.wordTurn z)
    have he : ∀ x, e x = G.placedWord u h z x := by
      intro x
      change exitSimilarity _ hW _ x = G.wordSimilarity u z hW x
      rw [G.wordSimilarity_apply,exitSimilarity_apply]
      exact (G.wordMap_eq u z x).symm
    have hh := image_mono (f := e) (centered_terminal_unit_ball hn hbP)
    change exitSimilarity _ hW _ '' ball 0 (min 1 bP/4) ⊆ (fun x ↦ e x) '' P at hh
    rw [image_ball_exitSimilarity,funext he] at hh
    have hZero : G.placedWord u h z 0 = G.wordMap u z 0 := G.wordSimilarity_apply u z hW 0
    rwa [hZero] at hh
  have hGlobal : Disjoint (E i '' S v) (E j '' S w) := by
    by_cases hSame : i = j
    · subst j
      have hne' : v ≠ w := fun he ↦ hne (by rw [he])
      have hLocal := H.widthBin_pairwiseDisjoint hq b hv hw hne'
      exact (Set.disjoint_image_iff (E i).injective).mpr (hLocal.mono (hSupport v) (hSupport w))
    · apply Set.disjoint_left.mpr
      intro x hi hj
      have hI := hProj i (image_mono (hSub v) hi)
      have hJ := hProj j (image_mono (hSub w) hj)
      exact hSame (Subtype.val_injective (eq_of_mem_open_and_closed_sweepMicrocells
        (g26LatticeOrigin n) hl (fun k ↦ (hI k).le) hJ))
  have hδ : 0 < min 1 bP/4 := div_pos (lt_min zero_lt_one hbP) (by norm_num)
  exact g26_slice_site_centers_separated hl hp hδ hBand hv.1.le hw.1.le
    _ _ _ _ _ _ _ _ (by simpa only [mul_comm] using image_mono (f := E i) (hBall v))
    (by simpa only [mul_comm] using image_mono (f := E j) (hBall w)) hGlobal

end

end ABG5
