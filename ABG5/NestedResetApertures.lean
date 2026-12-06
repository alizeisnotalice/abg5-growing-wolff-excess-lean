module

public import ABG5.ResetAddressCharts
public import ABG5.PhysicalResetCharts
import Mathlib.Data.List.Induction

/-!
# Nested apertures of the physical reset words

The one-generation window tests apply at every physical word. Earlier fluid
has the prototype base inside the word's aperture, and caps in other
branches cannot meet that aperture. In the matched window the actual
boundary cells transform by the same similarity as the fluid.
-/

@[expose] public section
namespace ABG5

noncomputable section

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

namespace ResetMotion

variable {d : ℕ} {X ι : Type*} [TopologicalSpace X] (G : ResetMotion d X ι)

private theorem strictResetPrefix_append_singleton {v w : List ι} {i : ι} :
    StrictResetPrefix v (w ++ [i]) ↔ StrictResetPrefix v w ∨ v = w := by
  constructor
  · rintro ⟨s, hs, hv⟩
    have hd := congrArg List.dropLast hv
    rw [List.dropLast_append_of_ne_nil hs, List.dropLast_concat] at hd
    by_cases he : s.dropLast = []
    · exact Or.inr (by simpa only [he, List.append_nil] using hd)
    · exact Or.inl ⟨s.dropLast, he, hd⟩
  · rintro (⟨s, hs, rfl⟩ | rfl)
    · exact ⟨s ++ [i], by simp, by simp only [List.append_assoc]⟩
    · exact ⟨[i], by simp, rfl⟩

private theorem ancestorFluid_append_singleton (t : X) (w : List ι) (i : ι) :
    G.ancestorFluid t (w ++ [i]) = G.ancestorFluid t w ∪ G.piece t w := by
  ext x
  simp only [ancestorFluid, mem_union, mem_iUnion, mem_ofPred_eq, strictResetPrefix_append_singleton]
  constructor
  · rintro (h | ⟨v, hv | rfl, hp⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨v, hv, hp⟩)
    · exact Or.inr hp
  · rintro ((h | ⟨v, hv, hp⟩) | hp)
    · exact Or.inl h
    · exact Or.inr ⟨v, Or.inl hv, hp⟩
    · exact Or.inr ⟨w, Or.inr rfl, hp⟩

private theorem oneSiteWidth (t : X) (i : ι) : G.siteWidth t [i] = G.ratio t i := by
  simp

private theorem siteWidth_pos_cons_iff (t : X) (i : ι) (w : List ι) :
    0 < G.siteWidth t (i :: w) ↔ 0 < G.ratio t i ∧ 0 < G.siteWidth t w := by
  rw [G.siteWidth_cons, mul_pos_iff]
  exact or_iff_left (fun h => (not_lt_of_ge (G.ratio_bounds t i).1) h.1)

private theorem coe_wordSimilarity_eq_wordMap (t : X) (w : List ι)
    (hw : 0 < G.siteWidth t w) :
    (G.wordSimilarity t w hw : Ambient d → Ambient d) = G.wordMap t w :=
  funext (G.wordSimilarity_apply t w hw)

private theorem wordMap_one_injective (t : X) (i : ι) (hi : 0 < G.ratio t i) :
    Function.Injective (G.wordMap t [i]) := by
  have h : 0 < G.siteWidth t [i] := by rwa [G.oneSiteWidth]
  rw [← G.coe_wordSimilarity_eq_wordMap t [i] h]
  exact (G.wordSimilarity t [i] h).injective

/-- A single first-generation nesting test puts every finite word aperture
inside the prototype aperture in its normalized coordinates. -/
theorem wordMap_image_subset_aperture (t : X) (P : Set (Ambient d))
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (w : List ι) (hw : 0 < G.siteWidth t w) : G.wordMap t w '' P ⊆ P := by
  induction w with
  | nil => simpa only [wordMap, image_id'] using (Subset.rfl : P ⊆ P)
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := (G.siteWidth_pos_cons_iff t i w).1 hw
    rintro _ ⟨x, hx, rfl⟩
    rw [show i :: w = [i] ++ w from rfl, G.wordMap_append]
    exact hChild i hi ⟨_, ih hw ⟨x, hx, rfl⟩, rfl⟩

/-- Flatness of the old fluid in the first-generation windows propagates
to the old fluid at each positive-width word, before its own insertions. -/
theorem ancestorFluid_word_agrees_of_first_generation (t : X) (P : Set (Ambient d))
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ P,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    (w : List ι) (hw : 0 < G.siteWidth t w) :
    (G.wordSimilarity t w hw) ⁻¹' G.ancestorFluid t w ∩ P = G.base ∩ P := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [G.coe_wordSimilarity_eq_wordMap]
    ext x
    change (x ∈ G.ancestorFluid t [] ∧ x ∈ P) ↔ _
    simp [ancestorFluid, StrictResetPrefix]
  | append_singleton w i ih =>
    have hProd : 0 < G.siteWidth t w * G.ratio t i := by
      simpa only [G.siteWidth_append, G.oneSiteWidth] using hw
    have hBoth : 0 < G.siteWidth t w ∧ 0 < G.ratio t i :=
      (mul_pos_iff.mp hProd).resolve_right
        (fun h => (not_lt_of_ge (G.siteWidth_bounds t w).1) h.1)
    ext x
    change (G.wordSimilarity t (w ++ [i]) hw x ∈ G.ancestorFluid t (w ++ [i]) ∧ x ∈ P) ↔
      x ∈ G.base ∧ x ∈ P
    rw [G.wordSimilarity_apply, G.wordMap_append, G.ancestorFluid_append_singleton]
    by_cases hx : x ∈ P
    · simp only [hx, and_true]
      let y := G.wordMap t [i] x
      have hy : y ∈ P := hChild i hBoth.2 ⟨x, hx, rfl⟩
      have hOld : G.wordMap t w y ∈ G.ancestorFluid t w ↔ y ∈ G.base := by
        have he := Set.ext_iff.mp (ih hBoth.1) y
        simpa only [mem_inter_iff, mem_preimage, G.wordSimilarity_apply, hy, and_true] using he
      have hPiece : G.wordMap t w y ∈ G.piece t w ↔ y ∈ G.piece t [] := by
        have he := G.image_piece_wordSimilarity t w [] hBoth.1
        rw [List.append_nil] at he
        rw [← he, ← G.wordSimilarity_apply t w hBoth.1]
        exact (G.wordSimilarity t w hBoth.1).injective.mem_set_image
      change (G.wordMap t w y ∈ G.ancestorFluid t w ∨ G.wordMap t w y ∈ G.piece t w) ↔
        x ∈ G.base
      rw [hOld, hPiece]
      exact hFlat i hBoth.2 x hx
    · simp [hx]

/-- Two positive-word apertures in different branches are separated at their
first distinct letters. Only sibling separation at the first generation is
needed in the prototype. -/
theorem disjoint_wordApertures_of_unrelated (t : X) (P : Set (Ambient d))
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P))
    (v w : List ι) (hv : 0 < G.siteWidth t v) (hw : 0 < G.siteWidth t w)
    (hPre : ¬ StrictResetPrefix v w) (hDesc : ¬ ∃ s, v = w ++ s) :
    Disjoint (G.wordMap t v '' P) (G.wordMap t w '' P) := by
  induction w generalizing v with
  | nil => exact (hDesc ⟨v, rfl⟩).elim
  | cons j w ih =>
    rcases v with _ | ⟨i, v⟩
    · exact (hPre ⟨j :: w, by simp, rfl⟩).elim
    obtain ⟨hi, hvSuffix⟩ := (G.siteWidth_pos_cons_iff t i v).1 hv
    obtain ⟨hj, hw⟩ := (G.siteWidth_pos_cons_iff t j w).1 hw
    have hImage (i : ι) (v : List ι) :
        G.wordMap t (i :: v) '' P = G.wordMap t [i] '' (G.wordMap t v '' P) := by
      rw [Set.image_image]
      exact congrArg (fun f : Ambient d → Ambient d => f '' P)
        (funext fun x => G.wordMap_append t [i] v x)
    rw [hImage, hImage]
    by_cases h : i = j
    · subst i
      have hPre' : ¬ StrictResetPrefix v w := by
        rintro ⟨s, hs, he⟩
        exact hPre ⟨s, hs, congrArg (List.cons j) he⟩
      have hDesc' : ¬ ∃ s, v = w ++ s := by
        rintro ⟨s, he⟩
        exact hDesc ⟨s, congrArg (List.cons j) he⟩
      exact (ih v hvSuffix hw hPre' hDesc').image (u := univ)
        (G.wordMap_one_injective t j hj).injOn (subset_univ _) (subset_univ _)
    · exact (hSiblings i j h hi hj).mono
        (image_mono (G.wordMap_image_subset_aperture t P hChild v hvSuffix))
        (image_mono (G.wordMap_image_subset_aperture t P hChild w hw))

/-- If the actual activated prototype cap is contained in its own window,
the same first-generation tests exclude all caps from unrelated branches. -/
theorem piece_disjoint_wordAperture_of_unrelated (t : X) (P : Set (Ambient d))
    (hCap : G.piece t [] ⊆ P)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P))
    (v w : List ι) (hw : 0 < G.siteWidth t w)
    (hPre : ¬ StrictResetPrefix v w) (hDesc : ¬ ∃ s, v = w ++ s) :
    Disjoint (G.piece t v) (G.wordSimilarity t w hw '' P) := by
  by_cases hv : 0 < G.siteWidth t v
  · have he := G.image_piece_wordSimilarity t v [] hv
    rw [List.append_nil] at he
    have hSub : G.piece t v ⊆ G.wordMap t v '' P := by
      rw [← he, G.coe_wordSimilarity_eq_wordMap]
      exact image_mono hCap
    rw [G.coe_wordSimilarity_eq_wordMap]
    exact (G.disjoint_wordApertures_of_unrelated t P hChild hSiblings v w hv hw hPre hDesc).mono_left
      hSub
  · have hzero := (le_of_not_gt hv).antisymm (G.siteWidth_bounds t v).1
    have hnone : G.piece t v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hp := ((G.mem_piece_iff t v x).1 hx).1
      rw [physicalWidth, hzero, zero_mul] at hp
      exact (lt_irrefl _ hp)
    simp [hnone]

/-- The first-generation physical placement tests imply exact agreement of
the infinite fluid in every positive word aperture. -/
theorem fluid_word_agrees_of_first_generation (t : X) (P : Set (Ambient d))
    (hCap : G.piece t [] ⊆ P)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P))
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ P,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    (w : List ι) (hw : 0 < G.siteWidth t w) :
    (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P :=
  G.fluid_agrees_of_oldFluid_and_unrelated_caps t w hw P
    (G.ancestorFluid_word_agrees_of_first_generation t P hChild hFlat w hw)
    (fun v => G.piece_disjoint_wordAperture_of_unrelated t P hCap hChild hSiblings v w hw)


/-- The actual open aperture for a reset word. Width-zero words are empty,
including when their center lies on the physical boundary. -/
def wordAperture (t : X) (P : Set (Ambient d)) (w : List ι) : Set (Ambient d) :=
  if 0 < G.siteWidth t w then G.wordMap t w '' P else ∅

@[simp] theorem wordAperture_nil (t : X) (P : Set (Ambient d)) :
    G.wordAperture t P [] = P := by simp [wordAperture, wordMap]

theorem wordAperture_eq_image (t : X) (P : Set (Ambient d)) (w : List ι)
    (hw : 0 < G.siteWidth t w) :
    G.wordAperture t P w = G.wordSimilarity t w hw '' P := by
  rw [wordAperture, ite_eq_left hw, G.coe_wordSimilarity_eq_wordMap]

/-- In the ancestor's normalized coordinates the aperture has exactly the
suffix window, including an empty window for a dormant suffix. -/
theorem wordAperture_append (t : X) (P : Set (Ambient d)) (w v : List ι)
    (hw : 0 < G.siteWidth t w) :
    G.wordAperture t P (w ++ v) = G.wordSimilarity t w hw '' G.wordAperture t P v := by
  have hPos : 0 < G.siteWidth t (w ++ v) ↔ 0 < G.siteWidth t v := by
    rw [G.siteWidth_append, mul_pos_iff_of_pos_left hw]
  by_cases hv : 0 < G.siteWidth t v
  · simp only [wordAperture, hPos, hv, ite_true, G.coe_wordSimilarity_eq_wordMap, Set.image_image]
    exact congrArg (fun f : Ambient d → Ambient d => f '' P) (funext (G.wordMap_append t w v))
  · simp [wordAperture, hPos, hv]

theorem wordAperture_subset (t : X) (P : Set (Ambient d))
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P) (w : List ι) :
    G.wordAperture t P w ⊆ P := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [wordAperture, ite_eq_left hw]
    exact G.wordMap_image_subset_aperture t P hChild w hw
  · simp [wordAperture, hw]

theorem wordAperture_append_subset (t : X) (P : Set (Ambient d))
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P) (w v : List ι) :
    G.wordAperture t P (w ++ v) ⊆ G.wordAperture t P w := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [G.wordAperture_append t P w v hw, G.wordAperture_eq_image t P w hw]
    exact image_mono (G.wordAperture_subset t P hChild v)
  · have hzero := (le_of_not_gt hw).antisymm (G.siteWidth_bounds t w).1
    simp [wordAperture, G.siteWidth_append, hzero]

/-- The physical address cell is the frontier inside its actual open word
aperture. -/
def wordBoundaryCell (t : X) (P : Set (Ambient d)) (w : List ι) : Set (Ambient d) :=
  frontier (G.fluid t) ∩ G.wordAperture t P w

theorem isOpen_wordAperture (t : X) {P : Set (Ambient d)} (hP : IsOpen P) (w : List ι) :
    IsOpen (G.wordAperture t P w) := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [G.wordAperture_eq_image t P w hw]
    exact (G.wordSimilarity t w hw).isOpenMap P hP
  · simp [wordAperture, hw]

/-- Exact descendant matching for the actual frontier cells, without an
almost-everywhere identification premise on any descendant. -/
theorem wordBoundaryCell_append_of_agreement (t : X) {P : Set (Ambient d)} (hP : IsOpen P)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (w v : List ι) (hw : 0 < G.siteWidth t w)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P) :
    G.wordBoundaryCell t P (w ++ v) = G.wordSimilarity t w hw '' G.wordBoundaryCell t P v := by
  let e := G.wordSimilarity t w hw
  let D := G.fluid t
  have hFront : e ⁻¹' frontier D ∩ P = frontier D ∩ P := by
    rw [e.preimage_frontier, ← frontier_inter_open_inter hP, hAgree, frontier_inter_open_inter hP]
  have hSub := G.wordAperture_subset t P hChild v
  simp only [wordBoundaryCell, G.wordAperture_append t P w v hw]
  change frontier D ∩ e '' G.wordAperture t P v = e '' (frontier D ∩ G.wordAperture t P v)
  ext z
  constructor
  · rintro ⟨hz, y, hy, rfl⟩
    have hf : y ∈ frontier D ∩ P := hFront ▸ ⟨hz, hSub hy⟩
    exact ⟨y, ⟨hf.1, hy⟩, rfl⟩
  · rintro ⟨y, ⟨hyD, hy⟩, rfl⟩
    have hf : y ∈ e ⁻¹' frontier D ∩ P := hFront.symm ▸ ⟨hyD, hSub hy⟩
    exact ⟨hf.1, y, hy, rfl⟩


/-- The actual frontier cells form a nested address system if the omitted
boundary is null at each level. Measurability, separation, nesting and
the shrinking diameter bound follow from the physical windows. -/
def nestedWordBoundaryCells (t : X) {P : Set (Ambient d)} (hP : IsOpen P)
    {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hDiameter : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ D₀)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' P ⊆ P)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P))
    {μ : Measure (Ambient d)}
    (hCover : ∀ n, ∀ᵐ y ∂μ, ∃ w : Fin n → ι, y ∈ G.wordBoundaryCell t P (List.ofFn w)) :
    NestedAddressCells ι (Ambient d) μ where
  cell n w := G.wordBoundaryCell t P (List.ofFn w)
  measurable_cell n w := isClosed_frontier.measurableSet.inter
    (G.isOpen_wordAperture t hP (List.ofFn w)).measurableSet
  disjoint_cells n := by
    intro v w hvw
    change Disjoint (G.wordBoundaryCell t P (List.ofFn v))
      (G.wordBoundaryCell t P (List.ofFn w))
    by_cases hv : 0 < G.siteWidth t (List.ofFn v)
    · by_cases hw : 0 < G.siteWidth t (List.ofFn w)
      · have hPre : ¬ StrictResetPrefix (List.ofFn v) (List.ofFn w) := by
          rintro ⟨u, hu, he⟩
          have hLen := congrArg List.length he
          simp only [List.length_append, List.length_ofFn] at hLen
          exact hu (List.length_eq_zero_iff.1 (by omega))
        have hDesc : ¬ ∃ u, List.ofFn v = List.ofFn w ++ u := by
          rintro ⟨u, he⟩
          have hLen := congrArg List.length he
          simp only [List.length_append, List.length_ofFn] at hLen
          have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
          exact hvw (List.ofFn_injective (by simpa only [hu, List.append_nil] using he))
        simp only [wordBoundaryCell, wordAperture, hv, hw, ite_true]
        exact (G.disjoint_wordApertures_of_unrelated t P hChild hSiblings (List.ofFn v)
          (List.ofFn w) hv hw hPre hDesc).mono inter_subset_right inter_subset_right
      · simp [wordBoundaryCell, wordAperture, hw]
    · simp [wordBoundaryCell, wordAperture, hv]
  nested := by
    intro m n h w
    apply NestedAddressCells.nested_of_parent (fun k (u : Fin k → ι) =>
      G.wordBoundaryCell t P (List.ofFn u)) _ h w
    intro k u
    apply inter_subset_inter_right
    rw [List.ofFn_succ', List.concat_eq_append]
    exact G.wordAperture_append_subset t P hChild _ _
  ae_cover := hCover
  diameterBound n := G.contraction ^ n * D₀
  diameterBound_tendsto := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg G.contraction_lt_one).mul_const D₀
  dist_le_diameterBound := by
    intro n w x y hx hy
    have hxW : x ∈ G.wordAperture t P (List.ofFn w) := hx.2
    have hyW : y ∈ G.wordAperture t P (List.ofFn w) := hy.2
    have hw : 0 < G.siteWidth t (List.ofFn w) := by
      by_contra hn
      simp [wordAperture, hn] at hxW
    rw [wordAperture, ite_eq_left hw] at hxW hyW
    obtain ⟨x₀, hxp, rfl⟩ := hxW
    obtain ⟨y₀, hyp, rfl⟩ := hyW
    rw [G.wordMap_dist]
    exact (mul_le_mul_of_nonneg_left (hDiameter x₀ hxp y₀ hyp) hw.le).trans
      (mul_le_mul_of_nonneg_right (by simpa only [List.length_ofFn] using
        (G.siteWidth_bounds t (List.ofFn w)).2) hD₀)



section PhysicalApertures

variable {n : ℕ} (G : ResetMotion (n+1) X ι)

/-- The attenuated cap lies strictly inside its own aperture if its thin
height bound holds and its feet have strictly positive wall clearance. -/
theorem root_piece_subset_pyramid_of_thin_clearance (t : X) (o : Ambient (n+1))
    {b b' : ℝ} (hbb : b' < b)
    (hThin : ∀ x ∈ G.prototype, G.amplitude t • x ∈ closedThinPyramid o 1 b')
    (hWall : ∀ x ∈ G.prototype, ∀ i, 0 < pyramidWallGap o 1 i (G.amplitude t • x)) :
    G.piece t [] ⊆ rootDoublePyramid o 1 b := by
  intro u hu i
  obtain ⟨_, x, hx, rfl⟩ := (G.mem_piece_iff t [] u).1 hu
  exact ((hThin x hx i).2).trans_lt (mul_lt_mul_of_pos_right hbb (hWall x hx i))

/-- First-generation supports above distinct raw frame cubes are disjoint
in physical space. Within a single raw cube one can use the disjointness
of marked terminal pyramids. -/
theorem disjoint_first_apertures_of_frame_cubes [Nonempty (Fin n)] (t : X) (P : Set (Ambient (n+1)))
    (B : Box (Fin n)) (hB : ∀ j, 0 ≤ B.width j) (tag : ι → FrameWord (Fin n))
    (hFoot : ∀ i, 0 < G.ratio t i → ∀ u ∈ G.wordMap t [i] '' P,
      (dropLast u).ofLp ∈ frameInterior (frameCubeAt B (tag i)))
    (hSame : ∀ i j, i ≠ j → tag i = tag j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P)) :
    ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' P) (G.wordMap t [j] '' P) := by
  intro i j hne hi hj
  by_cases htag : tag i = tag j
  · exact hSame i j hne htag hi hj
  · exact Set.disjoint_left.2 fun u hu hv =>
      Set.disjoint_left.1 (frameInterior_pairwise hB htag) (hFoot i hi u hu) (hFoot j hj u hv)


/-- The physical flat phase of a marked reset chart gives the
first-generation fluid match in the normalized similarity coordinates.
The positive width preserves the sign of the vertical coordinate. -/
theorem first_aperture_flat_of_thinOutwardResetChart (t : X) {i : ι}
    (hi : 0 < G.ratio t i) {P D : Set (Ambient (n+1))} {b η : ℝ}
    (hBase : G.base = upperHalfSpace n)
    (chart : ThinOutwardResetChart (G.base ∪ G.piece t []) D
      (G.wordMap t [i] '' P) b η)
    (hCoords : ∀ x, G.wordMap t [i] x = chart.pose (G.ratio t i • x)) :
    ∀ x ∈ P, G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base := by
  intro x hx
  have hu : G.ratio t i • x ∈ resetDoublePyramid chart.base b := by
    have hImg : G.wordMap t [i] x ∈ G.wordMap t [i] '' P := mem_image_of_mem _ hx
    rw [chart.support_eq, hCoords] at hImg
    exact chart.pose.injective.mem_set_image.mp hImg
  rw [hCoords, chart.flat _ hu, hBase]
  change 0 < G.ratio t i * x (Fin.last n) ↔ 0 < x (Fin.last n)
  exact mul_pos_iff_of_pos_left hi

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

set_option maxHeartbeats 1500000 in
/-- The two-way comparison of the actual address laws follows from first
generation physical tests. The boundary omitted by the nested apertures
must still have zero aperture flux at each level. -/
theorem uniform_addressPowerComparison_of_first_generation_apertures
    (hn : 0 < n) (t : X) (o : Ambient (n+1))
    {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀)
    (shape : OutwardPhaseModels n K M ε (G.fluid t))
    (thin : doublePyramidRoot (G.fluid t) o 1 b ⊆ closedThinPyramid o 1 b')
    (center : ∃ x ∈ doublePyramidRoot (G.fluid t) o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x)
    (hCap : G.piece t [] ⊆ rootDoublePyramid o 1 b)
    (hChild : ∀ i, 0 < G.ratio t i →
      G.wordMap t [i] '' rootDoublePyramid o 1 b ⊆ rootDoublePyramid o 1 b)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' rootDoublePyramid o 1 b)
        (G.wordMap t [j] '' rootDoublePyramid o 1 b))
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ rootDoublePyramid o 1 b,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    (hCover : ∀ m, ∀ᵐ y ∂normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (doublePyramidRoot (G.fluid t) o 1 b),
      ∃ w : Fin m → ι, y ∈ G.wordBoundaryCell t (rootDoublePyramid o 1 b) (List.ofFn w)) :
    ∃ C : NestedAddressCells ι (Ambient (n+1))
        (normalizeOn (planarEntranceMeasure (G.open_fluid t)) (doublePyramidRoot (G.fluid t) o 1 b)),
      (∀ m (w : Fin m → ι),
        C.cell m w = G.wordBoundaryCell t (rootDoublePyramid o 1 b) (List.ofFn w)) ∧
      ∃ K₀ η : ℝ, 0 ≤ K₀ ∧ 0 < η ∧ η < 1 ∧ ∀ a₀ : ι,
        AddressPowerComparison (C.addressLaw a₀) (C.addressLaw a₀) K₀ η := by
  let P := rootDoublePyramid o 1 b
  let D := G.fluid t
  let m := planarEntranceMeasure (G.open_fluid t)
  let μ := normalizeOn m (doublePyramidRoot D o 1 b)
  let R := (n+2 : ℝ)*((1+b)*1)
  have hb : 0 < b := hb'.trans_lt hbb
  have hP : IsOpen P := isOpen_rootDoublePyramid o 1 b
  have hPThin : P ⊆ closedThinPyramid o 1 b := by
    intro x hx i
    have ht : pyramidHeight o x < b * pyramidWallGap o 1 i x := hx i
    have hHeight : 0 ≤ pyramidHeight o x := abs_nonneg _
    exact ⟨(pos_of_mul_pos_right (hHeight.trans_lt ht) hb.le).le, ht.le⟩
  have hBall : P ⊆ ball o R := hPThin.trans (closedThinPyramid_subset_ball hn one_pos hb.le)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDiam : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 2*R := by
    intro x hx y hy
    have hx' : dist x o < R := hBall hx
    have hy' : dist y o < R := hBall hy
    exact (dist_triangle x o y).trans (by rw [dist_comm o y]; linarith)
  let C := G.nestedWordBoundaryCells t hP (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)
    hDiam hChild hSiblings (μ := μ) hCover
  refine ⟨C, fun _ _ => rfl, ?_⟩
  obtain ⟨K₀, η, hK₀, hη, hη₁, hCompare⟩ :=
    C.uniform_addressPowerComparison_of_reset_words n hn G t o hK hM hε hεK
      hb' hbb hc₀ shape thin center rfl
  refine ⟨K₀, η, hK₀, hη, hη₁, fun a₀ => hCompare a₀ ?_⟩
  intro j w hMass
  have hw : 0 < G.siteWidth t (List.ofFn w) := by
    by_contra h
    have hEmpty : C.cell j w = ∅ := by
      change G.wordBoundaryCell t P (List.ofFn w) = ∅
      simp [wordBoundaryCell, wordAperture, h]
    rw [C.addressLaw_cylinder_eq_cell a₀ j w, hEmpty, measure_empty] at hMass
    exact hMass rfl
  let e := G.wordSimilarity t (List.ofFn w) hw
  have hCell : C.cell j w = chartDoublePyramidRoot D e o b := by
    change G.wordBoundaryCell t P (List.ofFn w) = _
    rw [wordBoundaryCell, G.wordAperture_eq_image t P _ hw]
    rfl
  have hSub : chartDoublePyramidRoot D e o b ⊆ doublePyramidRoot D o 1 b := by
    rw [← hCell]
    exact inter_subset_inter_right _ (G.wordAperture_subset t P hChild _)
  refine ⟨hw, G.ancestorFluid_word_agrees_of_first_generation t P hChild hFlat _ hw,
    (fun v => G.piece_disjoint_wordAperture_of_unrelated t P hCap hChild hSiblings v _ hw),
    hSub, ?_, ?_⟩
  · rw [hCell]
  · intro k v
    have hMatch := G.wordBoundaryCell_append_of_agreement t hP hChild (List.ofFn w)
      (List.ofFn v) hw (G.fluid_word_agrees_of_first_generation t P hCap hChild hSiblings hFlat _ hw)
    have hAppend : List.ofFn (Fin.addCases w v) = List.ofFn w ++ List.ofFn v :=
      List.ofFn_fin_append w v
    change G.wordBoundaryCell t P (List.ofFn (Fin.addCases w v)) =ᵐ[_]
      e '' G.wordBoundaryCell t P (List.ofFn v)
    rw [hAppend, hMatch]

end PhysicalApertures

end ResetMotion

end

end ABG5
