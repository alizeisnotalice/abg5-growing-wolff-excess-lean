module

public import ABG5.CenteredAttenuationWorldMotion

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]
local notation "Q" => sweepUnitBase (n+1)
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))

namespace ResetMotion

variable (G : ResetMotion ((n+1)+1) X I)

/-- The six tests supplied by the literal first-generation construction,
restricted to the clock sites of genuinely positive side at this stage. -/
structure CenteredFirstGeneration (t : X) (b η : ℝ) : Prop where
  cap_inside : (G.activeMotion t).piece () [] ⊆ resetDoublePyramid Q b
  cap_thin : (G.activeMotion t).piece () [] \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η
  child_inside : ∀ i, (G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] ''
    resetDoublePyramid Q b ⊆ resetDoublePyramid Q b
  siblings : Pairwise fun i j => Disjoint
    ((G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] '' resetDoublePyramid Q b)
    ((G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [j] '' resetDoublePyramid Q b)
  flat : ∀ i z, z ∈ resetDoublePyramid Q b →
    ((G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] z ∈
      (G.activeMotion t).base ∪ (G.activeMotion t).piece () [] ↔ z ∈ (G.activeMotion t).base)
  child_thin : ∀ i, (G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] ''
    resetDoublePyramid Q b ⊆ closedThinPyramid 0 1 η

private theorem activePlacedWord_eq_wordMap (t : X) (i : G.ActiveSite t) :
    (G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] = G.wordMap t [i.val] := by
  funext z
  rw [placedWord, wordSimilarity_apply, activeMotion_wordMap]
  rfl

theorem CenteredFirstGeneration.cap_subset {t : X} {b η : ℝ}
    (h : G.CenteredFirstGeneration t b η) : G.piece t [] ⊆ resetDoublePyramid Q b := by
  simpa only [G.activeMotion_piece, List.map_nil] using h.cap_inside

theorem CenteredFirstGeneration.wordMap_subset {t : X} {b η : ℝ}
    (h : G.CenteredFirstGeneration t b η) (i : I) (hi : 0 < G.ratio t i) :
    G.wordMap t [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b := by
  have hChild := h.child_inside ⟨i,hi⟩
  rw [G.activePlacedWord_eq_wordMap t ⟨i,hi⟩] at hChild
  exact hChild

theorem CenteredFirstGeneration.wordMap_disjoint {t : X} {b η : ℝ}
    (h : G.CenteredFirstGeneration t b η) (i j : I) (hne : i ≠ j)
    (hi : 0 < G.ratio t i) (hj : 0 < G.ratio t j) :
    Disjoint (G.wordMap t [i] '' resetDoublePyramid Q b) (G.wordMap t [j] '' resetDoublePyramid Q b) := by
  have hn : (⟨i,hi⟩ : G.ActiveSite t) ≠ ⟨j,hj⟩ := fun e => hne (congrArg Subtype.val e)
  have hDis := h.siblings hn
  dsimp only at hDis
  rw [G.activePlacedWord_eq_wordMap t ⟨i,hi⟩, G.activePlacedWord_eq_wordMap t ⟨j,hj⟩] at hDis
  exact hDis

theorem CenteredFirstGeneration.wordMap_flat {t : X} {b η : ℝ}
    (h : G.CenteredFirstGeneration t b η) (i : I) (hi : 0 < G.ratio t i)
    (z : Ambient ((n+1)+1)) (hz : z ∈ resetDoublePyramid Q b) :
    G.wordMap t [i] z ∈ G.base ∪ G.piece t [] ↔ z ∈ G.base := by
  have hFlat := h.flat ⟨i,hi⟩ z hz
  rw [G.activePlacedWord_eq_wordMap t ⟨i,hi⟩, G.activeMotion_piece, List.map_nil] at hFlat
  exact hFlat

theorem CenteredFirstGeneration.wordMap_subset_narrow {t : X} {b B η : ℝ}
    (h : G.CenteredFirstGeneration t B η) (hη : 0 ≤ η) (hηb : η < b) (hbB : b ≤ B)
    (i : I) (hi : 0 < G.ratio t i) :
    G.wordMap t [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b := by
  rintro z ⟨v,hv,rfl⟩
  have hv' := resetDoublePyramid_mono_aperture Q hbB hv
  have hm : G.wordMap t [i] v ∈ G.wordMap t [i] '' resetDoublePyramid Q B := mem_image_of_mem _ hv'
  have hB := h.wordMap_subset G i hi hm
  have hChild := h.child_thin ⟨i,hi⟩
  rw [G.activePlacedWord_eq_wordMap t ⟨i,hi⟩] at hChild
  have hClosed := hChild hm
  have hThin := centered_closedThinPyramid_height_le_resetWall hη hClosed
  have hPos : 0 < resetWall Q (G.wordMap t [i] v) := by
    by_contra! hn
    have hh : |(G.wordMap t [i] v) (Fin.last (n+1))| < B*resetWall Q (G.wordMap t [i] v) := hB
    have hz : resetWall Q (G.wordMap t [i] v) = 0 := le_antisymm hn infDist_nonneg
    rw [hz,mul_zero] at hh
    exact (abs_nonneg _).not_gt hh
  exact hThin.trans_lt (mul_lt_mul_of_pos_right hηb hPos)

/-- At a first-generation omission the actual frontier is already the
frozen frontier. Only the frozen geometry is needed to locate its seams. -/
theorem CenteredFirstGeneration.root_omission_subset_frozen {t : X} {b η : ℝ}
    (h : G.CenteredFirstGeneration t b η) (hBase : G.base = upperHalfSpace (n+1))
    (hη : 0 < η) (hηb : 2*η < b) :
    G.wordBoundaryCell t (resetDoublePyramid Q b) [] \
      (⋃ i, G.wordBoundaryCell t (resetDoublePyramid Q b) [i]) ⊆
      (frontier (G.base ∪ G.piece t []) ∩ resetDoublePyramid Q b) \
        (⋃ i, G.wordAperture t (resetDoublePyramid Q b) [i]) := by
  rw [G.wordBoundaryCell_root_diff_first_eq]
  let F := G.activeMotion t
  let W := resetDoublePyramid Q b
  let hp := G.activeMotion_ratio_pos t
  let H := F.markedCutoffHierarchy_of_unit_sites () (Nat.succ_pos n) hBase hp hη.le
    h.cap_inside h.child_inside h.siblings h.flat h.cap_thin h.child_thin
  have hSites : (⋃ i : G.ActiveSite t, F.placedWord () hp [i] '' W) =
      ⋃ i, G.wordAperture t W [i] := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      have hw : 0 < G.siteWidth t [i.val] := by simpa using i.property
      refine mem_iUnion.mpr ⟨i.val,?_⟩
      rw [wordAperture,ite_eq_left hw]
      change z ∈ (G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [i] '' W at hi
      rw [G.activePlacedWord_eq_wordMap t i] at hi
      exact hi
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      have hw : 0 < G.siteWidth t [i] := by
        by_contra h
        simp only [wordAperture, ite_eq_right h, notMem_empty] at hi
      have hp' : 0 < G.ratio t i := by simpa using hw
      refine mem_iUnion.mpr ⟨⟨i,hp'⟩,?_⟩
      change z ∈ (G.activeMotion t).placedWord () (G.activeMotion_ratio_pos t) [⟨i,hp'⟩] '' W
      rw [G.activePlacedWord_eq_wordMap t ⟨i,hp'⟩]
      simpa only [wordAperture,ite_eq_left hw] using hi
  have hChart (i : G.ActiveSite t) :
      ThinOutwardResetChart (G.base ∪ G.piece t []) (G.fluid t) (F.placedWord () hp [i] '' W) b η := by
    have hc := H.chart [] i
    rw [H.root_frozen] at hc
    have hSupp : H.support ([] ++ [i]) = F.placedWord () hp [i] '' W := rfl
    rw [hSupp] at hc
    have hBaseF : (G.activeMotion t).base = G.base := rfl
    simpa only [F, hBaseF, G.activeMotion_piece, List.map_nil, G.activeMotion_fluid] using hc
  have hOpen : IsOpen (G.base ∪ G.piece t []) := G.open_base.union (G.open_piece t [])
  have hSub : G.base ∪ G.piece t [] ⊆ G.fluid t := by
    rw [G.fluid_eq_motionDomain]
    exact union_subset_union_right G.base (subset_iUnion (fun v => G.piece t v) [])
  have hChanged := G.fluid_diff_frozen_subset_first_apertures t W (h.cap_subset G)
    (h.wordMap_subset G)
  rw [← hSites] at hChanged
  intro z hz
  refine ⟨⟨?_,hz.1.2⟩,hz.2⟩
  exact frontier_diff_subset_frontier_of_thin_reset hOpen (G.open_fluid t) hSub hη hηb
    (fun i : G.ActiveSite t => F.placedWord () hp [i] '' W) hChanged hChart
    ⟨hz.1.1,by rw [hSites]; exact hz.2⟩


/-- The literal world observation uses a half-width moving aperture with
the original full-width cylinder law. The only coverage data are the
affine seams of the first-generation frozen geometry. -/
theorem exists_centeredWorldPhysicalRootMotion_of_frozen_omissions
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {J : Type*} [Countable J] (a₀ : I) {η B K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hη : 0 < η) (hηB : 2*η < B)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t B η)
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (cut : X → J → TerminalAffineCut ((n+1)+1))
    (hFrozen : ∀ t, (frontier (G.base ∪ G.piece t []) ∩ resetDoublePyramid Q B) \
      (⋃ i, G.wordAperture t (resetDoublePyramid Q B) [i]) ⊆ ⋃ j, (cut t j).points) :
    ∃ (root : X → ProbabilityMeasure (ℕ → I)) (physical : PhysicalRootMotion (n+1) root)
      (encode : X → Ambient ((n+1)+1) → ℕ → I),
      (∀ t, physical.domain t = G.centeredWorldDomain t) ∧
      (∀ t, physical.rootPatch t = frameCylinder (initialRootBox (n+1))) ∧
      (∀ t m (w : Fin m → I), physical.cylinder t m w = G.centeredWorldAperture t (B/2) (List.ofFn w)) ∧
      (∀ t, MeasurePreserving (encode t) (G.centeredWorldRootMeasure t) (root t : Measure (ℕ → I))) ∧
      (∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
        G.centeredWorldRootMeasure t (G.centeredWorldBoundaryCell t B (List.ofFn w))) ∧
      (∀ t, ∀ᵐ z ∂G.centeredWorldRootMeasure t,
        0 < G.ratio t (encode t z 0) ∧ z ∈ G.centeredWorldAperture t B [encode t z 0]) ∧
      (∀ t m, ∀ᵐ z ∂G.centeredWorldRootMeasure t, ∃ w : Fin m → I,
        z ∈ G.centeredWorldBoundaryCell t (B/2) (List.ofFn w)) := by
  classical
  have hηhalf : η < B/2 := by linarith
  have hhalf : B/2 < B := by linarith
  have hAgree (t : X) (w : List I) (hw : 0 < G.siteWidth t w) :=
    G.fluid_word_agrees_of_first_generation t _ ((hLayout t).cap_subset G)
      ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G)
      ((hLayout t).wordMap_flat G) w hw
  have hAddress (t : X) :=
    G.exists_centeredAddress_of_affine_root_omissions t a₀ hη.le (hηhalf.trans hhalf)
      hBase (hThin t) (hShape t) hK hM hτ hτK ((hLayout t).cap_subset G)
      ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G)
      ((hLayout t).wordMap_flat G) (cut t)
      (((hLayout t).root_omission_subset_frozen G hBase hη hηB).trans (hFrozen t))
  choose root encode hLaw hCyl hFirst hCover using hAddress
  let centered := G.physicalCenteredRootMotion_of_wide_windows hBase hMounted hη.le hηhalf hhalf
    hThin hShape hK hM hτ hτK
    (fun t => (hLayout t).wordMap_subset_narrow G hη.le hηhalf hhalf.le) hAgree hCyl
  let physical := centered.translateCenteredAttenuation
  refine ⟨root,physical,fun t => encode t ∘ (T).symm, fun _ => rfl,
    fun t => centered.translateCenteredAttenuation_rootPatch (x := t) rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact fun t => G.measurePreserving_centeredWorldEncoder t (hLaw t)
  · intro t m w
    rw [G.centeredWorldRootMeasure_boundaryCell]
    exact hCyl t m w
  · intro t
    apply G.ae_centeredWorldRoot t
    filter_upwards [hFirst t] with z hz
    simp only [Function.comp_apply, (T).symm_apply_apply]
    have hw : 0 < G.siteWidth t [encode t z 0] := by simpa using hz.1
    exact ⟨hz.1, mem_image_of_mem T (by rw [wordAperture,ite_eq_left hw]; exact hz.2)⟩
  · intro t
    apply G.ae_centeredWorldWordCoverage
    intro m
    filter_upwards [hCover t m] with z hz
    obtain ⟨w,hw⟩ := hz
    refine ⟨w,?_⟩
    rw [G.centered_word_cells_eq_shrunk hη.le hηhalf hhalf.le t (List.ofFn w)
      hBase (hThin t) (hAgree t (List.ofFn w))]
    exact hw

end ResetMotion

end

end ABG5
