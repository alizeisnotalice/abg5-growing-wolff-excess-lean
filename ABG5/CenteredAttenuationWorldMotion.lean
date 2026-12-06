module

public import ABG5.CenteredAttenuationAddress
public import ABG5.AttenuationFirstGeneration

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]
local notation "Q" => sweepUnitBase (n+1)
local notation "Root" => frameCylinder (centeredAttenuationRootBox (n+1))
local notation "WorldRoot" => frameCylinder (initialRootBox (n+1))
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))

theorem horizontalTranslate_centeredAttenuation_apply (z : Ambient ((n+1)+1)) :
    T z = attenuationUnitCenter (n+1) + z := rfl

theorem horizontalTranslate_centeredAttenuationAperture (b : ℝ) :
    T '' resetDoublePyramid Q b = resetDoublePyramid (frameUnitOpenCube (n+1)) b := by
  rw [← terminalUnitBase_eq_sweepUnitBase]
  exact image_translate_terminalUnitPyramid b

namespace ResetMotion

variable (G : ResetMotion ((n+1)+1) X I)

def centeredWorldDomain (t : X) : Set (Ambient ((n+1)+1)) :=
  T '' G.fluid t

theorem isOpen_centeredWorldDomain (t : X) : IsOpen (G.centeredWorldDomain t) :=
  (T).isOpenMap _ (G.open_fluid t)

def centeredWorldAperture (t : X) (b : ℝ) (w : List I) : Set (Ambient ((n+1)+1)) :=
  T '' G.wordAperture t (resetDoublePyramid Q b) w

theorem centeredWorldAperture_eq_conjugated (t : X) (b : ℝ) (w : List I) :
    G.centeredWorldAperture t b w =
      if 0 < G.siteWidth t w then
        (fun z => T (G.wordMap t w ((T).symm z))) '' resetDoublePyramid (frameUnitOpenCube (n+1)) b
      else ∅ := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [centeredWorldAperture, G.wordAperture_eq_image _ _ _ hw,
      ite_eq_left hw, ← horizontalTranslate_centeredAttenuationAperture]
    simp only [image_image, (T).symm_apply_apply, G.wordSimilarity_apply]
  · rw [centeredWorldAperture, wordAperture, ite_eq_right hw, ite_eq_right hw, image_empty]

def centeredWorldBoundaryCell (t : X) (b : ℝ) (w : List I) : Set (Ambient ((n+1)+1)) :=
  frontier (G.centeredWorldDomain t) ∩ G.centeredWorldAperture t b w

theorem image_centeredWordBoundaryCell (t : X) (b : ℝ) (w : List I) :
    T '' G.wordBoundaryCell t (resetDoublePyramid Q b) w = G.centeredWorldBoundaryCell t b w := by
  rw [wordBoundaryCell, centeredWorldBoundaryCell, centeredWorldDomain, centeredWorldAperture,
    image_inter (T).injective, (T).image_frontier]

def centeredRootMeasure (t : X) : Measure (Ambient ((n+1)+1)) :=
  normalizeOn (planarEntranceMeasure (G.open_fluid t)) Root

def centeredWorldRootMeasure (t : X) : Measure (Ambient ((n+1)+1)) :=
  normalizeOn (planarEntranceMeasure (G.isOpen_centeredWorldDomain t)) WorldRoot

theorem centeredRootMeasure_map_midpoint (t : X) :
    (G.centeredRootMeasure t).map T = G.centeredWorldRootMeasure t := by
  rw [centeredRootMeasure, centeredWorldRootMeasure, normalizeOn_planarEntranceMeasure_horizontalTranslate,
    horizontalTranslate_centeredAttenuationRootCylinder]
  · rfl
  · exact (isOpen_frameCylinder _).measurableSet

theorem centeredWorldRootMeasure_boundaryCell (t : X) (b : ℝ) (w : List I) :
    G.centeredWorldRootMeasure t (G.centeredWorldBoundaryCell t b w) =
      G.centeredRootMeasure t (G.wordBoundaryCell t (resetDoublePyramid Q b) w) := by
  rw [← G.centeredRootMeasure_map_midpoint, ← G.image_centeredWordBoundaryCell,
    map_horizontalTranslate_apply_image]
  exact isClosed_frontier.measurableSet.inter
    (G.isOpen_wordAperture t (isOpen_resetDoublePyramid Q b) w).measurableSet

theorem centeredWorldDomain_phaseModels (t : X) {K M τ : ℝ}
    (h : OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    OutwardPhaseModels (n+1) K M τ (G.centeredWorldDomain t) :=
  h.horizontalTranslate _

theorem centeredWorldDomain_compact (t : X)
    (h : IsCompact (closure (G.fluid t \ upperHalfSpace (n+1)))) :
    IsCompact (closure (G.centeredWorldDomain t \ upperHalfSpace (n+1))) := by
  change IsCompact (closure ((T '' G.fluid t) \ upperHalfSpace (n+1)))
  rw [← horizontalTranslate_image_upperHalfSpace (centeredAttenuationMidpoint (n+1)),
    ← image_sdiff (T).injective, ← (T).image_closure]
  exact h.image (T).continuous

theorem centeredWorldDomain_zero {t : X} (hBase : G.base = upperHalfSpace (n+1))
    (hZero : G.amplitude t = 0) : G.centeredWorldDomain t = upperHalfSpace (n+1) := by
  rw [centeredWorldDomain, G.fluid_eq_base_of_amplitude_zero hZero, hBase,
    horizontalTranslate_image_upperHalfSpace]

theorem centeredWorld_frontier_subset_root_or_plane (t : X) {η : ℝ} (hη : 0 ≤ η)
    (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) :
    frontier (G.centeredWorldDomain t) ⊆ WorldRoot ∪ {z | z (Fin.last (n+1)) = 0} := by
  rw [centeredWorldDomain, ← (T).image_frontier]
  rintro _ ⟨z,hz,rfl⟩
  have h := centeredFrontier_subset_root_or_plane
    (fun _ hw => G.centered_frontier_thin_from_global_lower hη t hBase hThin hw) hz
  rcases h with hzRoot | hzPlane
  · exact Or.inl (horizontalTranslate_centeredAttenuationRootCylinder (n+1) ▸ mem_image_of_mem T hzRoot)
  · exact Or.inr (by simpa only [mem_ofPred_eq, horizontalTranslate_height] using hzPlane)

theorem ae_centeredWorldRoot (t : X) {p : Ambient ((n+1)+1) → Prop}
    (h : ∀ᵐ z ∂G.centeredRootMeasure t, p (T z)) :
    ∀ᵐ z ∂G.centeredWorldRootMeasure t, p z := by
  rw [← G.centeredRootMeasure_map_midpoint]
  exact (T).measurableEmbedding.ae_map_iff.mpr h

variable [MeasurableSpace I]

theorem measurePreserving_centeredWorldEncoder (t : X)
    {root : Measure (ℕ → I)} {encode : Ambient ((n+1)+1) → ℕ → I}
    (h : MeasurePreserving encode (G.centeredRootMeasure t) root) :
    MeasurePreserving (encode ∘ (T).symm) (G.centeredWorldRootMeasure t) root := by
  have hT : MeasurePreserving T (G.centeredRootMeasure t) (G.centeredWorldRootMeasure t) :=
    ⟨(T).measurable, G.centeredRootMeasure_map_midpoint t⟩
  have hInv : MeasurePreserving (T).symm (G.centeredWorldRootMeasure t) (G.centeredRootMeasure t) := by
    refine ⟨(T).symm.measurable, ?_⟩
    rw [← hT.map_eq, Measure.map_map (T).symm.measurable (T).measurable]
    simp only [(T).symm_comp_self, Measure.map_id]
  exact h.comp hInv

theorem ae_centeredWorldWordCoverage (t : X) (b : ℝ)
    (hCover : ∀ m, ∀ᵐ z ∂G.centeredRootMeasure t, ∃ w : Fin m → I,
      z ∈ G.wordBoundaryCell t (resetDoublePyramid Q b) (List.ofFn w)) :
    ∀ m, ∀ᵐ z ∂G.centeredWorldRootMeasure t, ∃ w : Fin m → I,
      z ∈ G.centeredWorldBoundaryCell t b (List.ofFn w) := by
  intro m
  apply G.ae_centeredWorldRoot t
  filter_upwards [hCover m] with z hz
  obtain ⟨w,hw⟩ := hz
  refine ⟨w,?_⟩
  rw [← G.image_centeredWordBoundaryCell]
  exact mem_image_of_mem T hw

end ResetMotion

end

end ABG5
