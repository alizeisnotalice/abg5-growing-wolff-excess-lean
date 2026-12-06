module

public import ABG5.CenteredAttenuationWorldAddress
public import Harmonic.PoleComparison

/-! Propagation of a genuine one-generation null omission through the
literal reset motion using the common-window Brownian exit law. -/

@[expose] public section

namespace ABG5

noncomputable section

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ}
local notation "E" => Ambient ((n+1)+1)
local notation "Q" => sweepUnitBase (n+1)
local notation "Root" => frameCylinder (centeredAttenuationRootBox (n+1))
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))

private theorem similarity_finiteExit {a : E} {s : ℝ} (hs : 0 < s)
    (L : E ≃ₗᵢ[ℝ] E) {D : Set E} {p : E} (hD : IsOpen D)
    (hFin : ∀ᵐ γ ∂euclideanWiener ((n+1)+1) p, exitTime D γ ≠ ⊤) :
    ∀ᵐ γ ∂euclideanWiener ((n+1)+1) (exitSimilarity a hs L p),
      exitTime (exitSimilarity a hs L '' D) γ ≠ ⊤ := by
  let e := exitSimilarity a hs L
  let path := exitSimilarityPath a hs L
  change ∀ᵐ γ ∂euclideanWiener ((n+1)+1) (e p), exitTime (e '' D) γ ≠ ⊤
  rw [← map_exitSimilarityPath_euclideanWiener a hs L p]
  apply (ae_map_iff (measurable_exitSimilarityPath a hs L).aemeasurable
    (measurableSet_finiteExit (e.isOpenMap D hD))).2
  filter_upwards [hFin] with γ hγ
  have hScale : s.toNNReal ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (Real.toNNReal_pos.mpr hs))
  exact (exitTime_ne_top_reparametrized_iff (D := D) e hScale
    (exitSimilarityPath_apply a hs L γ)).mpr hγ

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

private theorem wordBoundaryCell_root_diff_measurableSet [Countable I] (t : X)
    {R : Set E} (hR : IsOpen R) :
    MeasurableSet (G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])) := by
  apply MeasurableSet.diff
  · exact isClosed_frontier.measurableSet.inter (G.isOpen_wordAperture t hR []).measurableSet
  · exact MeasurableSet.iUnion fun i =>
      isClosed_frontier.measurableSet.inter (G.isOpen_wordAperture t hR [i]).measurableSet

private theorem wordBoundaryCell_diff_children_subset_root_omission_image
    (t : X) {R : Set E} (hR : IsOpen R)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (w : List I) (hw : 0 < G.siteWidth t w)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ R = G.fluid t ∩ R) :
    G.wordBoundaryCell t R w \ (⋃ i, G.wordBoundaryCell t R (w ++ [i])) ⊆
      G.wordSimilarity t w hw '' (G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])) := by
  intro z hz
  have he := G.wordBoundaryCell_append_of_agreement t hR hChild w [] hw hAgree
  rw [List.append_nil] at he
  obtain ⟨y, hy, rfl⟩ := (he ▸ hz.1)
  refine ⟨y, ⟨hy, ?_⟩, rfl⟩
  intro hh
  obtain ⟨i, hi⟩ := mem_iUnion.mp hh
  apply hz.2
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [G.wordBoundaryCell_append_of_agreement t hR hChild w [i] hw hAgree]
  exact ⟨y,hi,rfl⟩

/-- A first-generation omission with zero actual planar flux is null in
every positive word. The equality of domains on the actual word window
transfers Brownian nullity between arbitrary interior poles. -/
theorem ae_wordBoundaryCell_of_root_omission_null [Countable I] (t : X)
    {R : Set E} (hR : IsOpen R)
    (hCap : G.piece t [] ⊆ R)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    {K M τ : ℝ} (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hRoot : planarEntranceMeasure (G.open_fluid t)
      (G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])) = 0) :
    ∀ m, ∀ᵐ z ∂(planarEntranceMeasure (G.open_fluid t)).restrict R,
      ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
  let ν := planarEntranceMeasure (G.open_fluid t)
  let D := G.fluid t
  let S := G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])
  have hOpen : IsOpen D := G.open_fluid t
  have hMeas : MeasurableSet S := G.wordBoundaryCell_root_diff_measurableSet t hR
  have hSR : S ⊆ R := by
    intro z hz
    have hh := hz.1.2
    rwa [G.wordAperture_nil] at hh
  have hSD : S ⊆ Dᶜ := by
    intro z hz
    have hh := hz.1.1
    rw [hOpen.frontier_eq] at hh
    exact hh.2
  obtain ⟨floor,hFloor⟩ := hShape.lower
  let p := horizontalLayer 1 (0 : Ambient (n+1))
  have hp : p ∈ upperHalfSpace (n+1) := by
    change 0 < p (Fin.last (n+1))
    rw [horizontalLayer_height]
    norm_num
  have hpD : p ∈ D := hShape.upper hp
  have hAC := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous hOpen
    hShape.upper hFloor hp
  have hHarmonic : harmonicMeasure D p S = 0 := hAC.1 hRoot
  have hFin (z : E) : ∀ᵐ γ ∂euclideanWiener ((n+1)+1) z, exitTime D γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last (n+1)) hFloor
  have hNull (w : List I) :
      ν (G.wordBoundaryCell t R w \ (⋃ i, G.wordBoundaryCell t R (w ++ [i]))) = 0 := by
    by_cases hw : 0 < G.siteWidth t w
    · let e := G.wordSimilarity t w hw
      let U := e '' D
      let W := e '' R
      let S' := e '' S
      have hU : IsOpen U := e.isOpenMap _ hOpen
      have hW : IsOpen W := e.isOpenMap _ hR
      have hUC : IsPreconnected U := hShape.connected.isPreconnected.image _ e.continuous.continuousOn
      have hUF (z : E) (hz : z ∈ U) :
          ∀ᵐ γ ∂euclideanWiener ((n+1)+1) z, exitTime U γ ≠ ⊤ := by
        obtain ⟨x,hx,rfl⟩ := hz
        exact similarity_finiteExit hw _ hOpen (hFin x)
      have hAgree := G.fluid_word_agrees_of_first_generation t R hCap hChild hSiblings hFlat w hw
      have hWindow : U ∩ W = D ∩ W := by
        ext z
        obtain ⟨y,rfl⟩ := e.surjective z
        change (e y ∈ e '' D ∧ e y ∈ e '' R) ↔ (e y ∈ D ∧ e y ∈ e '' R)
        simp only [e.injective.mem_set_image]
        change y ∈ D ∩ R ↔ y ∈ e ⁻¹' D ∩ R
        rw [hAgree]
      have hS'W : S' ⊆ W := image_mono hSR
      have hS'U : S' ⊆ Uᶜ := by
        rintro _ ⟨y,hy,rfl⟩
        exact fun h => hSD hy (e.injective.mem_set_image.mp h)
      have hS'D : S' ⊆ Dᶜ := by
        intro z hz hh
        exact hS'U hz (show z ∈ U ∩ W from hWindow.symm ▸ ⟨hh,hS'W hz⟩).1
      have hCov : harmonicMeasure U (e p) S' = 0 := by
        change harmonicMeasure (e '' D) (e p) (e '' S) = 0
        exact (harmonicMeasure_similarity_apply_image
          (G.wordMap t w 0) hw (G.wordTurn w) hOpen hMeas p).trans hHarmonic
      have hMoved : harmonicMeasure D p S' = 0 :=
        (harmonicMeasure_common_window_null_iff (by omega : 0 < (n+1)+1)
          hU hOpen hW hUC hShape.connected.isPreconnected hUF (fun z _ => hFin z)
          hWindow (e.measurableEmbedding.measurableSet_image' hMeas) hS'W hS'U hS'D
          (mem_image_of_mem _ hpD) hpD).mp hCov
      exact measure_mono_null (G.wordBoundaryCell_diff_children_subset_root_omission_image
        t hR hChild w hw hAgree) (hAC.2 hMoved)
    · simp [wordBoundaryCell, wordAperture, hw]
  have hGood : ∀ᵐ z ∂ν, ∀ w : List I, z ∈ G.wordBoundaryCell t R w →
      ∃ i, z ∈ G.wordBoundaryCell t R (w ++ [i]) := by
    apply ae_all_iff.mpr
    intro w
    rw [ae_iff]
    convert hNull w using 2
    ext z
    simp [not_imp]
  have hFront := planarEntranceMeasure_ae_frontier hOpen hShape.upper hFloor
  intro m
  apply (ae_restrict_iff' hR.measurableSet).mpr
  filter_upwards [hFront,hGood] with z hz hzg hzR
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    rw [List.ofFn_zero, wordBoundaryCell, G.wordAperture_nil]
    exact ⟨hz,hzR⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,hi⟩ := hzg (List.ofFn w) hw
    refine ⟨Fin.snoc w i,?_⟩
    simpa only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append] using hi


/-- Construct the normalized centered law from zero actual first-generation flux. -/
theorem exists_centeredAddress_of_root_omission_null
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] (t : X) (a₀ : I)
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b)
    (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    let R := resetDoublePyramid Q b
    let μ := normalizeOn (planarEntranceMeasure (G.open_fluid t)) Root
    G.piece t [] ⊆ R →
    (∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) →
    (∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R)) →
    (∀ i, 0 < G.ratio t i → ∀ z ∈ R,
      G.wordMap t [i] z ∈ G.base ∪ G.piece t [] ↔ z ∈ G.base) →
    planarEntranceMeasure (G.open_fluid t)
      (G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])) = 0 →
    ∃ (root : ProbabilityMeasure (ℕ → I)) (encode : Ambient ((n+1)+1) → ℕ → I),
      MeasurePreserving encode μ (root : Measure (ℕ → I)) ∧
      (∀ m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
        μ (G.wordBoundaryCell t R (List.ofFn w))) ∧
      (∀ᵐ z ∂μ, 0 < G.ratio t (encode z 0) ∧ z ∈ G.wordMap t [encode z 0] '' R) ∧
      ∀ m, ∀ᵐ z ∂μ, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
  intro R μ hCap hChild hSiblings hFlat hNull
  let ν := planarEntranceMeasure (G.open_fluid t)
  have hR : IsOpen R := isOpen_resetDoublePyramid Q b
  obtain ⟨D,hD,hDiam⟩ := centeredAperture_bounded (n := n) (hη.trans_lt hηb)
  obtain ⟨floor,hFloor⟩ := hShape.lower
  have hFin : ν Root < ∞ := frameCylinder_planarFlux_lt_top (G.open_fluid t) hShape.upper
    (H := -floor) (by simpa only [neg_neg] using hFloor) _
  have hPos : 0 < ν Root := by
    by_contra! hh
    have h := centeredRoot_planar_flux_pos (G.open_fluid t) hShape hK hM hτ hτK
    have hn : ν Root = 0 := le_antisymm hh bot_le
    change 0 < (ν Root).toReal at h
    simp [hn] at h
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) hShape.upper hFloor
  have hTrim := centeredFrontier_inter_root_subset_aperture hηb
    (fun _ hz => G.centered_frontier_thin_from_global_lower hη t hBase hThin hz)
  have hCover := G.ae_wordBoundaryCell_of_root_omission_null t hR hCap hChild hSiblings
    hFlat hShape hNull
  obtain ⟨root,encode,hLaw,hCyl,hFirst⟩ := G.exists_normalizedRootAddress_of_apertureCoverage t a₀ hR
    hD hDiam hChild hSiblings (fun i => 0 < G.ratio t i) (fun i => G.wordMap t [i] '' R)
    (fun _ hi => hi) (fun _ _ => rfl) (centeredAperture_subset_root b) hFront
    (by rw [sdiff_eq_empty.mpr hTrim, measure_empty]) hPos hFin hCover
  refine ⟨root,encode,hLaw,hCyl,hFirst,fun m => ?_⟩
  have hAe (z : Ambient ((n+1)+1)) (hz : z ∈ frontier (G.fluid t)) : z ∈ Root ↔ z ∈ R :=
    ⟨fun h => hTrim ⟨hz,h⟩, fun h => centeredAperture_subset_root (n := n) b h⟩
  have hEq : μ = normalizeOn ν R := by
    have hEq : Root =ᵐ[ν] R := hFront.mono hAe
    change normalizeOn ν Root = _
    unfold normalizeOn
    rw [measure_congr hEq, Measure.restrict_congr_set hEq]
  rw [hEq]
  exact Measure.ae_smul_measure (hCover m) _


/-- The centered world motion uses the same actual one-generation null
claim, at the fixed full-width aperture, for every amplitude. -/
theorem exists_centeredWorldPhysicalRootMotion_of_root_omission_null
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (a₀ : I) {η B K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hη : 0 ≤ η) (hηB : 2*η < B)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t B η)
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hRoot : ∀ t, planarEntranceMeasure (G.open_fluid t)
      (G.wordBoundaryCell t (resetDoublePyramid Q B) [] \
        (⋃ i, G.wordBoundaryCell t (resetDoublePyramid Q B) [i])) = 0) :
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
    G.exists_centeredAddress_of_root_omission_null t a₀ hη (hηhalf.trans hhalf)
      hBase (hThin t) (hShape t) hK hM hτ hτK ((hLayout t).cap_subset G)
      ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G)
      ((hLayout t).wordMap_flat G) (hRoot t)
  choose root encode hLaw hCyl hFirst hCover using hAddress
  let centered := G.physicalCenteredRootMotion_of_wide_windows hBase hMounted hη hηhalf hhalf
    hThin hShape hK hM hτ hτK
    (fun t => (hLayout t).wordMap_subset_narrow G hη hηhalf hhalf.le) hAgree hCyl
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
    rw [G.centered_word_cells_eq_shrunk hη hηhalf hhalf.le t (List.ofFn w)
      hBase (hThin t) (hAgree t (List.ofFn w))]
    exact hw


/-- Convert a measured frozen omission in world coordinates into the
actual centered first-generation null condition. The measure is the
actual insertion domain's planar law on both sides. -/
theorem root_omission_null_of_world_frozen_null [Countable I] (t : X)
    {b η : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hBase : G.base = upperHalfSpace (n+1)) (hLayout : G.CenteredFirstGeneration t b η)
    {F : Set E} (hFrozen : T '' (G.base ∪ G.piece t []) = F)
    (hWorld : planarEntranceMeasure (G.isOpen_centeredWorldDomain t)
      ((frontier F ∩ resetDoublePyramid (frameUnitOpenCube (n+1)) b) \
        (⋃ i, G.centeredWorldAperture t b [i])) = 0) :
    planarEntranceMeasure (G.open_fluid t)
      (G.wordBoundaryCell t (resetDoublePyramid Q b) [] \
        (⋃ i, G.wordBoundaryCell t (resetDoublePyramid Q b) [i])) = 0 := by
  let R := resetDoublePyramid Q b
  let S := G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i])
  have hMeas : MeasurableSet (T '' S) :=
    (T).measurableEmbedding.measurableSet_image'
      (G.wordBoundaryCell_root_diff_measurableSet t (isOpen_resetDoublePyramid Q b))
  have hSub : (T '' S) ⊆
      (frontier F ∩ resetDoublePyramid (frameUnitOpenCube (n+1)) b) \
        ⋃ i, G.centeredWorldAperture t b [i] := by
    rintro z ⟨y,hy,rfl⟩
    have hh := hLayout.root_omission_subset_frozen G hBase hη hηb hy
    have hf : T y ∈ frontier F := by
      rw [← hFrozen, ← (T).image_frontier]
      exact mem_image_of_mem _ hh.1.1
    have hr := mem_image_of_mem T hh.1.2
    rw [horizontalTranslate_centeredAttenuationAperture] at hr
    refine ⟨⟨hf,hr⟩,fun h => hh.2 ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i, (T).injective.mem_set_image.mp hi⟩
  have hImage := measure_mono_null hSub hWorld
  change planarEntranceMeasure (G.open_fluid t) S = 0
  rw [← (T).injective.preimage_image S, ← Measure.map_apply (T).measurable hMeas,
    planarEntranceMeasure_map_horizontalTranslate]
  exact hImage

end ResetMotion

end

end ABG5
