module

public import ABG5.HighSeedIndexedNativeRecords
public import ABG5.CenteredAttenuationMetric
public import ABG5.CenteredAttenuationGeometry

/-! Literal root, centered return and metric data of the three-dimensional seed. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise Topology Function

noncomputable section

variable {I : Type*}

abbrev initialReturnAperture (b : ℝ) := resetDoublePyramid (sweepUnitBase 2) b

/-- The actual aperture rooted over the initial unit square is retained
inside the literal observation pyramid. -/
theorem initialReturnAperture_subset_root {b : ℝ} (hb : 0 < b) (hbR : b ≤ 1/4) :
    initialReturnAperture b ⊆ initialRootAperture := by
  change resetDoublePyramid (sweepUnitBase 2) b ⊆ initialRootAperture
  rw [centered_resetDoublePyramid_eq_rootDoublePyramid (n := 1) hb]
  intro z hz i
  have ht := hz i
  have hGap := pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) hb.le
  exact ht.trans_le (mul_le_mul_of_nonneg_right hbR hGap.le)

/-- The root normalization used by the initial score is exactly the
centered physical return normalization. -/
theorem InitialMarkedRepeat.rootMeasure_eq_centered {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit I} {η b r K M τ : ℝ}
    (P : InitialMarkedRepeat F G b η r)
    (hη : 0 ≤ η) (hηb : η < b) (hbR : b ≤ 1/4)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels 2 K M τ (G.fluid ())) :
    normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture =
      G.centeredRootMeasure () := by
  let R := initialReturnAperture b
  have hb := hη.trans_lt hηb
  have hEq := centered_resetDoublePyramid_eq_rootDoublePyramid (n := 1) hb
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid ()) hShape.upper (P.fluid_floor hη hGen)
  have hCentered := G.centeredRootMeasure_eq_return () hη hηb P.base_eq (P.fluid_thin hGen) hShape
  rw [hCentered]
  have hSets : initialRootAperture =ᵐ[planarEntranceMeasure (G.open_fluid ())]
      doublePyramidRoot (G.fluid ()) (0 : Ambient 3) 1 b := by
    filter_upwards [hFront] with z hz
    change z ∈ initialRootAperture ↔ z ∈ frontier (G.fluid ()) ∩ rootDoublePyramid 0 1 b
    rw [← hEq]
    refine ⟨fun hzR => ⟨hz,?_⟩,fun hz' => initialReturnAperture_subset_root hb hbR hz'.2⟩
    rw [hEq]
    rcases P.frontier_carrier hη hηb hGen hz with hr | hPlan
    · exact hr
    · intro i
      have ht := hzR i
      have hGap : 0 < pyramidWallGap (0 : Ambient 3) 1 i z :=
        pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) (by norm_num)
      change z (Fin.last 2) = 0 at hPlan
      simpa only [pyramidHeight, PiLp.zero_apply, sub_zero, hPlan, abs_zero] using mul_pos hb hGap
  unfold normalizeOn
  rw [measure_congr hSets, Measure.restrict_congr_set hSets]

/-- The full physical hierarchy on the initial seed supplies the centered
first-generation geometry on the same genuinely active sites. -/
theorem InitialMarkedHierarchy.centeredFirstGeneration {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit I} {η b r : ℝ}
    (H : InitialMarkedHierarchy G b η) (P : InitialMarkedRepeat F G b η r)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    G.CenteredFirstGeneration () b η := by
  let R := initialReturnAperture b
  have hPlaced (i : G.ActiveSite ()) (x : Ambient 3) :
      (G.activeMotion ()).placedWord () (G.activeMotion_ratio_pos ()) [i] x =
        G.placedWord () H.ratio_pos [i.val] x := by
    rw [ResetMotion.placedWord,ResetMotion.wordSimilarity_apply,
      ResetMotion.placedWord,ResetMotion.wordSimilarity_apply,G.activeMotion_wordMap]
    rfl
  have hImage (i : G.ActiveSite ()) :
      (G.activeMotion ()).placedWord () (G.activeMotion_ratio_pos ()) [i] '' R =
        G.placedWord () H.ratio_pos [i.val] '' R :=
    congrArg (fun f : Ambient 3 → Ambient 3 => f '' R) (funext (hPlaced i))
  have hRoot : (G.activeMotion ()).piece () [] = G.piece () [] := by
    rw [G.activeMotion_piece,List.map_nil]
  have hDis : Pairwise fun i j => Disjoint (G.placedWord () H.ratio_pos [i] '' R)
      (G.placedWord () H.ratio_pos [j] '' R) := by
    intro i j hij
    have hh := H.hierarchy.disjoint [i] [j] (by simpa using hij) (by simpa using hij.symm)
    rw [H.support_eq] at hh
    exact hh
  refine ⟨hRoot.symm ▸ H.root_piece,?_,?_,?_,?_,?_⟩
  · rw [hRoot]
    exact (sdiff_subset_sdiff_left (P.frozen_eq ▸ subset_union_right)).trans hGen
  · intro i
    rw [hImage]
    exact H.first_inside i.val
  · intro i j hij
    rw [hImage,hImage]
    exact hDis (fun hh => hij (Subtype.ext hh))
  · intro i z hz
    rw [hPlaced,hRoot]
    exact H.first_flat i.val z hz
  · intro i
    rw [hImage,G.placedWord_unitSupport_eq,← P.support_eq]
    exact P.support_thin i.val

/-- The centered marking mounts the literal fixed repeat when its foot
is the planar projection used by the physical site constructor. -/
theorem InitialMarkedHierarchy.mounted_of_foot {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit I} {η b r : ℝ}
    (H : InitialMarkedHierarchy G b η) (P : InitialMarkedRepeat F G b η r)
    (hFoot : G.foot = resetFrameFoot) :
    G.Mounted := by
  intro u
  cases u
  apply G.mounted_at_of_normalized_flat_sites () H.ratio_pos P.base_eq hFoot
    (sweepUnitBase 2) b H.root_piece H.first_inside _ H.first_flat
  intro i j hij
  have hh := H.hierarchy.disjoint [i] [j] (by simpa using hij) (by simpa using hij.symm)
  rw [H.support_eq] at hh
  exact hh

section Coverage

variable [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- The exact cylinder law fills every level of the same physical
aperture coding, by countable disjointness and total root mass. -/
theorem InitialMarkedHierarchy.ae_covered_of_cylinderLaw {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit I} {η b r : ℝ}
    (H : InitialMarkedHierarchy G b η) (P : InitialMarkedRepeat F G b η r)
    (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hb : 0 < b) (hbR : b ≤ 1/4)
    (μ : Measure (Ambient 3)) [IsProbabilityMeasure μ] (root : ProbabilityMeasure (ℕ → I))
    (hLaw : ∀ m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
      μ (G.wordBoundaryCell () (initialReturnAperture b) (List.ofFn w))) :
    ∀ m, ∀ᵐ z ∂μ, ∃ w : Fin m → I,
      z ∈ G.wordBoundaryCell () (initialReturnAperture b) (List.ofFn w) := by
  let R := initialReturnAperture b
  let hLayout := H.centeredFirstGeneration P hGen
  have hOpen := isOpen_resetDoublePyramid (sweepUnitBase 2) b
  have hDiam (x : Ambient 3) (hx : x ∈ R) (y : Ambient 3) (hy : y ∈ R) : dist x y ≤ 10 := by
    have hx' : dist x 0 < 5 := initialRootAperture_bounded (initialReturnAperture_subset_root hb hbR hx)
    have hy' : dist y 0 < 5 := initialRootAperture_bounded (initialReturnAperture_subset_root hb hbR hy)
    have h := dist_triangle x 0 y
    rw [dist_comm 0 y] at h
    linarith
  let cells := G.nestedWordBoundaryCells () hOpen (show (0:ℝ) ≤ 10 by norm_num) hDiam
    (hLayout.wordMap_subset G) (hLayout.wordMap_disjoint G) (μ := 0) (fun _ => by simp)
  intro m
  have hDisj : Pairwise (Disjoint on fun w : Fin m → I => addressCylinder w) := by
    intro u v hne
    refine Set.disjoint_left.mpr (fun w hu hv => hne ?_)
    change addressPrefix m w = u at hu
    change addressPrefix m w = v at hv
    exact hu.symm.trans hv
  have hWhole : (⋃ w : Fin m → I, addressCylinder w) = univ := by
    ext w
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨addressPrefix m w,rfl⟩
  have hMeas : ∀ w : Fin m → I, MeasurableSet (addressCylinder w) :=
    fun w => addressFiltration.le m _ (measurableSet_addressCylinder w)
  have hMass : μ (⋃ w, cells.cell m w) = 1 := by
    rw [measure_iUnion (cells.disjoint_cells m) (cells.measurable_cell m)]
    simp_rw [show ∀ w, μ (cells.cell m w) = (root : Measure (ℕ → I)) (addressCylinder w)
      from fun w => (hLaw m w).symm]
    rw [← measure_iUnion hDisj hMeas,hWhole,measure_univ]
  rw [ae_iff]
  change μ {z | ¬∃ w, z ∈ cells.cell m w} = 0
  rw [show {z | ¬∃ w, z ∈ cells.cell m w} = (⋃ w, cells.cell m w)ᶜ by ext z; simp]
  rw [measure_compl (MeasurableSet.iUnion (cells.measurable_cell m)) (measure_ne_top μ _),
    measure_univ,hMass,tsub_self]

/-- The metric cylinders and trap are for the exact initial root
probability law and the same physical contractions. -/
theorem InitialMarkedHierarchy.exists_initialMetricTrap {F : Set (Ambient 3)}
    {G : ResetMotion 3 Unit I} {η b r K M τ : ℝ}
    (H : InitialMarkedHierarchy G b η) (P : InitialMarkedRepeat F G b η r)
    (hMounted : G.Mounted) (hGen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hη : 0 ≤ η) (hηb : η < b) (hbR : b ≤ 1/4)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : OutwardPhaseModels 2 K M τ (G.fluid ()))
    (root : ProbabilityMeasure (ℕ → I)) (encode : Ambient 3 → ℕ → I)
    (hEncode : MeasurePreserving encode (normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture)
      (root : Measure (ℕ → I)))
    (hLaw : ∀ m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture)
        (G.wordBoundaryCell () (initialReturnAperture b) (List.ofFn w))) :
    ∃ metric : AddressMetricCoding (root : Measure (ℕ → I))
        (normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture),
      (∀ m w, metric.cell m w = G.wordAperture () (initialReturnAperture b) (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (G.ratio ())) := by
  let μ := normalizeOn (planarEntranceMeasure (G.open_fluid ())) initialRootAperture
  have hMu : μ = G.centeredRootMeasure () := P.rootMeasure_eq_centered hη hηb hbR hGen hShape
  have hProb : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hEncode.measurable.aemeasurable).mp
      (hEncode.map_eq.symm ▸ root.2)
  have hCover := H.ae_covered_of_cylinderLaw P hGen (hη.trans_lt hηb) hbR μ root hLaw
  have hCover' : ∀ (_ : Unit) m, ∀ᵐ z ∂G.centeredRootMeasure (),
      ∃ w : Fin m → I, z ∈ G.wordBoundaryCell () (initialReturnAperture b) (List.ofFn w) :=
    fun _ m => hMu ▸ hCover m
  have hLaw' : ∀ (_ : Unit) m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
      G.centeredRootMeasure () (G.wordBoundaryCell () (initialReturnAperture b) (List.ofFn w)) :=
    fun _ m w => hMu ▸ hLaw m w
  have hh := G.exists_centeredPhysical_metricTrap hη hηb P.base_eq hMounted
    (fun u => by cases u; exact P.fluid_thin hGen)
    (fun u => by cases u; exact H.centeredFirstGeneration P hGen)
    hK hM hτ hτK (fun u => by cases u; exact hShape) (encode 0 0) (fun _ => root)
  have hRes := hh (fun u => by cases u; exact hCover' ()) (fun u => by cases u; exact hLaw' ()) ()
  let property (ν : Measure (Ambient 3)) :=
    ∃ metric : AddressMetricCoding (root : Measure (ℕ → I)) ν,
      (∀ m w, metric.cell m w = G.wordAperture () (initialReturnAperture b) (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (G.ratio ()))
  change property μ
  exact hMu.symm ▸ (show property (G.centeredRootMeasure ()) from hRes)

end Coverage

end

end ABG5.HighSeedReference
