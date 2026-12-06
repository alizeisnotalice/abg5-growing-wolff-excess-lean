module

public import ABG5.G26PolyhedralEdges
public import ABG5.G26AffinePrototype
public import ABG5.LiteralCenteredAttenuationFlatOmissions
public import ABG5.LiteralCenteredAttenuationReference
public import ABG5.CenteredAttenuationPrefix

/-! The literal centered attenuation of a finite-affine G26 cap. -/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic Metric MeasureTheory Filter Set
open scoped Topology NNReal

variable {k : ℕ}

local notation "Amp" => Icc (0 : ℝ) 1
local notation "baseDim" => (k+2)

local notation "midpoint" => centeredAttenuationMidpoint baseDim
local notation "worldShift" => horizontalTranslate midpoint
local notation "centerRoot" => frameCylinder (centeredAttenuationRootBox baseDim)
local notation "worldRoot" => frameCylinder (initialRootBox baseDim)
local notation "fullAmplitude" => (⟨1, by simp⟩ : Amp)

/-- The actual harmonic law of a marked aperture at an interior pole. -/
def FinitePoleApertureRate (U : Set (Space k)) (p : Space k)
    (W : Set (Space k)) (δ : ℝ≥0) : Prop :=
  let μ := harmonicApertureMeasure U p W
  harmonicMeasure U p W ≠ 0 ∧
    ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (δ : ℝ))

private theorem centeredPole_upper {p : Space k} (hp : p ∈ upperHalfSpace baseDim) :
    (worldShift).symm p ∈ upperHalfSpace baseDim := by
  have h := horizontalTranslate_height midpoint ((worldShift).symm p)
  rw [(worldShift).apply_symm_apply] at h
  change 0 < ((worldShift).symm p) (Fin.last baseDim)
  rw [← h]
  exact hp

private theorem centeredApertureRate_of_world
    {U : Set (Space k)} (hU : IsOpen U) (p : Space k) (δ : ℝ≥0)
    (hRate : FinitePoleApertureRate (worldShift '' U) p worldRoot δ) :
    FinitePoleApertureRate U ((worldShift).symm p) centerRoot δ := by
  let e := exitSimilarity (-(planeEmbed midpoint)) (r := 1) zero_lt_one
    (LinearIsometryEquiv.refl ℝ (Space k))
  have he : e = (worldShift).symm := by
    apply Homeomorph.ext
    intro x
    apply (worldShift).injective
    rw [(worldShift).apply_symm_apply, horizontalTranslate_apply]
    dsimp only [e]
    rw [exitSimilarity_apply, one_smul, LinearIsometryEquiv.coe_refl, id_eq]
    abel
  have hDomain : e '' (worldShift '' U) = U := by
    rw [he, image_image]
    simp only [(worldShift).symm_apply_apply, image_id']
  have hRoot : e '' worldRoot = centerRoot := by
    rw [← horizontalTranslate_centeredAttenuationRootCylinder baseDim, he, image_image]
    simp only [(worldShift).symm_apply_apply, image_id']
  have hOpen := (worldShift).isOpenMap U hU
  have hMeas := (isOpen_frameCylinder (initialRootBox baseDim)).measurableSet
  have hMass :
      harmonicMeasure (e '' (worldShift '' U)) (e p) (e '' worldRoot) ≠ 0 := by
    exact (harmonicMeasure_similarity_apply_image (-(planeEmbed midpoint)) zero_lt_one
      (LinearIsometryEquiv.refl ℝ (Space k)) hOpen hMeas p).trans_ne hRate.1
  have hDim := harmonicAperture_exact_dimension_similarity hOpen hMeas p
    (-(planeEmbed midpoint)) zero_lt_one (LinearIsometryEquiv.refl ℝ (Space k)) hRate.2
  have hMoved : FinitePoleApertureRate (e '' (worldShift '' U)) (e p) (e '' worldRoot) δ :=
    ⟨hMass,hDim⟩
  rw [hDomain,hRoot,he] at hMoved
  exact hMoved

/-- The physical root and encoder used in the score proof, on the
same actual motion and full-width aperture. -/
structure G26LiteralRootData (k : ℕ) {I : Type} [MeasurableSpace I]
    (motion : ResetMotion (k+3) Amp I) (b : ℝ) where
  law : Amp → ProbabilityMeasure (ℕ → I)
  physical : PhysicalRootMotion (k+2) law
  encoder : Amp → Space k → ℕ → I
  domain_eq : ∀ x, physical.domain x = motion.centeredWorldDomain x
  patch_eq : ∀ x, physical.rootPatch x = frameCylinder (initialRootBox (k+2))
  aperture_eq : ∀ x m (w : Fin m → I),
    physical.cylinder x m w = motion.centeredWorldAperture x (b/2) (List.ofFn w)
  encoder_law : ∀ x, MeasurePreserving (encoder x) (motion.centeredWorldRootMeasure x)
    (law x : Measure (ℕ → I))
  cylinder_law : ∀ x m (w : Fin m → I), (law x : Measure (ℕ → I)) (addressCylinder w) =
    motion.centeredWorldRootMeasure x (motion.centeredWorldBoundaryCell x b (List.ofFn w))
  first_active : ∀ x, ∀ᵐ z ∂motion.centeredWorldRootMeasure x,
    0 < motion.ratio x (encoder x z 0) ∧
      z ∈ motion.centeredWorldAperture x b [encoder x z 0]
  coverage : ∀ x m, ∀ᵐ z ∂motion.centeredWorldRootMeasure x,
    ∃ w : Fin m → I, z ∈ motion.centeredWorldBoundaryCell x (b/2) (List.ofFn w)

/-- Keep the exact centered motion supporting the world attenuation
reference. The sweep, finite-pole laws, and world domains all use this motion. -/
structure G26LiteralReferenceData (k : ℕ) (η : ℝ) (cap : Set (Space k)) (p : Space k) where
  Label : Type
  label_countable : Countable Label
  motion : ResetMotion (k+3) Amp Label
  label_measurable : MeasurableSpace Label
  label_measurable_singleton : @MeasurableSingletonClass Label label_measurable
  aperture_width : ℝ
  root_data : @G26LiteralRootData k Label label_measurable motion aperture_width
  mounted : motion.Mounted
  base_eq : motion.base = upperHalfSpace (k+2)
  prototype_eq : motion.prototype = cap
  thin_positive : 0 < η
  thin_lt_aperture : 2*η < aperture_width
  phase_constants : ℝ × ℝ × ℝ
  phase : ∀ x : Amp, OutwardPhaseModels (k+2) phase_constants.1 phase_constants.2.1
    phase_constants.2.2 (motion.fluid x)
  lower_thin : ∀ x : Amp, motion.fluid x \ upperHalfSpace (k+2) ⊆ closedThinPyramid 0 1 η
  first_generation : ∀ x : Amp, motion.CenteredFirstGeneration x aperture_width η
  root_side_count : ∃ H : ℝ, ∀ x : Amp, ∀ u > 0,
    (({i | u ≤ motion.ratio x i}.ncard : ℝ)) ≤ H * u ^ (-((k+2 : ℕ) : ℝ))
  root_side_tail : ∃ D β : ℝ, 0 < D ∧ 0 < β ∧ ∀ (x : Amp) u, 0 < u →
    (root_data.law x : Measure (ℕ → Label)).real {w | motion.ratio x (w 0) ≤ u} ≤ D*u^β
  sweep_constant : ℝ
  sweep_constant_ge : 3 ≤ sweep_constant
  sweep : SweepPredecessorGeometry motion fullAmplitude sweep_constant η
  full_compact_lower : IsCompact (closure (motion.fluid fullAmplitude \ upperHalfSpace (k+2)))
  full_preconnected : IsPreconnected (motion.fluid fullAmplitude)
  full_frontier_cover : frontier (motion.fluid fullAmplitude) ⊆
    frameCylinder (centeredAttenuationRootBox (k+2)) ∪ {z | z (Fin.last (k+2)) = 0}
  center_pole_upper : (horizontalTranslate (centeredAttenuationMidpoint (k+2))).symm p ∈ upperHalfSpace (k+2)
  reference : OutwardReference k (Fin.last (k+2))
  world_domain : ∀ x : Amp, reference.domain x.val = motion.centeredWorldDomain x
  zero_domain : reference.domain 0 = upperHalfSpace (k+2)
  pole_eq : ∀ x : ℝ, reference.pole x = p
  exact_rate : ∀ x : Amp, ∃ δ : ℝ≥0,
    FinitePoleApertureRate (motion.fluid x) ((horizontalTranslate (centeredAttenuationMidpoint (k+2))).symm p)
      (frameCylinder (centeredAttenuationRootBox (k+2))) δ ∧
    FinitePoleApertureRate (reference.domain x.val) p (frameCylinder (initialRootBox (k+2))) δ ∧
    wolff (reference.domain x.val) p = max 0 ((δ : ℝ)-(k+2:ℕ))

/-- The exact central alphabet uses the maximal octadic sites of the
supplied charts. -/
abbrev G26TerminalSites {n : ℕ} {Faces : Type} (chart : Faces → TiltedTerminalChart n)
    (A : ℝ) (minLevel : ℕ) :=
  TiltedTerminalSite chart (frameUnitOpenCube n) (IsometryEquiv.refl _) A minLevel

/-- The native chart labels of a fixed cap, identified with the labels
of the measured motion by which its score was constructed. -/
structure G26LiteralChartReferenceData (k : ℕ) (η : ℝ) (cap : Set (Space k)) (p : Space k)
    {Faces : Type} (chart : Faces → TiltedTerminalChart (k+2)) (A b : ℝ) (minLevel : ℕ)
    (K M τ : ℝ) where
  data : G26LiteralReferenceData k η cap p
  label_equiv : AttenuationLabel (k+2) (G26TerminalSites chart A minLevel) ≃ data.Label
  aperture_width_eq : data.aperture_width = b
  phase_constants_eq : data.phase_constants = (K,M,τ)
  amplitude_eq : ∀ x : Amp, data.motion.amplitude x = x.val
  contraction_eq : data.motion.contraction = resetOctadicSide minLevel
  heightBound_le : data.motion.heightBound ≤ (k+4:ℝ)*(1+η)
  flat_inactive_full : ∀ i, data.motion.ratio fullAmplitude (label_equiv (.inl i)) = 0
  terminal_ratio_full : ∀ s : G26TerminalSites chart A minLevel,
    data.motion.ratio fullAmplitude (label_equiv (.inr s)) = resetOctadicSide s.1.2.1
  terminal_world_aperture_full : ∀ s : G26TerminalSites chart A minLevel,
    data.motion.centeredWorldAperture fullAmplitude b [label_equiv (.inr s)] = s.support b
  terminal_world_mark : ∀ s : G26TerminalSites chart A minLevel,
    MarkedResetFace (horizontalTranslate (centeredAttenuationMidpoint (k+2)) ''
      (upperHalfSpace (k+2) ∪ cap))
      (resetOctadicCube s.1.2.1 s.1.2.2) (chart s.1.1).pose s.width A
  terminal_wordMap_full : ∀ (s : G26TerminalSites chart A minLevel) (z : Space k),
    data.motion.wordMap fullAmplitude [label_equiv (.inr s)] z =
      (s.centralCenter - attenuationUnitCenter (k+2)) + s.width • s.centralTurn z

theorem G26LiteralChartReferenceData.full_amplitude_eq
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ) :
    r.data.motion.amplitude fullAmplitude = 1 :=
  r.amplitude_eq fullAmplitude

theorem G26LiteralChartReferenceData.terminal_positive_full
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    0 < r.data.motion.ratio fullAmplitude (r.label_equiv (.inr s)) := by
  rw [r.terminal_ratio_full]
  exact resetOctadicSide_pos _

theorem G26LiteralChartReferenceData.terminal_siteWidth_full
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    r.data.motion.siteWidth fullAmplitude [r.label_equiv (.inr s)] =
      resetOctadicSide s.1.2.1 := by
  rw [ResetMotion.siteWidth_cons, ResetMotion.siteWidth_nil, mul_one, r.terminal_ratio_full]

theorem G26LiteralChartReferenceData.terminal_siteWidth_le_contraction
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    r.data.motion.siteWidth fullAmplitude [r.label_equiv (.inr s)] ≤ r.data.motion.contraction := by
  rw [r.terminal_siteWidth_full, r.contraction_eq]
  exact s.side_le_cutoff

/-- The native label lies in the positive-width subtype at full amplitude. -/
def G26LiteralChartReferenceData.terminal_activeLabel_full
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) : r.data.motion.ActiveSite fullAmplitude :=
  ⟨r.label_equiv (.inr s), r.terminal_positive_full s⟩

theorem G26LiteralChartReferenceData.terminal_centered_aperture_full
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    r.data.motion.wordAperture fullAmplitude (resetDoublePyramid (sweepUnitBase (k+2)) b)
      [r.label_equiv (.inr s)] = (worldShift).symm '' s.support b := by
  rw [← r.terminal_world_aperture_full s, ResetMotion.centeredWorldAperture, image_image]
  simp only [(worldShift).symm_apply_apply, image_id']

theorem G26LiteralChartReferenceData.phase
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ) (x : Amp) :
    OutwardPhaseModels (k+2) K M τ (r.data.motion.fluid x) := by
  simpa only [r.phase_constants_eq] using r.data.phase x

theorem G26LiteralReferenceData.full_frontier_carrier
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (r : G26LiteralReferenceData k η cap p) {b : ℝ} (hb : η < b) :
    ((dropLast ⁻¹' sweepUnitBase (k+2)) ∩ frontier (r.motion.fluid fullAmplitude)) ⊆
      rootDoublePyramid 0 1 b :=
  sweep_frontier_over_unitBase_in_root (r.motion.open_fluid _) (r.sweep.upper_base.trans
    (r.motion.base_subset_fluid _)) r.thin_positive.le hb r.sweep.depth

theorem G26LiteralReferenceData.full_lower_subset_root
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (r : G26LiteralReferenceData k η cap p) {b : ℝ} (hb : η < b) :
    r.motion.fluid fullAmplitude \ upperHalfSpace (k+2) ⊆ rootDoublePyramid 0 1 b := by
  rw [← centered_resetDoublePyramid_eq_rootDoublePyramid (r.thin_positive.trans hb)]
  intro z hz
  have hBase := sweep_nonpositive_mem_unitBase (r.motion.open_fluid _) r.sweep.depth hz.1
    (le_of_not_gt hz.2)
  have hWall : 0 < resetWall (sweepUnitBase (k+2)) z :=
    ((isOpen_centered_unit_base _).isClosed_compl.notMem_iff_infDist_pos
      sweepUnitBase_compl_nonempty).mp (by simpa using hBase)
  exact (centered_closedThinPyramid_height_le_resetWall r.thin_positive.le (r.lower_thin _ hz)).trans_lt
    (mul_lt_mul_of_pos_right hb hWall)

private theorem g26CapWorldShift_apply (z : Space k) :
    worldShift z = IsometryEquiv.addLeft (attenuationUnitCenter baseDim) z := by
  rw [horizontalTranslate_centeredAttenuation_apply]
  rfl

private theorem g26CapWorldShift_phase (F : Set (Space k)) (B : ℝ) :
    (worldShift '' (upperHalfSpace baseDim ∪ g26CenteredCap F B)) =
      upperHalfSpace baseDim ∪ g26WorldCap F B := by
  rw [show (worldShift : Space k → Space k) =
    IsometryEquiv.addLeft (attenuationUnitCenter baseDim) from funext g26CapWorldShift_apply]
  exact g26WorldCap_phase_eq F B

/-- This pose keeps the original chart coordinates and moves their images to the centered root. -/
def g26CenterTerminalPose (pose : Space k ≃ᵢ Space k) : Space k ≃ᵢ Space k :=
  pose.trans (IsometryEquiv.addLeft (attenuationUnitCenter baseDim)).symm

theorem G26LiteralChartReferenceData.terminal_centered_mark
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    MarkedResetFace (upperHalfSpace (k+2) ∪ cap) (resetOctadicCube s.1.2.1 s.1.2.2)
      (g26CenterTerminalPose (chart s.1.1).pose) s.width A := by
  let e := IsometryEquiv.addLeft (attenuationUnitCenter baseDim)
  let pose := (chart s.1.1).pose
  have mark := r.terminal_world_mark s
  rw [show (worldShift : Space k → Space k) = e from funext g26CapWorldShift_apply] at mark
  refine ⟨mark.scale_pos,mark.wall_le,?_⟩
  intro u hu x hx hx₀
  have hBall : e x ∈ ball (pose (resetFrameFoot u)) (A*s.width) := by
    rw [mem_ball, ← e.apply_symm_apply (pose (resetFrameFoot u)), e.dist_eq]
    exact hx
  have hHeight : resetFrameHeight pose (e x) = 0 := hx₀
  have h := mark.disk u hu (e x) hBall hHeight
  change e.toHomeomorph x ∈ frontier (e.toHomeomorph '' _) at h
  rwa [← e.toHomeomorph.image_frontier, e.toHomeomorph.injective.mem_set_image] at h

theorem G26LiteralChartReferenceData.terminal_centered_aperture_eq_marked
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    {Faces : Type} {chart : Faces → TiltedTerminalChart (k+2)} {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p chart A b minLevel K M τ)
    (s : G26TerminalSites chart A minLevel) :
    r.data.motion.wordAperture fullAmplitude (rootDoublePyramid 0 1 b) [r.label_equiv (.inr s)] =
      (g26CenterTerminalPose (chart s.1.1).pose) ''
        resetDoublePyramid (resetOctadicCube s.1.2.1 s.1.2.2) b := by
  have hb : 0 < b := by
    have h := r.data.thin_lt_aperture
    rw [r.aperture_width_eq] at h
    linarith [r.data.thin_positive]
  rw [← centered_resetDoublePyramid_eq_rootDoublePyramid hb, r.terminal_centered_aperture_full,
    TiltedTerminalSite.support, image_image]
  have hInv (z : Space k) : (worldShift).symm z =
      (IsometryEquiv.addLeft (attenuationUnitCenter baseDim)).symm z := by
    apply (worldShift).injective
    rw [(worldShift).apply_symm_apply, g26CapWorldShift_apply, IsometryEquiv.apply_symm_apply]
  simp only [hInv]
  rfl

theorem G26LiteralReferenceData.base_affine {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (data : G26LiteralReferenceData k η cap p) : FiniteAffineSet data.motion.base := by
  rw [data.base_eq]
  exact FiniteAffineSet.upper _

theorem G26LiteralReferenceData.prototype_affine {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (data : G26LiteralReferenceData k η cap p) (hCap : FiniteAffineSet cap) :
    FiniteAffineSet data.motion.prototype := data.prototype_eq.symm ▸ hCap

theorem G26LiteralReferenceData.centered_score {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (data : G26LiteralReferenceData k η cap p) (x : Amp) :
    data.reference.score x.val = wolff (data.motion.fluid x) ((worldShift).symm p) := by
  rw [OutwardReference.score, data.world_domain, data.pole_eq]
  change wolff (worldShift '' data.motion.fluid x) p = _
  simpa only [(worldShift).apply_symm_apply] using
    wolff_horizontalTranslate midpoint (data.motion.open_fluid x) ((worldShift).symm p)

theorem G26LiteralReferenceData.full_centered_rate_of_positive_score
    {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (data : G26LiteralReferenceData k η cap p) (hPos : 0 < data.reference.score 1) :
    ∃ δ : ℝ≥0, (k+2:ℕ) < (δ : ℝ) ∧
      FinitePoleApertureRate (data.motion.fluid fullAmplitude) ((worldShift).symm p)
        centerRoot δ := by
  obtain ⟨δ,hCentered,_,hWolff⟩ := data.exact_rate fullAmplitude
  rw [OutwardReference.score, data.pole_eq] at hPos
  change wolff (data.reference.domain 1) p = max 0 ((δ : ℝ)-(k+2:ℕ)) at hWolff
  rw [hWolff, lt_max_iff] at hPos
  exact ⟨δ, sub_pos.mp (hPos.resolve_left (lt_irrefl _)), hCentered⟩

/-- Build the literal reference, physical root and encoder from one
supplied marked chart family and its fixed packing. -/
theorem exists_g26_literal_centered_reference_data_of_terminal_geometry
    (F : Set (Space k)) (hF : IsOpen F)
    {B b η A K M τ : ℝ} (hB : 0 < B)
    (hA : 0 < A) (hBη : B < η) (hηb : 2*η < b) (hFit : b ≤ η*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    {Faces : Type} [Fintype Faces] (chart : Faces → TiltedTerminalChart baseDim)
    {Edges : Type*} [Fintype Edges] {L : ℝ} (hL : 0 < L)
    {P : FixedTerminalPrototype baseDim (G26TerminalSites chart A minLevel) Edges L}
    (packing : FixedTerminalFacePacking P Faces)
    (hPsupport : ∀ s, P.support s = s.support b)
    (hPside : ∀ s, P.side s = s.width)
    (hFaces : ∀ c, (chart c).physicalPatch ⊆ frontier (upperHalfSpace baseDim ∪ g26WorldCap F B))
    (hMount : ∀ s : G26TerminalSites chart A minLevel,
      (fun z => s.centralCenter+s.width • s.centralTurn z) ''
        resetDoublePyramid (terminalUnitBase baseDim) b = s.support b)
    (hInside : ∀ s : G26TerminalSites chart A minLevel,
      s.support b ⊆ resetDoublePyramid (frameUnitOpenCube baseDim) η)
    (hDis : Pairwise fun s t : G26TerminalSites chart A minLevel => Disjoint (s.support b) (t.support b))
    (hFlat : ∀ (s : G26TerminalSites chart A minLevel) z,
      z ∈ resetDoublePyramid (sweepUnitBase baseDim) b →
      (s.centralCenter+s.width • s.centralTurn z ∈ upperHalfSpace baseDim ∪ g26WorldCap F B ↔
        z ∈ upperHalfSpace baseDim))
    {J : Type*} [Countable J] (cut : J → TerminalAffineCut (baseDim+1))
    (hCover :
      (frontier (upperHalfSpace baseDim ∪ g26WorldCap F B) ∩ frameCylinder (initialRootBox baseDim)) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    Nonempty (G26LiteralChartReferenceData k η (g26CenteredCap F B) p chart A b minLevel K M τ) := by
  classical
  have hK₀ : 0 < K := by linarith
  have hη : 0 < η := hB.trans hBη
  have hb : 0 < b := by linarith
  let cap := g26CenteredCap F B
  let world := g26WorldCap F B
  have hOpenCap : IsOpen cap := hF.inter (isOpen_resetDoublePyramid _ _)
  have hOpenWorld : IsOpen world :=
    (IsometryEquiv.addLeft (attenuationUnitCenter baseDim)).toHomeomorph.isOpenMap _ hOpenCap
  have hWorld := g26CenteredCap_eq_translate F B
  have hCapThin : world ⊆ resetDoublePyramid (frameUnitOpenCube baseDim) η :=
    (g26WorldCap_subset F B).trans (resetDoublePyramid_mono_aperture _ hBη.le)
  let Sites := G26TerminalSites chart A minLevel
  let Label := AttenuationLabel baseDim Sites
  let center : Sites → Space k := TiltedTerminalSite.centralCenter
  let turn : Sites → Space k ≃ₗᵢ[ℝ] Space k := TiltedTerminalSite.centralTurn
  let q := resetOctadicSide minLevel
  have hq : q < 1 := by
    unfold q resetOctadicSide
    exact pow_lt_one₀ (by norm_num) (by norm_num) hLevelPos.ne'
  have hSides (s : Sites) : P.side s ∈ Icc 0 q := by
    rw [hPside]
    exact ⟨(resetOctadicSide_pos _).le, s.side_le_cutoff⟩
  let R : ℝ := (k+1+1+2:ℝ)*(1+B)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRad (z : Space k) (hz : z ∈ cap) : ‖z‖ ≤ R := by
    simpa only [R, Nat.cast_add, Nat.cast_one] using g26CenteredCap_norm_bound F hB hz
  obtain ⟨D,hD,hOffset⟩ := exists_bound_attenuationFrameCenteredOffset (d := baseDim)
  let C := terminalRootRadius (k+1) η + 1
  have hC : 0 ≤ C := by dsimp [C, terminalRootRadius]; positivity
  have hZ : (0 : Space k) ∈ resetDoublePyramid (terminalUnitBase baseDim) b := by
    rw [terminalUnitBase_eq_sweepUnitBase]
    apply (sweepUnitPyramid_mem_iff (by omega : 0 < baseDim) hb 0).mpr
    intro i
    simp only [PiLp.zero_apply, abs_zero, sub_zero]
    positivity
  have hCenter (s : Sites) : ‖center s - attenuationUnitCenter baseDim‖ ≤ C := by
    have hz : center s ∈ s.support b := by
      rw [← hMount s]
      exact ⟨0,hZ,by simp [center]⟩
    have hh := root_subset_terminalRootObservation hη (hInside s hz)
    change dist (center s) (attenuationUnitCenter baseDim) < C at hh
    rw [dist_eq_norm] at hh
    exact hh.le
  let _ : TopologicalSpace Label := ⊥
  let _ : DiscreteTopology Label := ⟨rfl⟩
  let labelMeasure : MeasurableSpace Label := borel Label
  let _ : BorelSpace Label := ⟨rfl⟩
  have : Countable Label := inferInstanceAs
    (Countable (AttenuationFlatSite baseDim ⊕ Sites))
  let i₀ : InitialFrameLabel baseDim := ⟨0,fun h => by
    have hi := congrFun h (0 : Fin baseDim)
    norm_num [initialCenterMask] at hi⟩
  let a₀ : Label := .inl ⟨i₀,[],minLevel,0⟩
  have hCentralSite (s : Sites) : (fun z => center s + P.side s • turn s z) ''
      resetDoublePyramid (terminalUnitBase baseDim) b = P.support s := by
    rw [hPside,hPsupport]
    exact hMount s
  have hCentralThin (s : Sites) : P.support s ⊆ resetDoublePyramid (frameUnitOpenCube baseDim) η := by
    rw [hPsupport]
    exact hInside s
  have hCentralDis : Pairwise (fun s s' : Sites => Disjoint (P.support s) (P.support s')) := by
    intro s s' hne
    simpa only [hPsupport] using hDis hne
  have hCentralFlat (s : Sites) (z : Space k) (hz : z ∈ resetDoublePyramid (sweepUnitBase baseDim) b) :
      center s + P.side s • turn s z ∈ upperHalfSpace baseDim ∪ world ↔ z ∈ upperHalfSpace baseDim := by
    rw [hPside]
    exact hFlat s z hz
  let G := centeredAttenuationMotion packing hA minLevel cap hOpenCap center turn
    hR hD.le hC hRad hOffset hCenter hq hSides le_rfl
  have hLayout (x : Amp) : G.CenteredFirstGeneration x b η := by
    obtain ⟨hCapIn,hChild,hSub,hSeparate,hSlices,hChildThin⟩ :=
      centeredAttenuationMotion_firstLevel_geometry packing hA minLevel cap hOpenCap center turn
        hR hD.le hC hRad hOffset hCenter hq hSides le_rfl x hb hη (by linarith) hFit
        world hWorld hCapThin hCentralSite hCentralThin hCentralDis hCentralFlat
    exact ⟨hCapIn,hChild,hSub,hSeparate,hSlices,hChildThin⟩
  obtain ⟨hMounted,hThin,hCompact,hShape,U,hU,hSweep⟩ := centeredAttenuationMotion_uniform_geometry
    packing hA minLevel cap hOpenCap center turn hR hD.le hC hRad hOffset hCenter hq hSides le_rfl
    hη hηb hFit hK hM hτ hτK hResetSmall hSmall hProto world hWorld hCapThin
    hCentralSite hCentralThin hCentralDis hCentralFlat
  have hRoot (x : Amp) : planarEntranceMeasure (G.open_fluid x)
      (G.wordBoundaryCell x (resetDoublePyramid (sweepUnitBase baseDim) b) [] \
        ⋃ i, G.wordBoundaryCell x (resetDoublePyramid (sweepUnitBase baseDim) b) [i]) = 0 := by
    exact centeredAttenuationMotion_root_omission_null
      packing hA minLevel cap hOpenCap center turn hR hD.le hC hRad hOffset hCenter hq hSides le_rfl
      x hη hηb (hLayout x) (hThin x) (hShape x) (by linarith) hM hτ hτK world hOpenWorld hWorld
      hCapThin hCentralSite cut (fun s _ => by rw [hPside]; exact resetOctadicSide_pos _) hCover
  obtain ⟨root,physical,encode,hDomain,hPatch,hAp,hLaw,hMass,hActive,hDepth⟩ :=
    G.exists_centeredWorldPhysicalRootMotion_of_root_omission_null a₀ rfl hMounted hη.le hηb hThin
      hLayout hShape (by linarith) hM hτ hτK hRoot
  have hFirst (x : Amp) : ∀ᵐ z ∂G.centeredWorldRootMeasure x,
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val b (encode x z 0) := by
    filter_upwards [hActive x] with z hz
    have hOn := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpenCap center turn
      hR hD.le hC hRad hOffset hCenter hq hSides le_rfl x _ hz.1
    have hIn := hz.2
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpenCap center turn
      hR hD.le hC hRad hOffset hCenter hq hSides le_rfl x b _ hCentralSite,
      ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val (encode x z 0) from hz.1)] at hIn
    exact ⟨hOn,hIn⟩
  obtain ⟨hRootHeight,hCenterHeight,hPlaced⟩ := centeredAttenuationMotion_worldScoreGeometry
    packing hA minLevel cap hOpenCap center turn hR hD.le hC hRad hOffset hCenter hq hSides le_rfl
    hb hη.le hLayout hThin world hWorld hCapThin hCentralSite hCentralThin
  have hWorldPhase (x : Amp) : OutwardPhaseModels baseDim K M τ (physical.domain x) := by
    rw [hDomain x]
    exact G.centeredWorldDomain_phaseModels x (hShape x)
  have hRootTail := uniform_attenuationClock_root_tail P (show 1 ≤ K by linarith) hM hτ hτK hη.le hA hb hL
    minLevel physical hWorldPhase (fun x => (hDomain x).symm ▸ hRootHeight x)
    (fun x => (hDomain x).symm ▸ hCenterHeight x) (fun x i w _ => (hDomain x).symm ▸ hPlaced x i w)
    encode (fun x => by
      simpa only [ResetMotion.centeredWorldRootMeasure, hDomain x] using hLaw x)
    (fun x => by simpa only [ResetMotion.centeredWorldRootMeasure, hDomain x] using hFirst x)
  have hRootCount := (attenuationClockSide_uniform_count packing hA minLevel).2
  let built := OutwardReference.of_centeredWorld_attenuation packing G hη.le
    (show η < b/2 by linarith) (show b/2 ≤ b by linarith) rfl rfl hMounted hThin hLayout
    (show 1 ≤ K by linarith) hM hτ hτK hShape hCompact a₀ physical hDomain hDepth hMass
    hη.le hA hL minLevel le_rfl (resetOctadicSide_pos _) hq hSides (fun _ _ => rfl)
    (fun x => (hDomain x).symm ▸ hRootHeight x)
    (fun x => (hDomain x).symm ▸ hCenterHeight x)
    (fun x m w _ => (hDomain x).symm ▸ hPlaced x m w) encode hLaw hFirst p hp
  let ref := built.val
  have hRefDomain (x : Amp) : ref.domain x.val = G.centeredWorldDomain x :=
    (built.property.1 x).trans (hDomain x)
  have hZero : ref.domain 0 = upperHalfSpace baseDim :=
    (hRefDomain ⟨0,by simp⟩).trans (G.centeredWorldDomain_zero rfl rfl)
  have hFullCover : frontier (G.fluid fullAmplitude) ⊆
      centerRoot ∪ {z | z (Fin.last baseDim) = 0} :=
    centeredFrontier_subset_root_or_plane
      (fun z hz => G.centered_frontier_thin_from_global_lower hη.le fullAmplitude rfl (hThin _) hz)
  let measured : G26LiteralRootData k G b :=
    ⟨root,physical,encode,hDomain,hPatch,hAp,hLaw,hMass,hActive,hDepth⟩
  let data : G26LiteralReferenceData k η (g26CenteredCap F B) p := by
    refine ⟨Label, inferInstance, G, labelMeasure, inferInstance, b, measured, hMounted, rfl, rfl,
      hη, hηb, (K,M,τ), hShape, hThin, hLayout, ?_, hRootTail, U, hU,
      hSweep fullAmplitude, hCompact fullAmplitude, (hShape fullAmplitude).connected.isPreconnected,
      hFullCover, centeredPole_upper hp, ref, hRefDomain, hZero, built.property.2.1, ?_⟩
    · refine ⟨1 + ∑ f, (packing.extent f)^baseDim, ?_⟩
      intro x u hu
      exact hRootCount x u hu
    intro x
    obtain ⟨δ,hMass',hDim,hWolff⟩ := built.property.2.2 x
    have hWorldRate : FinitePoleApertureRate (G.centeredWorldDomain x) p worldRoot δ := by
      rw [← hDomain x]
      exact ⟨hMass',hDim⟩
    refine ⟨δ,centeredApertureRate_of_world (G.open_fluid x) p δ hWorldRate,?_,?_⟩
    · rw [hRefDomain x]
      exact hWorldRate
    · rw [hRefDomain x, ← hDomain x]
      exact hWolff
  have hRatio (s : Sites) : G.ratio fullAmplitude (.inr s) = resetOctadicSide s.1.2.1 := by
    change 1 * P.side s = _
    rw [one_mul,hPside]
    rfl
  have hHeight : G.heightBound ≤ (k+4:ℝ)*(1+η) := by
    change (k+1+1+2:ℝ)*(1+B) ≤ (k+4:ℝ)*(1+η)
    rw [show (k+1+1+2:ℝ) = k+4 by ring]
    exact mul_le_mul_of_nonneg_left (show 1+B ≤ 1+η by linarith) (by positivity)
  refine ⟨⟨data,Equiv.refl _,rfl,rfl,(fun _ => rfl),rfl,hHeight,?_,hRatio,?_,?_,?_⟩⟩
  · intro i
    have hPos : ¬ 0 < frameCubeSide (initialFrameBox 1 i.1.val) i.2.1 := by
      intro h
      have hw := initialFrameBox_width_nonneg (show (1:ℝ) ∈ Amp from ⟨zero_le_one, le_rfl⟩) i.1.val
      have hPitch := initialFrameBox_positive_iff.mp (h.trans_le (frameCubeSide_le_pitch hw i.2.1))
      obtain ⟨j,hj⟩ : ∃ j, i.1.val j ≠ 1 := by
        by_contra! hall
        exact i.1.property (funext hall)
      simpa [hj, initialFrameOffset] using hPitch j
    change attenuationClockSide P A minLevel 1 (.inl i) = _
    by_cases h : FrameWhitneyMaximal minLevel i.2.2.1 i.2.2.2 A
    · have hZero := le_antisymm (not_lt.mp hPos) (frameCubeSide_nonneg
        (initialFrameBox_width_nonneg (show (1:ℝ) ∈ Amp from ⟨zero_le_one, le_rfl⟩) _) _)
      simp only [attenuationClockSide, ite_eq_left h, attenuationFlatSiteSide, hZero, zero_mul]
    · simp only [attenuationClockSide, ite_eq_right h]
  · intro s
    change G.centeredWorldAperture fullAmplitude b [.inr s] = s.support b
    have hClock : 0 < attenuationClockSide P A minLevel 1 (.inr s : Label) := by
      change 0 < G.ratio fullAmplitude (.inr s)
      rw [hRatio]
      exact resetOctadicSide_pos _
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpenCap center turn
      hR hD.le hC hRad hOffset hCenter hq hSides le_rfl fullAmplitude b (.inr s) hCentralSite,
      ite_eq_left hClock]
    change centralAttenuationPlacement 1 '' P.support s = _
    rw [hPsupport]
    have hOne : (centralAttenuationPlacement 1 : Space k → Space k) = id := by
      funext z
      have h := centralAttenuationPlacement_sub_rootCenter (1:ℝ) z
      rw [one_smul] at h
      simpa only [sub_add_cancel, id_eq] using congrArg (fun y => y + attenuationUnitCenter baseDim) h
    rw [hOne, image_id]
  · intro s
    rw [g26CapWorldShift_phase]
    exact s.markedFace (by omega) hFaces
  · intro s z
    change (1:ℝ) • (center s - attenuationUnitCenter baseDim) +
      (1 * P.side s) • turn s z = _
    rw [one_smul,one_mul,hPside]


/-- A supplied finite native atlas and its certified packing suffice.
The only cuts used for root coding are the supplied central seams and grid walls. -/
theorem exists_g26_literal_centered_reference_data_of_terminal_charts
    (F : Set (Space k)) (hF : IsOpen F)
    {B b η A K M τ : ℝ} (hB : 0 < B)
    (hA : 0 < A) (hBη : B < η) (hηb : 2*η < b)
    (hFit : b ≤ η*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hCentralFit : b ≤ ((η-B)/(1+η))*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    {Faces : Type} [Fintype Faces] (chart : Faces → TiltedTerminalChart baseDim)
    {Edges : Type*} [Fintype Edges] {L : ℝ} (hL : 0 < L)
    {P : FixedTerminalPrototype baseDim (G26TerminalSites chart A minLevel) Edges L}
    (packing : FixedTerminalFacePacking P Faces)
    (hPsupport : ∀ s, P.support s = s.support b)
    (hPside : ∀ s, P.side s = s.width)
    (hSign : ∀ c, (chart c).InsidePositive (upperHalfSpace baseDim ∪ g26WorldCap F B))
    (hChartDisjoint : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    {J : Type*} [Countable J] (seam : J → TerminalAffineCut (baseDim+1))
    (hMark : frontier (upperHalfSpace baseDim ∪ g26WorldCap F B) ∩
      resetDoublePyramid (frameUnitOpenCube baseDim) η ⊆
        (⋃ c, (chart c).physicalPatch) ∪ ⋃ j, (seam j).points)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    Nonempty (G26LiteralChartReferenceData k η (g26CenteredCap F B) p chart A b minLevel K M τ) := by
  have hη := hB.trans hBη
  have hb : 0 < b := by linarith
  obtain ⟨hMount,hInside,hDis,hFlat⟩ :=
    g26WorldCap_signedTerminalGeometry (chart := chart) (minLevel := minLevel) F
      hA hB.le (by linarith) hb hη.le hBη hCentralFit hDisk hProto hSign hChartDisjoint
  let cut := tiltedTerminalCutAt chart seam
  have hCover :
      (frontier (upperHalfSpace baseDim ∪ g26WorldCap F B) ∩ frameCylinder (initialRootBox baseDim)) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points := by
    apply frozenCentralCyl_omission_of_aperture hBη
      (fun z hz => frontier_g26WorldCap_thin F hB.le (g26WorldCap_phase hProto).isOpen hz)
    have hGrid := TiltedTerminalSite.frozen_uncovered_subset_cuts (minLevel := minLevel)
      seam (by omega : 0 < baseDim) hA hb hMark
    change _ ⊆ ⋃ j, (tiltedTerminalCutAt chart seam j).points
    rw [← tiltedTerminalCuts_eq_iUnion]
    simpa only [hPsupport] using hGrid
  exact exists_g26_literal_centered_reference_data_of_terminal_geometry F hF hB hA hBη hηb hFit
    hK hM hτ hτK hResetSmall hSmall hProto hLevelPos chart hL packing hPsupport hPside
    (fun c => (hSign c).frontier) hMount
    hInside hDis hFlat cut hCover p hp


/-- Build an actual exact-rate reference from a fixed G26 cap by the
signed facet packing and the genuine a.e. outer-frame omission theorem. -/
theorem exists_g26_literal_centered_reference_data
    (F : Set (Space k)) (hF : IsOpen F)
    {B b η A K M τ : ℝ} (hB : 0 < B)
    (hA : 0 < A) (hBη : B < η) (hηb : 2*η < b)
    (hFit : b ≤ η*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hCentralFit : b ≤ ((η-B)/(1+η))*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffine : FiniteAffineSet (upperHalfSpace baseDim ∪ g26WorldCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    Nonempty (G26LiteralReferenceData k η (g26CenteredCap F B) p) := by
  have hK₀ : 0 < K := by linarith
  have hb : 0 < b := by linarith [hB.trans hBη]
  obtain ⟨m,tests,chart,hSign,_,hMount,hInside,hDis,hFlat,hCuts,
    L,hL,P,hPsupport,hPside,⟨packing⟩⟩ :=
    exists_g26WorldCap_fixedTerminalPacking F minLevel hA hB.le hK₀ hb hBη hCentralFit hDisk hProto hAffine
  let cut := tiltedTerminalCutAt chart (terminalSeam tests)
  have hCover :
      (frontier (upperHalfSpace baseDim ∪ g26WorldCap F B) ∩ frameCylinder (initialRootBox baseDim)) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points := by
    apply frozenCentralCyl_omission_of_aperture hBη
      (fun z hz => frontier_g26WorldCap_thin F hB.le (g26WorldCap_phase hProto).isOpen hz)
    change _ ⊆ ⋃ j, (tiltedTerminalCutAt chart (terminalSeam tests) j).points
    rw [← tiltedTerminalCuts_eq_iUnion]
    simpa only [hPsupport] using hCuts
  obtain ⟨r⟩ := exists_g26_literal_centered_reference_data_of_terminal_geometry F hF hB hA hBη hηb
    hFit hK hM hτ hτK hResetSmall hSmall hProto hLevelPos chart hL packing hPsupport hPside
    (fun c => (hSign c).frontier) hMount
    hInside hDis hFlat cut hCover p hp
  exact ⟨r.data⟩


/-- The exact centered cap remains affine under the world translation. -/
theorem g26WorldPhase_affine_of_centeredCap {F : Set (Space k)} {B : ℝ}
    (hCap : FiniteAffineSet (g26CenteredCap F B)) :
    FiniteAffineSet (upperHalfSpace baseDim ∪ g26WorldCap F B) := by
  have h := hCap.similarity_image (attenuationUnitCenter baseDim) (r := 1) zero_lt_one
    (LinearIsometryEquiv.refl ℝ (Space k))
  refine (FiniteAffineSet.upper _).union ?_
  change FiniteAffineSet ((fun z => attenuationUnitCenter baseDim + (1:ℝ) • z) '' _) at h
  change FiniteAffineSet ((fun z : Space k => attenuationUnitCenter baseDim + z) '' g26CenteredCap F B)
  simpa only [one_smul] using h

/-- For an actual affine G26 cap the retained motion has an affine prototype. -/
theorem exists_g26_literal_centered_reference_data_of_affine_cap
    (F : Set (Space k)) (hF : IsOpen F)
    {B b η A K M τ : ℝ} (hB : 0 < B)
    (hA : 0 < A) (hBη : B < η) (hηb : 2*η < b)
    (hFit : b ≤ η*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hCentralFit : b ≤ ((η-B)/(1+η))*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffineCap : FiniteAffineSet (g26CenteredCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    ∃ data : G26LiteralReferenceData k η (g26CenteredCap F B) p,
      FiniteAffineSet data.motion.prototype := by
  obtain ⟨data⟩ := exists_g26_literal_centered_reference_data F hF hB
    hA hBη hηb hFit hDisk hCentralFit hK hM hτ hτK hResetSmall hSmall hProto
    (g26WorldPhase_affine_of_centeredCap hAffineCap) hLevelPos p hp
  exact ⟨data, data.prototype_affine hAffineCap⟩


/-- The world-reference projection of the construction retains its original statement. -/
theorem exists_g26_literal_centered_reference
    (F : Set (Space k)) (hF : IsOpen F)
    {B b η A K M τ : ℝ} (hB : 0 < B)
    (hA : 0 < A) (hBη : B < η) (hηb : 2*η < b)
    (hFit : b ≤ η*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hCentralFit : b ≤ ((η-B)/(1+η))*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffine : FiniteAffineSet (upperHalfSpace baseDim ∪ g26WorldCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    ∃ ref : OutwardReference k (Fin.last baseDim),
      ref.domain 0 = upperHalfSpace baseDim ∧ (∀ x : ℝ, ref.pole x = p) ∧
      ∀ x : Amp, ∃ δ : ℝ≥0,
        let U := ref.domain x.val
        let W := frameCylinder (initialRootBox baseDim)
        let μ := harmonicApertureMeasure U p W
        harmonicMeasure U p W ≠ 0 ∧
          (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (δ : ℝ))) ∧
          wolff U p = max 0 ((δ : ℝ)-(baseDim : ℕ)) := by
  obtain ⟨data⟩ := exists_g26_literal_centered_reference_data F hF hB
    hA hBη hηb hFit hDisk hCentralFit hK hM hτ hτK hResetSmall hSmall hProto hAffine hLevelPos p hp
  refine ⟨data.reference,data.zero_domain,data.pole_eq,?_⟩
  intro x
  obtain ⟨δ,_,hWorld,hScore⟩ := data.exact_rate x
  exact ⟨δ,hWorld.1,hWorld.2,hScore⟩


/-- An explicit sufficient cap thickness with the canonical comparison
constants. The slack allows the full root aperture to have width one. -/
theorem exists_g26_literal_centered_reference_data_of_small_cap
    (F : Set (Space k)) (hF : IsOpen F)
    {B K : ℝ} (hB : 0 < B) (hK : 3 ≤ K)
    (hBsmall : B ≤ (1/(16*K^2))/(64*((K+3)*(32*K))))
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffine : FiniteAffineSet (upperHalfSpace baseDim ∪ g26WorldCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    Nonempty (G26LiteralReferenceData k (2*B) (g26CenteredCap F B) p) := by
  let M := (K+3)*(32*K)
  let τ := 1/(16*K^2)
  let η := 2*B
  have hK₀ : 0 < K := by linarith
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := by
    apply (div_le_one (show 0 < (16:ℝ)*K^2 by positivity)).mpr
    have hSq : 1 ≤ K^2 := one_le_pow₀ (by linarith)
    nlinarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hBη : B < η := by dsimp [η]; linarith
  have hBudget : 32*M*η ≤ τ := by
    have h : B*(64*M) ≤ τ := (le_div_iff₀ (show 0 < 64*M by positivity)).mp hBsmall
    dsimp [η]
    calc 32*M*(2*B) = B*(64*M) := by ring
    _ ≤ τ := h
  have h32 : 32*η ≤ τ := by
    calc
      32*η ≤ 32*M*η := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 32)) hη.le
      _ ≤ τ := hBudget
  have hη₁ : η ≤ 1/32 := by linarith [h32.trans hτ₁]
  have hDen : 0 < 1-η := by linarith
  let A := max (1/η) (max ((1+η)/(η-B)) ((1+2*K)*2))
  have hA : 0 < A := (div_pos zero_lt_one hη).trans_le (le_max_left _ _)
  have hFit : 1 ≤ η*A := by
    have h := (div_le_iff₀ hη).mp (show 1/η ≤ A from le_max_left _ _)
    simpa only [mul_comm A η] using h
  have hCentralFit : 1 ≤ ((η-B)/(1+η))*A := by
    have h1 : (1+η)/(η-B) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 1+η ≤ A*(η-B) := (div_le_iff₀ (sub_pos.mpr hBη)).mp h1
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < 1+η by positivity)).mpr
    simpa only [one_mul,mul_comm] using h2
  have hDisk : (1+2*K)*(2*1) ≤ A := by
    rw [mul_one]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hResetSmall : 2*(4*η*(1+1)/(1-η)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_one hDen).mpr
    linarith
  have hSmall : (4*η*(1+1)/(1-η))*(2*M) ≤ τ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).mpr
    have hHalf : τ/2 ≤ τ*(1-η) := by
      have h := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-η by linarith) hτ.le
      simpa [div_eq_mul_inv] using h
    nlinarith [hBudget]
  exact exists_g26_literal_centered_reference_data (F := F) (hF := hF)
    (B := B) (b := 1) (η := η) (A := A) (K := K) (M := M) (τ := τ)
    hB hA hBη (by linarith) hFit hDisk hCentralFit hK le_rfl hτ.le le_rfl
    hResetSmall hSmall hProto hAffine hLevelPos p hp


theorem g26_small_cap_sweep_width_le {B K : ℝ} (hK : 3 ≤ K)
    (hBsmall : B ≤ (1/(16*K^2))/(64*((K+3)*(32*K)))) :
    2*B ≤ 1/8 := by
  let M := (K+3)*(32*K)
  let τ := 1/(16*K^2)
  have hK₀ : 0 < K := by linarith
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hτ₁ : τ ≤ 1 := by
    apply (div_le_one (show 0 < (16:ℝ)*K^2 by positivity)).mpr
    have hSq : 1 ≤ K^2 := one_le_pow₀ (by linarith)
    nlinarith
  have hThreshold : τ/(64*M) ≤ 1/16 := by
    apply (div_le_iff₀ (show 0 < 64*M by positivity)).mpr
    linarith
  linarith [hBsmall.trans hThreshold]

/-- At the canonical comparison constants, one small affine cap
produces the actual predecessor motion with its finite affine prototype. -/
theorem exists_g26_literal_centered_reference_data_of_small_affine_cap
    (F : Set (Space k)) (hF : IsOpen F)
    {B K : ℝ} (hB : 0 < B) (hK : 3 ≤ K)
    (hBsmall : B ≤ (1/(16*K^2))/(64*((K+3)*(32*K))))
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffineCap : FiniteAffineSet (g26CenteredCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    ∃ data : G26LiteralReferenceData k (2*B) (g26CenteredCap F B) p,
      FiniteAffineSet data.motion.prototype := by
  obtain ⟨data⟩ := exists_g26_literal_centered_reference_data_of_small_cap F hF hB hK hBsmall
    hProto (g26WorldPhase_affine_of_centeredCap hAffineCap) hLevelPos p hp
  exact ⟨data,data.prototype_affine hAffineCap⟩


/-- World-reference projection with the canonical small-cap constants. -/
theorem exists_g26_literal_centered_reference_of_small_cap
    (F : Set (Space k)) (hF : IsOpen F)
    {B K : ℝ} (hB : 0 < B) (hK : 3 ≤ K)
    (hBsmall : B ≤ (1/(16*K^2))/(64*((K+3)*(32*K))))
    (hProto : UniformPhaseModel (upperHalfSpace baseDim ∪ g26CenteredCap F B) K)
    (hAffine : FiniteAffineSet (upperHalfSpace baseDim ∪ g26WorldCap F B))
    {minLevel : ℕ} (hLevelPos : 0 < minLevel)
    (p : Space k) (hp : p ∈ upperHalfSpace baseDim) :
    ∃ ref : OutwardReference k (Fin.last baseDim),
      ref.domain 0 = upperHalfSpace baseDim ∧ (∀ x : ℝ, ref.pole x = p) ∧
      ∀ x : Amp, ∃ δ : ℝ≥0,
        let U := ref.domain x.val
        let W := frameCylinder (initialRootBox baseDim)
        let μ := harmonicApertureMeasure U p W
        harmonicMeasure U p W ≠ 0 ∧
          (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (δ : ℝ))) ∧
          wolff U p = max 0 ((δ : ℝ)-(baseDim : ℕ)) := by
  obtain ⟨data⟩ := exists_g26_literal_centered_reference_data_of_small_cap F hF hB hK hBsmall
    hProto hAffine hLevelPos p hp
  refine ⟨data.reference,data.zero_domain,data.pole_eq,?_⟩
  intro x
  obtain ⟨δ,_,hWorld,hScore⟩ := data.exact_rate x
  exact ⟨δ,hWorld.1,hWorld.2,hScore⟩

end

end ABG5
