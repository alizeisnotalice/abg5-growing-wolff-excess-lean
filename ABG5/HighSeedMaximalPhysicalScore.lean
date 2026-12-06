module

public import ABG5.HighSeedIndexedNativeRecords
public import ABG5.HighSeedTunableCap
public import ABG5.HighSeedTunableRepeatedScore
public import ABG5.G26AffineRecursiveGeometry
public import ABG5.G26PolyhedralAtlas
public import ABG5.CenteredAttenuationWordWall
public import ABG5.HighSeedRepeatedWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The repeated seed whose panels are maximal signed flat germs in
the root aperture. The boundary of a panel inside that aperture lies
on the genuinely nonflat part of the frozen frontier. -/
structure InitialMaximalRepeat (F : Set (Ambient 3)) (A b η K M τ : ℝ) (level : ℕ) where
  count : ℕ
  test : Fin count → TerminalAffineTest 3
  panels : Type
  panels_finite : Finite panels
  chart : panels → TiltedTerminalChart 2
  chart_bound : ∀ i, Bornology.IsBounded (chart i).patch
  chart_disjoint : Pairwise (fun i j => Disjoint (chart i).physicalPatch (chart j).physicalPatch)
  chart_signed : ∀ i, (chart i).InsidePositive F
  chart_patch : ∀ i, (chart i).physicalPatch ⊆ frontier F ∩ initialRootAperture
  chart_cover : frontier F ∩ initialRootAperture ⊆
    (⋃ c, (chart c).physicalPatch) ∪ ⋃ j, (terminalSeam test j).points
  chart_nonflat : ∀ i v, v ∈ frontier (chart i).patch →
    (chart i).pose (resetFrameBasePoint v) ∈ initialRootAperture →
    ¬ HasFlatGerm F ((chart i).pose (resetFrameBasePoint v))
  frozen_affine : FiniteAffineSet F
  frozen_model : UniformPhaseModel F K
  frozen_thin : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η
  motion : ResetMotion 3 Unit (TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level)
  amplitude : motion.amplitude () = 1
  literal : ∀ s, motion.siteWidth () [s] = s.width ∧ motion.placedWordPose () [s] = s.centeredPose
  layout : InitialMarkedRepeat F motion b η (resetOctadicSide level)
  marked : InitialMarkedHierarchy motion b η
  phase : OutwardPhaseModels 2 K M τ (motion.fluid ())
  mounted : motion.Mounted
  capWidth : ℝ
  capWidth_pos : 0 < capWidth
  capWidth_lt : capWidth < η
  prototype_eq : motion.prototype = initialTunableCap F capWidth
  frozen_eq : upperHalfSpace 2 ∪ initialTunableCap F capWidth = F
  level_pos : 0 < level
  clearance_pos : 0 < A
  fit : b ≤ ((η-capWidth)/(1+η))*A
  disk : (1+2*K)*(2*b) ≤ A
  phase_M : (K+3)*(32*K) ≤ M
  phase_τ_pos : 0 ≤ τ
  phase_τ_bound : τ ≤ 1/(16*K^2)
  reset_small : 2*(4*η*(1+b)/(b-η)) ≤ 1
  phase_small : (4*η*(1+b)/(b-η))*(2*M) ≤ τ
  sweep : ∃ U ≥ (3:ℝ), SweepPredecessorGeometry motion () U η

theorem InitialMaximalRepeat.affine_prototype {F : Set (Ambient 3)} {A b η K M τ : ℝ}
    {level : ℕ} (H : InitialMaximalRepeat F A b η K M τ level) : FiniteAffineSet H.motion.prototype := by
  rw [H.prototype_eq]
  exact affine_initialTunableCap H.frozen_affine H.capWidth_pos

theorem InitialMaximalRepeat.compact_prototype {F : Set (Ambient 3)} {A b η K M τ : ℝ}
    {level : ℕ} (H : InitialMaximalRepeat F A b η K M τ level) :
    IsCompact (closure H.motion.prototype) := by
  rw [H.prototype_eq]
  exact isCompact_closure_initialTunableCap F H.capWidth_pos

/-- A native recorded tail gives the finite-pole aperture rate for the
same physical root law as the score. -/
theorem initialIndexed_finitePole_rate_of_records {I : ℕ → Type*}
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    {F : ℕ → Set (Ambient 3)} {A b η K M τ : ℝ} {level : ℕ → ℕ}
    (H : ∀ m, InitialMaximalRepeat (F m) A b η K M τ (level m))
    {L C a : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a)
    (hη : 0 ≤ η) (hηR : η < 1/4) (hK : 1 ≤ K)
    (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (S : OctadicIndexedSweptCoding (n := 1) I
      (fun m => planarEntranceMeasure ((H m).motion.open_fluid ())) initialRootAperture L C a b)
    (T : InitialIndexedRepeatTerminalRecords (fun m => (H m).motion.open_fluid ()) S)
    (m : ℕ) (p : Ambient 3) (hp : p ∈ upperHalfSpace 2) :
    ∃ δ : ℝ≥0, let U := (H m).motion.fluid ()
      let μ := harmonicApertureMeasure U p initialRootAperture
      harmonicMeasure U p initialRootAperture ≠ 0 ∧
      (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (δ : ℝ))) ∧
      wolff U p = max 0 ((δ : ℝ)-2) := by
  let U j := (H j).motion.fluid ()
  let hU j := (H j).motion.open_fluid ()
  let μ := normalizeOn (planarEntranceMeasure (hU m)) initialRootAperture
  have hFloor j := (H j).layout.fluid_floor hη (H j).frozen_thin
  have hL₀ := zero_lt_one.trans hL
  obtain ⟨q,_,hq,_,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass hK hM hτ hτK hη hηR
    0 (by norm_num : (0:ℝ) < 1)
  have hBound := hMass (hU m) (H m).phase (hFloor m)
  have hPos : 0 < planarEntranceMeasure (hU m) initialRootAperture :=
    (show 0 < (q : ENNReal) by exact_mod_cast hq).trans_le hBound.1
  have hFinite : planarEntranceMeasure (hU m) initialRootAperture < ∞ := hBound.2.1.trans_lt ENNReal.coe_lt_top
  let _ : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ hPos hFinite
  obtain ⟨A',ρ,hA',hρ₀,hρ,hAge⟩ := T.age_decay hL₀ hK hM hτ hτK hη hηR
    (fun j => (H j).phase) hFloor
  have hLog := (stationary_addressLogContraction_le_of_octadic_root_tail
    (S.root m : Measure (ℕ → I m)) (S.stationary m : Measure (ℕ → I m))
    (S.age m) (S.side m) m hL hC.le ha hA'.le hρ₀ hρ (S.stationary_power m) (S.side_eq m) (hAge m)).1
  obtain ⟨he,hχ,hDim⟩ := ae_localDimension_of_stationary_addressPowerComparison
    (S.root m : Measure (ℕ → I m)) (S.stationary m : Measure (ℕ → I m)) μ (S.metric m)
    (S.shift_invariant m) hC ha (S.stationary_power m) (inv_pos.mpr hL₀) (inv_lt_one_of_one_lt₀ hL)
    (.of_forall fun x => octadic_terminal_side_bounds (S.age m) (S.side m) m hL₀ (S.side_eq m) (x 0))
    (S.finite_entropy m) hLog (S.trap m)
  have hClass := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous
    (hU m) (H m).layout.fluid_upper (hFloor m) hp
  have hPmass : harmonicMeasure (U m) p initialRootAperture ≠ 0 :=
    fun h => hPos.ne' (hClass.2 h)
  have hAC : harmonicApertureMeasure (U m) p initialRootAperture ≪ μ := by
    unfold harmonicApertureMeasure μ normalizeOn
    exact ((hClass.1.restrict initialRootAperture).smul_left _).smul_right
      (ENNReal.inv_ne_zero.mpr hFinite.ne)
  let _ : IsFiniteMeasure (harmonicMeasure (U m) p) := harmonicMeasure_finite (U m) p
  have hPfin : harmonicMeasure (U m) p initialRootAperture < ∞ := measure_lt_top _ _
  let _ : IsProbabilityMeasure (harmonicApertureMeasure (U m) p initialRootAperture) :=
    normalizeOn_isProbabilityMeasure (harmonicMeasure (U m) p) initialRootAperture hPmass.bot_lt hPfin
  let δ : ℝ≥0 := ⟨_, div_nonneg he hχ.le⟩
  have hRate := ae_tendsto_localDimensionQuotient_of_absolutelyContinuous hAC hDim
  refine ⟨δ,hPmass,hRate,?_⟩
  exact outward_wolff_eq_capped_aperture_rate (k := 0) (Fin.last 2) (hU m)
    (H m).phase.connected.isPreconnected (H m).layout.fluid_upper
    ((H m).layout.fluid_compact_perturbation hη (H m).frozen_thin) ((H m).layout.fluid_upper hp)
    (isOpen_rootDoublePyramid _ _ _).measurableSet ((H m).layout.frontier_carrier hη hηR (H m).frozen_thin)
    hPmass δ.property hRate

/-- A finite-affine frozen root determines the physical repeated seed
with its maximal planar panels. -/
theorem exists_initialMaximalRepeat {F : Set (Ambient 3)}
    {A b η₀ η K M τ : ℝ} {level : ℕ} (hLevel : 0 < level)
    (hA : 0 < A) (hη₀ : 0 < η₀) (hη : 0 < η)
    (hηb : 2*η < b) (hThinStrict : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2)) (hReset : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ) (hAffine : FiniteAffineSet F)
    (hF : UniformPhaseModel F K) (hEq : upperHalfSpace 2 ∪ initialTunableCap F η₀ = F)
    (hThin : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η₀) :
    Nonempty (InitialMaximalRepeat F A b η K M τ level) := by
  have hEx := hasExteriorCorkscrews_of_twoSidedPhaseBalls
    (one_div_pos.mpr (zero_lt_one.trans_le hK)) hF.corkscrews
  obtain ⟨m,T,hT⟩ := hAffine.exists_terminalSignRealization
  obtain ⟨P,hFin,chart,hBound,hPatch,hDis,hCover,hSide,hNF⟩ :=
    exists_maximalFlatGermAtlas (by decide : 0 < 2) hT hF.isOpen hEx
      (isOpen_rootDoublePyramid (0 : Ambient 3) 1 (1/4))
      (Metric.isBounded_ball.subset initialRootAperture_bounded)
  let _ : Finite P := hFin
  have hUp : upperHalfSpace 2 ⊆ F := hEq ▸ subset_union_left
  have hFront := root_frontier_thin_of_lower_part hF.isOpen hUp hη₀.le hThin
  have hHeight i x (hx : x ∈ (chart i).physicalPatch) :
      |x (Fin.last 2)| ≤ η₀*resetWall (sweepUnitBase 2) x :=
    centered_closedThinPyramid_height_le_resetWall hη₀.le (hFront (hPatch i hx))
  have hWide (x : Ambient 3) (hx : x ∈ closedThinPyramid 0 1 η₀) :
      x ∈ closedThinPyramid 0 1 η := by
    intro i
    exact ⟨(hx i).1,(hx i).2.trans (mul_le_mul_of_nonneg_right hThinStrict.le (hx i).1)⟩
  obtain ⟨G,hAmp,hLiteral,⟨L⟩,⟨H⟩,hPhase,hMount,hProto,hSweep⟩ :=
    exists_mountedInitialRepeat_from_signedAtlas chart hLevel hA hη hηb hThinStrict hFit hDisk
      hK hM hτ hτK hReset hSmall hF hEq (isOpen_initialTunableCap hF.isOpen η₀)
      (inter_subset_right.trans (resetDoublePyramid_mono_aperture _ (by linarith)))
      (hThin.trans hWide) hBound (fun i _ hx => (hPatch i hx).1) hHeight hDis hSide
  exact ⟨{ count := m
           test := T
           panels := P
           panels_finite := hFin
           chart := chart
           chart_bound := hBound
           chart_disjoint := hDis
           chart_signed := hSide
           chart_patch := hPatch
           chart_cover := hCover
           chart_nonflat := hNF
           frozen_affine := hAffine
           frozen_model := hF
           frozen_thin := hThin.trans hWide
           motion := G
           amplitude := hAmp
           literal := hLiteral
           layout := L
           marked := H
           phase := hPhase
           mounted := hMount
           capWidth := η₀
           capWidth_pos := hη₀
           capWidth_lt := hThinStrict
           prototype_eq := hProto
           frozen_eq := hEq
           level_pos := hLevel
           clearance_pos := hA
           fit := hFit
           disk := hDisk
           phase_M := hM
           phase_τ_pos := hτ
           phase_τ_bound := hτK
           reset_small := hReset
           phase_small := hSmall
           sweep := hSweep }⟩

/-- The tuned seed satisfies the explicit score gate once the physical
indexed address law is provided. The native terminal records are
constructed from the maximal flat panels of the same repeated seed. -/
theorem exists_initialTunableMaximal_indexed_score_budget {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (HS : HighSiteEstimates B) :
    ∃ K M τ A b η η₀ : ℝ,
      3 ≤ K ∧ (K+3)*(32*K) ≤ M ∧ 0 ≤ τ ∧ τ ≤ 1/(16*K^2) ∧ 0 < A ∧ b = 1/10 ∧
      0 < η₀ ∧ η₀ < η ∧ 2*η < b ∧
      ∀ {C a : ℝ}, 0 < C → 0 < a → ∃ gain w u r : ℝ, 21667200125/1907769991315986 < gain ∧
      0 < w ∧ w < 1/2 ∧ 0 < u ∧ u ≤ 1/2 ∧ 0 < r ∧ r ≤ (w/2)/16 ∧
      ∀ {l : ℝ} (hl : 0 < l), l < w/2 → l/10 < η₀*(w/2) →
        ∀ (σ : InitialCell l (w/2) → Equiv.Perm (Fin 2))
          (flip : InitialCell l (w/2) → Fin 2 → Bool),
        ∀ q : ℕ, 0 < q →
        let F := initialArray B hl (tunableCollarWitness (w/2) r) σ flip
        ∃ H : ∀ m, InitialMaximalRepeat (F m) A b η K M τ (q+m),
          ∀ (pole : ℕ → Ambient 3), (∀ m, pole m ∈ upperHalfSpace 2) →
          ∀ {I : ℕ → Type*} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
            [∀ m, MeasurableSingletonClass (I m)],
          ∀ (S : OctadicIndexedSweptCoding (n := 1) I
            (fun m => planarEntranceMeasure ((H m).motion.open_fluid ()))
            initialRootAperture ((8 : ℝ)^q) C a b)
            (site : ∀ m, I m → TiltedTerminalSite (H m).chart (sweepUnitBase 2)
              (IsometryEquiv.refl _) A (q+m)),
            (∀ m i, (site m i).1.2.1 = q+m+S.age m i) →
            (∀ m i, (site m i).width = S.side m i) →
            (∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) b = (site m i).support b) →
            ∀ {ζ : ℝ}, 0 < ζ →
            ∀ᶠ m in atTop,
              let U := (H m).motion.fluid ()
              let μ := harmonicApertureMeasure U (pole m) initialRootAperture
              gain < wolff U (pole m) ∧
              (∃ δ : ℝ≥0, 2+gain < (δ : ℝ) ∧
                harmonicMeasure U (pole m) initialRootAperture ≠ 0 ∧
                (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (δ : ℝ))) ∧
                wolff U (pole m) = max 0 ((δ : ℝ)-2)) ∧
              (∀ (i : Option (Fin 2)) (x : Ambient 3),
                x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r/2) →
                x + planeEmbed (collarCenter (w/2)) ∈ frontier U →
                NormalWitness.panelLinear (1/16) i (x - NormalWitness.panelCenter (1/16) r 0 i) ∈ Icc (-ζ) 0) := by
  obtain ⟨K',hK',hFrozen⟩ := exists_initialArray_tunableCollarWitness_phase B
  have hK₀ : 1 ≤ 80*K'^2 := by nlinarith [mul_nonneg (show 0 ≤ K'-8 by linarith) (show 0 ≤ K'+8 by linarith)]
  obtain ⟨U,hU,hModel⟩ := uniformPhaseModel_of_outward_models 2 hK₀
    (le_refl ((80*K'^2+3)*(32*(80*K'^2)))) (le_refl (0:ℝ)) (by positivity)
  let K := max 3 U
  have hK : 3 ≤ K := le_max_left _ _
  let b : ℝ := 1/10
  have hb : 0 < b := by norm_num [b]
  obtain ⟨M,τ,η,η₀,A,hM,hτ,hη₀,hThinStrict,hηb,hA,hReset,hSmall,hFit,hDisk,_⟩ :=
    exists_g26_reset_geometry_parameters hK hb
  have hη := hη₀.trans hThinStrict
  have hηRoot : η < 1/4 := by
    change 2*η < (1:ℝ)/10 at hηb
    linarith only [hηb]
  have hK₁ : 1 ≤ K := by linarith
  have hτ₀ : 0 ≤ τ := by rw [hτ]; positivity
  refine ⟨K,M,τ,A,b,η,η₀,hK,hM.ge,hτ₀,hτ.le,hA,rfl,hη₀,hThinStrict,hηb,?_⟩
  intro C a hC ha
  obtain ⟨gain,w,u,r,hGain,hw,hw₁,hu,hu₁,hr,hrc,hRadius,hScore⟩ :=
    exists_initialTunableRepeated_indexed_score_budget B HS hη₀ hThinStrict.le hηRoot hb.le hC ha
  refine ⟨gain,w,u,r,hGain,hw,hw₁,hu,hu₁,hr,hrc,?_⟩
  intro l hl hlw hPitch σ flip q hq F
  have hc : 0 < w/2 := half_pos hw
  have hc₁ : w/2 ≤ 1/4 := by linarith
  have hPhase m := hFrozen hl hc hc₁ hr hrc σ flip m
  have hOpen m : IsOpen (F m) :=
    isOpen_initialArray B hl (tunableCollarWitness_uniform (w/2) r).isOpen σ flip m
  have hThin m : F m \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η₀ :=
    initialArray_tunableCollarWitness_thin_root B hl hc hc₁ hr hrc hη₀.le hRadius hPitch σ flip m
  have hLower m := (hThin m).trans (unitResetDoublePyramid_subset_closedThin hη₀)
  have hFamily (m : ℕ) : Nonempty (InitialMaximalRepeat (F m) A b η K M τ (q+m)) := by
    have hEq := initialTunableCap_union_upper (hPhase m).upper (hThin m) le_rfl
    exact exists_initialMaximalRepeat (Nat.add_pos_left hq m) hA hη₀ hη hηb hThinStrict
      hFit hDisk hK₁ hM.ge hτ₀ hτ.le hReset hSmall (affine_initialArray_tunableCollarWitness B hl σ flip m)
      ((hModel (hOpen m) (hPhase m)).mono_constant (zero_lt_one.trans_le hU) (le_max_right _ _))
      hEq (hLower m)
  let H m := Classical.choice (hFamily m)
  have hL : (1:ℝ) < (8:ℝ)^q := one_lt_pow₀ (by norm_num) hq.ne'
  have hWidth m : resetOctadicSide (q+m) = ((8:ℝ)^q)⁻¹*resetOctadicSide m := by
    simp only [resetOctadicSide,pow_add,inv_pow]
  refine ⟨H,?_⟩
  intro pole hPole I _ _ _ S site hDep hWidthSite hPlaced ζ hζ
  have hMarked m i : ((H m).chart i).physicalPatch ⊆ frontier (F m) ∩ closedThinPyramid 0 1 η := by
    intro x hx
    have hRoot := (H m).chart_patch i hx
    have ht := root_frontier_thin_of_lower_part (hOpen m) (hPhase m).upper hη₀.le (hLower m) hRoot
    exact ⟨hRoot.1,fun k => ⟨(ht k).1,(ht k).2.trans
      (mul_le_mul_of_nonneg_right hThinStrict.le (ht k).1)⟩⟩
  have hB : resetDoublePyramid (sweepUnitBase 2) b ⊆ initialRootAperture := by
    change resetDoublePyramid (sweepUnitBase 2) b ⊆ rootDoublePyramid (0 : Ambient 3) 1 (1/4)
    rw [← initialResetDoublePyramid_eq_rootDoublePyramid (by norm_num : (0:ℝ) < 1/4)]
    intro x hx
    exact hx.trans_le (mul_le_mul_of_nonneg_right (by norm_num [b]) infDist_nonneg)
  have hRooted m i : (site m i).support b ⊆ initialRootAperture := by
    let G := (H m).motion
    let s := site m i
    have hSupp : G.placedWord () (H m).marked.ratio_pos [s] ''
        resetDoublePyramid (sweepUnitBase 2) b = s.support b := by
      rw [G.placedWord_unitSupport_eq,((H m).literal s).1,((H m).literal s).2]
      exact resetOctadicCentered_pyramid_image _ _ _ _
    rw [← hSupp]
    exact ((H m).marked.first_inside s).trans hB
  obtain ⟨T⟩ := exists_initialArray_indexedTerminalRecords B hl (by linarith) hc hc₁ hr hrc
    (zero_lt_one.trans hL) hA hb hη.le hηRoot (affine_tunableCollarWitness (w/2) r)
    σ flip S site hMarked (fun m => (H m).chart_nonflat) hDep hWidthSite hPlaced hRooted
  have hLayout m : InitialMarkedRepeat (F m) (H m).motion b η (((8:ℝ)^q)⁻¹*resetOctadicSide m) :=
    hWidth m ▸ (H m).layout
  have hScore' := hScore hl hlw hPitch hL σ flip (fun m => (H m).motion)
    hLayout hK₁ hM.ge hτ₀ hτ.le (fun m => (H m).phase) pole hPole S T
  have hWitness := eventually_initialTunableRepeat_witness_frontier B hl hc hc₁ hr hrc
    (zero_lt_one.trans hL) hb.le σ flip (fun m => (H m).motion) hLayout hζ
  filter_upwards [hScore',hWitness] with m hm hwm
  obtain ⟨δ,hμ,hDim,hDimScore⟩ :=
    initialIndexed_finitePole_rate_of_records H hL hC ha hη.le hηRoot hK₁
      hM.ge hτ₀ hτ.le S T m (pole m) (hPole m)
  have hGain₀ : 0 < gain := (by norm_num : (0:ℝ) < 21667200125/1907769991315986).trans hGain
  have hδ : 2+gain < (δ : ℝ) := by
    rw [hDimScore,lt_max_iff] at hm
    linarith only [hm.resolve_left hGain₀.not_gt]
  change gain < wolff ((H m).motion.fluid ()) (pole m) ∧ _ ∧ _
  exact ⟨hm,⟨δ,hδ,hμ,hDim,hDimScore⟩,hwm⟩

end
end ABG5.HighSeedReference
