module

public import ABG5.G26ActualSuccessor
public import ABG5.G26AdjustedActivePatch

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open NormalWitness
open scoped Topology

noncomputable section

local notation "Amp" => Icc (0 : ℝ) 1

namespace G26LiteralReferenceData

variable {k : ℕ} {η : ℝ} {cap : Set (Space k)} {p : Space k}
    (r : G26LiteralReferenceData k η cap p)

/-- The actual world encoder covers every centered word level for every
amplitude. The stored half-width aperture lies inside the full one. -/
theorem centered_coverage_all_amplitudes (x : Amp) (j : ℕ) :
    ∀ᵐ z ∂r.motion.centeredRootMeasure x, ∃ w : Fin j → r.Label,
      z ∈ r.motion.wordBoundaryCell x
        (resetDoublePyramid (sweepUnitBase (k+2)) r.aperture_width) (List.ofFn w) := by
  let : MeasurableSpace r.Label := r.label_measurable
  let T := horizontalTranslate (centeredAttenuationMidpoint (k+2))
  have hCov := r.root_data.coverage x j
  rw [← r.motion.centeredRootMeasure_map_midpoint] at hCov
  have hPull := T.measurableEmbedding.ae_map_iff.mp hCov
  filter_upwards [hPull] with z hz
  obtain ⟨w, hw⟩ := hz
  rw [← r.motion.image_centeredWordBoundaryCell] at hw
  have hHalf := T.injective.mem_set_image.mp hw
  have hb : 0 < r.aperture_width := by
    linarith [r.thin_positive,r.thin_lt_aperture]
  refine ⟨w,hHalf.1,?_⟩
  have hSub := resetDoublePyramid_mono_aperture (sweepUnitBase (k+2))
    (show r.aperture_width/2 ≤ r.aperture_width by linarith)
  have hIn := hHalf.2
  by_cases h : 0 < r.motion.siteWidth x (List.ofFn w)
  · rw [ResetMotion.wordAperture,ite_eq_left h] at hIn ⊢
    exact image_mono hSub hIn
  · rw [ResetMotion.wordAperture,ite_eq_right h] at hIn
    exact hIn.elim

/-- The physical positive-radius return measure has the actual nested
frontier cells at every amplitude. -/
theorem exists_centered_return_cells (x : Amp) :
    ∃ C : NestedAddressCells r.Label (Space k)
        (normalizeOn (planarEntranceMeasure (r.motion.open_fluid x))
          (doublePyramidRoot (r.motion.fluid x) 0 1 r.aperture_width)),
      ∀ j (w : Fin j → r.Label),
        C.cell j w = r.motion.wordBoundaryCell x
          (resetDoublePyramid (sweepUnitBase (k+2)) r.aperture_width) (List.ofFn w) := by
  have hb : 0 < r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  have hηb : η < r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  let G := r.motion
  let W := resetDoublePyramid (sweepUnitBase (k+2)) r.aperture_width
  have hCover := r.centered_coverage_all_amplitudes x
  have hNorm := G.centeredRootMeasure_eq_return x r.thin_positive.le hηb r.base_eq
    (r.lower_thin x) (r.phase x)
  rw [hNorm] at hCover
  obtain ⟨D,hD,hDiam⟩ := centeredAperture_bounded (n := k+1) hb
  have hOpen : IsOpen W := isOpen_resetDoublePyramid _ _
  refine ⟨G.nestedWordBoundaryCells x hOpen hD hDiam
    ((r.first_generation x).wordMap_subset G) ((r.first_generation x).wordMap_disjoint G)
    hCover,fun _ _ ↦ rfl⟩

end G26LiteralReferenceData

variable {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
  {old : G26LiteralReferenceData k η₀ cap₀ p₀} {hOldThin : η₀ ≤ 1/8}

namespace G26SuccessorNativeRequest

variable (R : G26SuccessorNativeRequest old hOldThin)
variable (N : G26RecordedNativeFamily k R.frozen (g26OctadicPitch R.q) (R.w/4)
  R.B R.η R.A R.K R.M R.τ R.q)

/-- At every sufficiently large cutoff, every positive attenuation of the
actual recorded native successor excludes every nonzero local translation
on an open patch meeting its centered active root. -/
theorem eventually_native_centered_no_local_translation :
    ∃ m₀, ∀ m ≥ m₀, ∀ (x : Amp), 0 < x.val →
      ∀ U : Set (Space (k+1)), IsOpen U →
      (doublePyramidRoot ((N.native m).data.motion.fluid x) 0 1 1 ∩ U).Nonempty →
      ∀ v : Space (k+1),
        LocallyTranslates (frontier ((N.native m).data.motion.fluid x)) U v → v = 0 := by
  let l := g26OctadicPitch R.q
  let c := R.w/4
  let H : ℝ := (8/7)*((k+5:ℝ)*(1+R.η))
  let G (m : ℕ) := (N.native m).data.motion
  have hη : 0 < R.η := R.B_pos.trans R.B_lt_eta
  have hH : 0 < H := by dsimp [H]; positivity
  have hl : 0 < l := resetOctadicSide_pos R.q
  have hlc : l ≤ c := R.witness_pitch_lt_collar.le
  have hc : c ≤ 1/4 := by dsimp [c]; linarith [R.w_lt_half]
  have hFit : l < 1*c := by simpa only [one_mul] using R.witness_pitch_lt_collar
  have hCap m : upperHalfSpace (k+3) ∪ g26CenteredCap ((R.frozen m).withG26Witness l c) R.B =
      (R.frozen m).withG26Witness l c := (R.witnessed_geometry m).2.1
  have hBound m : (G m).heightBound/(1-(G m).contraction) ≤ H := by
    let s := resetOctadicSide (R.q+m)
    have hs : s ≤ 1/8 := by
      change (8:ℝ)⁻¹^(R.q+m) ≤ 1/8
      have hqm : 1 ≤ R.q+m := by have := R.q_pos; omega
      calc
        _ ≤ (8:ℝ)⁻¹^(1:ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hqm
        _ = _ := by norm_num
    have hHeight : (G m).heightBound ≤ (k+5:ℝ)*(1+R.η) := by
      have h := (N.native m).heightBound_le
      convert h using 1
      push_cast
      ring
    rw [show (G m).contraction = s from (N.native m).contraction_eq]
    have hs₀ : 0 < 1-s := by linarith
    apply (div_le_iff₀ hs₀).mpr
    apply hHeight.trans
    have hp : 0 ≤ (k+5:ℝ)*(1+R.η) := by positivity
    have hh : 0 ≤ ((k+5:ℝ)*(1+R.η))*(1/8-s) := mul_nonneg hp (sub_nonneg.mpr hs)
    dsimp only [H]
    nlinarith only [hh]
  have hWidth m x i : (G m).ratio x i ≤ resetOctadicSide (R.q+m) :=
    ((G m).ratio_bounds x i).2.trans_eq (N.native m).contraction_eq
  have hLayout m x : (G m).CenteredFirstGeneration x 1 R.η := by
    simpa only [(N.native m).aperture_width_eq] using (N.native m).data.first_generation x
  obtain ⟨m₀,hBands⟩ := eventually_g26_adjusted_root_and_word_slabs hl hlc hc
    (by norm_num : (0:ℝ) < 1) hFit hH R.q (0 : Fin (k+3)) R.frozen
    R.witness_separated hCap G (fun m ↦ (N.native m).data.base_eq)
    (fun m ↦ (N.native m).data.prototype_eq) (fun m ↦ (N.native m).amplitude_eq)
    (fun m ↦ (N.native m).data.mounted) hBound hWidth hLayout
  refine ⟨m₀,?_⟩
  intro m hm x hx U hU hMeet v hv
  obtain ⟨h₁,h₂,_,hWords⟩ := hBands m hm x hx
  let r := N.native m
  let CellsAt (b : ℝ) := ∃ cells : NestedAddressCells r.data.Label (Space (k+1))
      (normalizeOn (planarEntranceMeasure (r.data.motion.open_fluid x))
        (doublePyramidRoot (r.data.motion.fluid x) 0 1 b)),
      ∀ j (w : Fin j → r.data.Label),
        cells.cell j w = r.data.motion.wordBoundaryCell x
          (resetDoublePyramid (sweepUnitBase (k+3)) b) (List.ofFn w)
  have hcAt : CellsAt r.data.aperture_width := r.data.exists_centered_return_cells x
  have hOne : CellsAt 1 := r.aperture_width_eq ▸ hcAt
  obtain ⟨cells',hCells'⟩ := hOne
  have hK : 1 ≤ R.K := by linarith [R.K_ge_three]
  have hM : (R.K+3)*(32*R.K) ≤ R.M := R.M_eq.ge
  have hτ : 0 ≤ R.τ := by rw [R.τ_eq]; positivity
  have hShape : OutwardPhaseModels (k+3) R.K R.M R.τ (r.data.motion.fluid x) := by
    simpa only [r.phase_constants_eq] using r.data.phase x
  exact no_local_translation_on_g26_adjusted_active_patch (r.data.motion) x
    (c := c) hl hx (by norm_num) hK hM hτ R.τ_eq.le hShape cells' hCells'
    0 h₁ h₂ hWords hU hMeet hv

/-- The full native root cell is the entire frontier in the literal
unit observation cylinder of the world reference. -/
theorem native_world_rootCell_eq_reference (m : ℕ) (x : Amp) :
    (N.native m).data.motion.centeredWorldBoundaryCell x 1 [] =
      frontier ((N.native m).data.reference.domain x.val) ∩ frameCylinder (initialRootBox (k+3)) := by
  let r := (N.native m).data
  let G := r.motion
  let T := horizontalTranslate (centeredAttenuationMidpoint (k+3))
  let W := resetDoublePyramid (sweepUnitBase (k+3)) 1
  let P := frameCylinder (centeredAttenuationRootBox (k+3))
  have hη : 0 ≤ R.η := (R.B_pos.trans R.B_lt_eta).le
  have hη₁ : R.η < 1 := R.eta_le_eighth.trans_lt (by norm_num)
  have hIn : frontier (G.fluid x) ∩ P ⊆ W :=
    centeredFrontier_inter_root_subset_aperture hη₁
      (fun _ hz ↦ G.centered_frontier_thin_from_global_lower hη x r.base_eq (r.lower_thin x) hz)
  have he : frontier (G.fluid x) ∩ W = frontier (G.fluid x) ∩ P :=
    subset_antisymm (inter_subset_inter_right _ (centeredAperture_subset_root 1))
      (fun z hz ↦ ⟨hz.1,hIn hz⟩)
  rw [← G.image_centeredWordBoundaryCell,ResetMotion.wordBoundaryCell,ResetMotion.wordAperture_nil]
  change T '' (frontier (G.fluid x) ∩ W) =
    frontier (r.reference.domain x.val) ∩ frameCylinder (initialRootBox (k+3))
  rw [he,image_inter T.injective,T.image_frontier,
    horizontalTranslate_centeredAttenuationRootCylinder,r.world_domain x]
  rfl

/-- The no-translation conclusion for the actual world reference. The
active root in this statement is the native physical root cell. -/
theorem eventually_native_world_no_local_translation :
    ∃ m₀, ∀ m ≥ m₀, ∀ (x : Amp), 0 < x.val →
      ∀ U : Set (Space (k+1)), IsOpen U →
      ((frontier ((N.native m).data.reference.domain x.val) ∩
        frameCylinder (initialRootBox (k+3))) ∩ U).Nonempty →
      ∀ v : Space (k+1),
        LocallyTranslates (frontier ((N.native m).data.reference.domain x.val)) U v → v = 0 := by
  obtain ⟨m₀,hCenter⟩ := R.eventually_native_centered_no_local_translation N
  refine ⟨m₀,?_⟩
  intro m hm x hx U hU hMeet v hv
  let r := (N.native m).data
  let G := r.motion
  let T := horizontalTranslate (centeredAttenuationMidpoint (k+3))
  let P := T ⁻¹' U
  have hP : IsOpen P := hU.preimage T.continuous
  have hEq : G.wordBoundaryCell x (resetDoublePyramid (sweepUnitBase (k+3)) 1) [] =
      doublePyramidRoot (G.fluid x) 0 1 1 := by
    rw [ResetMotion.wordBoundaryCell,ResetMotion.wordAperture_nil,
      centered_resetDoublePyramid_eq_rootDoublePyramid (n := k+2) zero_lt_one]
    rfl
  have hMeet' : (doublePyramidRoot (G.fluid x) 0 1 1 ∩ P).Nonempty := by
    rw [← R.native_world_rootCell_eq_reference N m x] at hMeet
    obtain ⟨z,hz,hzU⟩ := hMeet
    rw [← G.image_centeredWordBoundaryCell] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hEq ▸ hy,hzU⟩
  have hv' : LocallyTranslates (frontier (G.fluid x)) P v := by
    rw [r.world_domain x,ResetMotion.centeredWorldDomain,← T.image_frontier] at hv
    intro z hz
    obtain ⟨a,ha,hSteps⟩ := hv (T z) ⟨mem_image_of_mem T hz.1,hz.2⟩
    refine ⟨a,ha,fun t ht ↦ ?_⟩
    apply T.injective.mem_set_image.mp
    have hT : T (z+t • v) = T z+t • v := by
      simp only [T,horizontalTranslate_apply,add_assoc]
    rw [hT]
    exact hSteps t ht
  exact hCenter m hm x hx P hP hMeet' v hv'

#print axioms G26LiteralReferenceData.centered_coverage_all_amplitudes
#print axioms G26LiteralReferenceData.exists_centered_return_cells
#print axioms eventually_native_centered_no_local_translation
#print axioms native_world_rootCell_eq_reference
#print axioms eventually_native_world_no_local_translation

end G26SuccessorNativeRequest

end
end ABG5
