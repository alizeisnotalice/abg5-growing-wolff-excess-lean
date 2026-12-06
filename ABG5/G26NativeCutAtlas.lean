module

public import ABG5.G26ActualSuccessor
public import ABG5.G26TerminalMass

/-! Finite physical cut records, combined scale by scale in the successor root. -/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

local notation "full" => (⟨1, by simp⟩ : Icc (0:ℝ) 1)

/-- Physical recording balls at level `e` have radii proportional to the
octadic side at that level. Bounded multiplicity is uniform in both depths. -/
structure G26NativeCutAtlas (k : ℕ) (pitch : ℝ) where
  Index : ℕ → ℕ → Type
  finite : ∀ m e, Fintype (Index m e)
  center : ∀ m e, Index m e → Space (k+1)
  cut : ∀ m e, Index m e → TerminalAffineCut (k+1+3)
  centerBound : ℝ
  norm_center_le : ∀ m e i, ‖center m e i‖ ≤ centerBound
  overlap : ∀ R : ℝ, 0 < R → ∃ Q : ℕ, ∀ m e x,
    ({i : Index m e | x ∈ ball (center m e i) (2*(R*terminalBlockSide pitch e))} :
      Set (Index m e)).ncard ≤ Q

namespace G26NativeCutAtlas

variable {k : ℕ} {pitch : ℝ}

/-- Combine two physical record families on the same scale. -/
def join (U V : G26NativeCutAtlas k pitch) : G26NativeCutAtlas k pitch where
  Index m e := U.Index m e ⊕ V.Index m e
  finite m e := by
    let _ := U.finite m e
    let _ := V.finite m e
    infer_instance
  center m e := Sum.elim (U.center m e) (V.center m e)
  cut m e := Sum.elim (U.cut m e) (V.cut m e)
  centerBound := max U.centerBound V.centerBound
  norm_center_le m e i := by
    cases i with
    | inl a => exact (U.norm_center_le m e a).trans (le_max_left _ _)
    | inr a => exact (V.norm_center_le m e a).trans (le_max_right _ _)
  overlap R hR := by
    obtain ⟨P,hP⟩ := U.overlap R hR
    obtain ⟨Q,hQ⟩ := V.overlap R hR
    refine ⟨P+Q,fun m e x ↦ ?_⟩
    let A : Set (U.Index m e) := {i | x ∈ ball (U.center m e i) (2*(R*terminalBlockSide pitch e))}
    let B : Set (V.Index m e) := {i | x ∈ ball (V.center m e i) (2*(R*terminalBlockSide pitch e))}
    have hset : {i : U.Index m e ⊕ V.Index m e | x ∈
        ball (Sum.elim (U.center m e) (V.center m e) i) (2*(R*terminalBlockSide pitch e))} =
        Sum.inl '' A ∪ Sum.inr '' B := by
      ext i
      cases i <;> simp [A,B]
    rw [hset]
    exact (Set.ncard_union_le _ _).trans (by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact Nat.add_le_add (hP m e x) (hQ m e x))

/-- The finite basal rim of the centered physical root. -/
def rootWall (k : ℕ) (pitch : ℝ) : G26NativeCutAtlas k pitch where
  Index _ _ := Fin (k+3) × Bool
  finite _ _ := inferInstance
  center _ _ _ := 0
  cut _ _ i := ⟨pyramidWallDirection i.1,pyramidWallOrigin 0 1 i.1 i.2,
    pyramidWallDirection_codim i.1⟩
  centerBound := 0
  norm_center_le _ _ _ := by simp
  overlap _ _ := ⟨Nat.card (Fin (k+3) × Bool),fun _ _ _ ↦ Set.ncard_le_card _⟩

end G26NativeCutAtlas

theorem terminalBlockSide_antitone_of_nonneg {l : ℝ} (hl : 0 ≤ l) :
    Antitone (terminalBlockSide l) := by
  intro a b hab
  unfold terminalBlockSide resetOctadicSide
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ ≤ 1) hab) hl

theorem g26OctadicPitch_eq_inv_pow (q : ℕ) :
    g26OctadicPitch q = ((8:ℝ)^q)⁻¹ := by
  simp [g26OctadicPitch,resetOctadicSide,inv_pow]

theorem terminalBlockSide_octadicPitch (q e : ℕ) :
    terminalBlockSide (g26OctadicPitch q) e = resetOctadicSide (q+e) := by
  simp [terminalBlockSide,g26OctadicPitch,resetOctadicSide,pow_add]

variable {k : ℕ} {η : ℝ} {cap : ℕ → Set (Space (k+1))} {p : ℕ → Space (k+1)}
  {Faces : ℕ → Type} {chart : ∀ m, Faces m → TiltedTerminalChart (k+3)}
  {A K M τ : ℝ} {q : ℕ}

local notation "observation" => g26SweptObservation (k+1) 1
local notation "planarRoot" => (rootDoublePyramid (0 : Space (k+1)) 1 1)
local notation "swap" => capVerticalSwap (k+2)

private theorem g26_preimage_observation : swap ⁻¹' observation = planarRoot := by
  ext x
  change swap (swap x) ∈ planarRoot ↔ x ∈ planarRoot
  rw [capVerticalSwap_involutive]

set_option maxHeartbeats 1600000 in
/-- The mass and the coded first aperture refer to the same repeated
physical phase, in centered last-vertical coordinates. -/
theorem G26LiteralChartReferenceData.native_recording_mass_and_first
    (r : ∀ m, G26LiteralChartReferenceData (k+1) η (cap m) (p m) (chart m) A 1 (q+m) K M τ)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 < η) (hη₁ : η < 1) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ m,
      let μ := planarEntranceMeasure (((r m).data.isOpen_sweptPhase).preimage
        (continuous_capVerticalSwap (k+2)))
      μ.real (ball 0 (2*R)) ≤ N * μ.real (swap ⁻¹' observation) ∧
      ∀ᵐ x ∂μ, x ∈ swap ⁻¹' observation →
        let s := (r m).terminalFullEquiv.symm ((r m).data.fullActiveCode x 0)
        x ∈ (g26CenterTerminalPose (chart m s.1.1).pose) ''
          resetDoublePyramid (resetOctadicCube s.1.2.1 s.1.2.2) 1 := by
  let U := fun m ↦ (r m).data.sweptPhase
  let hU := fun m ↦ (r m).data.isOpen_sweptPhase
  let t := (η+1)/2
  have ht : 0 < t := by dsimp [t]; linarith
  have hηt : η < t := by dsimp [t]; linarith
  have ht₁ : t < 1 := by dsimp [t]; linarith
  have hShape (m : ℕ) : OutwardPhaseModels (k+3) K M τ (swap ⁻¹' U m) := by
    rw [show swap ⁻¹' U m = (r m).data.motion.fluid full from (r m).data.sweptPhase_preimage_swap]
    exact (r m).phase full
  have hThin (m : ℕ) : swap ⁻¹' U m \ upperHalfSpace (k+3) ⊆
      resetDoublePyramid (sweepUnitBase (k+3)) t := by
    rw [show swap ⁻¹' U m = (r m).data.motion.fluid full from (r m).data.sweptPhase_preimage_swap,
      centered_resetDoublePyramid_eq_rootDoublePyramid ht]
    exact (r m).data.full_lower_subset_root hηt
  obtain ⟨N,hN,hMass⟩ := exists_actual_g26_recording_mass_bound hU hK hM hτ hτK ht ht₁ hR hShape hThin
  refine ⟨N,hN,fun m ↦ ?_⟩
  let d := (r m).data
  let μ := planarEntranceMeasure ((hU m).preimage (continuous_capVerticalSwap (k+2)))
  obtain ⟨hPos,hFin,hRatio⟩ := hMass m
  have hEqμ : μ = planarEntranceMeasure (d.motion.open_fluid full) := by
    let f (D : {D : Set (Space (k+1)) // IsOpen D}) := planarEntranceMeasure D.2
    change f ⟨swap ⁻¹' d.sweptPhase,(hU m).preimage (continuous_capVerticalSwap (k+2))⟩ =
      f ⟨d.motion.fluid full,d.motion.open_fluid full⟩
    rw [show (⟨swap ⁻¹' d.sweptPhase, _⟩ : {D : Set (Space (k+1)) // IsOpen D}) =
      ⟨d.motion.fluid full,d.motion.open_fluid full⟩ from Subtype.ext d.sweptPhase_preimage_swap]
  have hEqB : capPlanarEntranceMeasure (hU m) observation = μ planarRoot := by
    change μ.map swap observation = μ planarRoot
    calc
      _ = μ (swap ⁻¹' observation) := Measure.map_apply (continuous_capVerticalSwap _).measurable
        (((isOpen_rootDoublePyramid (0 : Space (k+1)) 1 1).preimage
          (continuous_capVerticalSwap _)).measurableSet)
      _ = _ := congrArg μ g26_preimage_observation
  have hMuFin : μ planarRoot ≠ ∞ := (hEqB ▸ hFin).ne
  have hFirst := d.fullActiveCode_first
  rw [d.fullActiveRootMeasure_eq_pyramid hη₁ ((r m).phase full), ← hEqμ, normalizeOn,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hMuFin)] at hFirst
  have hI := (ae_restrict_iff' ((isOpen_rootDoublePyramid (0 : Space (k+1)) 1 1).measurableSet)).mp hFirst
  refine ⟨hRatio,?_⟩
  rw [g26_preimage_observation]
  filter_upwards [hI] with x hx xP
  let i := d.fullActiveCode x 0
  have hAp : d.aperture_width = 1 := (r m).aperture_width_eq
  have hxA : x ∈ d.fullActiveMotion.wordAperture () (resetDoublePyramid (sweepUnitBase (k+3)) 1) [i] := by
    simpa only [hAp] using hx xP
  have hxSw := mem_image_of_mem (g26SweptCoordinateSwap (k+1)) hxA
  rw [← (r m).sweptSite_aperture] at hxSw
  change _ ∈ ((g26CenterTerminalPose (chart m _).pose).trans (g26SweptCoordinateSwap (k+1))) '' _ at hxSw
  rcases hxSw with ⟨y,hy,hxy⟩
  exact ⟨y,hy,(g26SweptCoordinateSwap (k+1)).injective hxy⟩

end

end ABG5
