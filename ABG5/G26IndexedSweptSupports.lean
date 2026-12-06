module

public import ABG5.G26IndexedSweptCoding

/-! The installed native apertures carry every non-root reset insertion. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

local notation "Amp" => Icc (0 : ℝ) 1
local notation "full" => (⟨1, by simp⟩ : Amp)

namespace G26LiteralChartReferenceData

variable {k : ℕ} {η : ℝ} {cap : Set (Space k)} {p : Space k}
  {Faces : Type} {charts : Faces → TiltedTerminalChart (k+2)}
  {A b K M τ : ℝ} {minLevel : ℕ}
  (r : G26LiteralChartReferenceData k η cap p charts A b minLevel K M τ)

local notation "G" => r.data.motion
local notation "H" => r.data.fullActiveMotion
local notation "W" => resetDoublePyramid (sweepUnitBase (k+2)) b
local notation "swap" => capVerticalSwap (k+1)

private theorem fullActiveLayout : (H).CenteredFirstGeneration () b η := by
  have h := r.data.fullActiveMotion_firstGeneration
  rwa [r.aperture_width_eq] at h

private theorem fullActiveRootPiece : (H).piece () [] = cap := by
  have hAmp : (H).amplitude () = 1 := r.full_amplitude_eq
  have hCap : (H).prototype = cap := r.data.prototype_eq
  ext z
  rw [(H).mem_piece_iff]
  simp [ResetMotion.physicalWidth, ResetMotion.wordMap, hAmp, hCap]

private theorem fullActiveFluid_diff_frozen_subset :
    (H).fluid () \ (upperHalfSpace (k+2) ∪ cap) ⊆ ⋃ i, (H).wordAperture () W [i] := by
  have hBase : (H).base = upperHalfSpace (k+2) := r.data.base_eq
  have hLayout := r.fullActiveLayout
  have hChildren := hLayout.wordMap_subset H
  rintro z ⟨hz,hFrozen⟩
  rw [(H).fluid_eq_motionDomain] at hz
  change z ∈ (H).base ∪ ⋃ w, (H).piece () w at hz
  rcases hz with hz | hz
  · exact (hFrozen (Or.inl (hBase ▸ hz))).elim
  obtain ⟨w,hw⟩ := mem_iUnion.mp hz
  cases w with
  | nil => exact (hFrozen (Or.inr (r.fullActiveRootPiece ▸ hw))).elim
  | cons i w =>
    have hWidth := (H).piece_width_pos_of_mem () (i :: w) hw
    have hPiece := (H).image_piece_wordSimilarity () (i :: w) [] hWidth
    rw [List.append_nil] at hPiece
    have hSub : (H).piece () (i :: w) ⊆ (H).wordAperture () W (i :: w) := by
      rw [← hPiece, (H).wordAperture_eq_image () W (i :: w) hWidth]
      exact image_mono (hLayout.cap_subset H)
    exact mem_iUnion.mpr ⟨i, (H).wordAperture_append_subset () W hChildren [i] w (hSub hw)⟩

/-- The full phase outside the frozen root phase lies in the literal
first-generation apertures of its active native chart sites. -/
theorem sweptPhase_diff_frozen_subset_supports :
    r.data.sweptPhase \ (swap ⁻¹' (upperHalfSpace (k+2) ∪ cap)) ⊆
      ⋃ i : r.data.FullSite, r.sweptPose i '' resetDoublePyramid (r.sweptCube i) b := by
  rintro z ⟨hz,hFrozen⟩
  change swap z ∈ (G).fluid full at hz
  have hCentered : swap z ∈ (H).fluid () \ (upperHalfSpace (k+2) ∪ cap) :=
    ⟨r.data.fullActiveMotion_fluid.symm ▸ hz,hFrozen⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (r.fullActiveFluid_diff_frozen_subset hCentered)
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [r.sweptSite_aperture]
  exact ⟨swap z,hi,capVerticalSwap_involutive (k+1) z⟩

/-- The thinness of the same first-generation supports puts each whole
open aperture inside the observation pyramid at any strictly larger slope. -/
theorem sweptSupport_subset_observation {c : ℝ} (hc : η < c) (i : r.data.FullSite) :
    r.sweptPose i '' resetDoublePyramid (r.sweptCube i) b ⊆ g26SweptObservation k c := by
  have hη := r.data.thin_positive.le
  have hWidth : 0 < (H).siteWidth () [i] := by
    rw [ResetMotion.siteWidth_cons, ResetMotion.siteWidth_nil, mul_one]
    exact i.property
  have hThin := (r.data.first_generation full).child_thin i
  rw [r.aperture_width_eq] at hThin
  change (H).wordSimilarity () [i] _ '' W ⊆ closedThinPyramid 0 1 η at hThin
  have hInside := (H).wordAperture_subset () W (r.fullActiveLayout.wordMap_subset H) [i]
  rw [r.sweptSite_aperture]
  rintro _ ⟨z,hz,rfl⟩
  have hW := hInside hz
  rw [(H).wordAperture_eq_image () W [i] hWidth] at hz
  have hHeight := centered_closedThinPyramid_height_le_resetWall hη (hThin hz)
  have hWall : 0 < resetWall (sweepUnitBase (k+2)) z := by
    by_contra hn
    have hZero := le_antisymm (not_lt.mp hn) (infDist_nonneg (x := ABG5.dropLast z)
      (s := (sweepUnitBase (k+2))ᶜ))
    change |z (Fin.last (k+2))| < b * resetWall (sweepUnitBase (k+2)) z at hW
    rw [hZero, mul_zero] at hW
    exact (abs_nonneg _).not_gt hW
  change swap (swap z) ∈ rootDoublePyramid 0 1 c
  rw [capVerticalSwap_involutive, ← centered_resetDoublePyramid_eq_rootDoublePyramid (hη.trans_lt hc)]
  exact hHeight.trans_lt (mul_lt_mul_of_pos_right hc hWall)

end G26LiteralChartReferenceData

end
end ABG5
