module

public import ABG5.CenteredAttenuationMidpoint
public import ABG5.TiltedRootAddressLaw

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}
local notation "Q" => sweepUnitBase (n+1)
local notation "Root" => frameCylinder (centeredAttenuationRootBox (n+1))

theorem centeredAperture_subset_root (b : ℝ) :
    resetDoublePyramid Q b ⊆ Root := by
  rw [centeredAttenuationRootCylinder_eq]
  have h := resetDoublePyramid_subset_resetWallCylinder Q (IsometryEquiv.refl _) b
  change id '' resetDoublePyramid Q b ⊆ id '' (dropLast ⁻¹' Q) at h
  simpa only [image_id] using h

theorem centeredFrontier_inter_root_subset_aperture {D : Set (Ambient ((n+1)+1))}
    {η b : ℝ} (hηb : η < b)
    (hThin : ∀ z ∈ frontier D, |z (Fin.last (n+1))| ≤ η * resetWall Q z) :
    frontier D ∩ Root ⊆ resetDoublePyramid Q b := by
  intro z hz
  have hp : dropLast z ∈ Q := by
    have hr := hz.2
    rwa [centeredAttenuationRootCylinder_eq] at hr
  have hw : 0 < resetWall Q z :=
    ((isOpen_centered_unit_base (n+1)).isClosed_compl.notMem_iff_infDist_pos
      sweepUnitBase_compl_nonempty).mp (by simpa using hp)
  exact (hThin z hz.1).trans_lt (mul_lt_mul_of_pos_right hηb hw)

theorem centeredFrontier_subset_root_or_plane {D : Set (Ambient ((n+1)+1))} {η : ℝ}
    (hThin : ∀ z ∈ frontier D, |z (Fin.last (n+1))| ≤ η * resetWall Q z) :
    frontier D ⊆ Root ∪ {z | z (Fin.last (n+1)) = 0} := by
  intro z hz
  by_cases h : z ∈ Root
  · exact Or.inl h
  · have hp : dropLast z ∉ Q := by rwa [centeredAttenuationRootCylinder_eq] at h
    have hh := hThin z hz
    rw [show resetWall Q z = 0 from infDist_zero_of_mem hp, mul_zero, abs_nonpos_iff] at hh
    exact Or.inr hh

theorem centeredAperture_bounded {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ resetDoublePyramid Q b, ∀ y ∈ resetDoublePyramid Q b, dist z y ≤ D := by
  let r : ℝ := ((n+1 : ℕ)+2)*(1+b)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hBall (z : Ambient ((n+1)+1)) (hz : z ∈ resetDoublePyramid Q b) : dist z 0 ≤ r := by
    have hc := unitResetDoublePyramid_subset_closedThin hb hz
    have h := closedThinPyramid_subset_ball (n := n+1) (Nat.succ_pos n) one_pos hb.le hc
    have h' : dist z 0 < r := by simpa [r, Nat.cast_add] using h
    exact h'.le
  refine ⟨2*r, by positivity, fun z hz y hy => ?_⟩
  exact (dist_triangle z 0 y).trans (by rw [dist_comm 0 y]; linarith [hBall z hz, hBall y hy])

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] [Countable I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (G : ResetMotion ((n+1)+1) X I)

theorem exists_centeredAddress_of_affine_root_omissions
    {J : Type*} [Countable J] (t : X) (a₀ : I)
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
    (cut : J → TerminalAffineCut ((n+1)+1)) →
    (G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i]) ⊆ ⋃ j, (cut j).points) →
    ∃ (root : ProbabilityMeasure (ℕ → I)) (encode : Ambient ((n+1)+1) → ℕ → I),
      MeasurePreserving encode μ (root : Measure (ℕ → I)) ∧
      (∀ m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
        μ (G.wordBoundaryCell t R (List.ofFn w))) ∧
      (∀ᵐ z ∂μ, 0 < G.ratio t (encode z 0) ∧ z ∈ G.wordMap t [encode z 0] '' R) ∧
      ∀ m, ∀ᵐ z ∂μ, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
  intro R μ hCap hChild hSiblings hFlat cut hCut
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
  have hCover := G.ae_wordBoundaryCell_of_affine_root_omissions t hR hCap hChild hSiblings
    hFlat hShape hK hM hτ hτK cut hCut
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

end ResetMotion

end

end ABG5
