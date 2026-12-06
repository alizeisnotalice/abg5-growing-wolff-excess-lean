module

public import ABG5.TiltedRootAddressLaw
public import ABG5.TiltedSiteNormalization
public import ABG5.AttenuationPhysicalScore

/-!
# Root laws for the physical attenuation labels
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

variable {n : ℕ} {Sites Edges X : Type*} [TopologicalSpace X] {L : ℝ}
  [Countable (AttenuationLabel (n+1) Sites)] [MeasurableSpace (AttenuationLabel (n+1) Sites)]
  [MeasurableSingletonClass (AttenuationLabel (n+1) Sites)]

/-- The raw-frame octadic site is the image of the centered reference
aperture under the single composed translation and similarity. -/
theorem image_terminalUnitPyramid_frameWhitneyBase (c : Fin (n+1) → ℝ) {s : ℝ}
    (hs : 0 < s) (k : ℕ) (i : Grid (n+1)) (b : ℝ) :
    (fun z => resetFrameBasePoint (WithLp.toLp 2 c + s • terminalSiteCenter k i) +
      (s*resetOctadicSide k) • z) '' resetDoublePyramid (terminalUnitBase (n+1)) b =
        resetDoublePyramid (frameWhitneyBase c s k i) b := by
  rw [image_resetDoublePyramid_affineScale _ (mul_pos hs (resetOctadicSide_pos k))]
  have hBase : (fun p => WithLp.toLp 2 c + s • terminalSiteCenter k i +
      (s*resetOctadicSide k) • p) '' terminalUnitBase (n+1) = frameWhitneyBase c s k i := by
    unfold frameWhitneyBase
    rw [← image_terminalUnitBase k i, image_image]
    congr 1
    funext p
    simp only [smul_add, smul_smul, add_assoc]
  rw [hBase]

/-- A tilted prototype site followed by the physical central placement is
again one explicit oriented word map. -/
theorem image_terminalUnitPyramid_centralAttenuationPlacement
    (pose : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1))
    (t : ℝ) (k : ℕ) (i : Grid (n+1)) (b : ℝ) :
    (fun z => centralAttenuationPlacement t (pose (resetFrameBasePoint (terminalSiteCenter k i))) +
      (t * resetOctadicSide k) • pose.toRealAffineIsometryEquiv.linearIsometryEquiv z) ''
        resetDoublePyramid (terminalUnitBase (n+1)) b =
      centralAttenuationPlacement t '' (pose '' resetDoublePyramid (resetOctadicCube k i) b) := by
  rw [← image_terminalUnitPyramid pose k i b, image_image]
  congr 1
  funext z
  rw [terminalSitePlacement_eq_affine]
  simp only [centralAttenuationPlacement, smul_add, smul_smul, add_assoc]

/-- Center of the standard attenuation root in the base plane. -/
def attenuationUnitCenter (d : ℕ) : Ambient (d+1) :=
  resetFrameBasePoint (WithLp.toLp 2 fun _ : Fin d => (1/2 : ℝ))

/-- The centered unit pyramid translates to the reference attenuation
aperture over the literal box \((0,1)^d\). -/
theorem image_translate_terminalUnitPyramid (b : ℝ) :
    (fun z => attenuationUnitCenter (n+1) + z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b =
        resetDoublePyramid (frameUnitOpenCube (n+1)) b := by
  let c : Ambient (n+1) := WithLp.toLp 2 fun _ => (1/2 : ℝ)
  have hBase : (fun z => c + z) '' terminalUnitBase (n+1) = frameUnitOpenCube (n+1) := by
    have hCenter : terminalSiteCenter 0 (fun _ : Fin (n+1) => 0) = c := by
      simp [terminalSiteCenter, resetOctadicSide, c]
    have hCube : resetOctadicCube 0 (fun _ : Fin (n+1) => 0) = frameUnitOpenCube (n+1) := by
      ext z
      simp [resetOctadicCube, resetOctadicSide, frameUnitOpenCube]
    simpa only [hCenter, hCube, resetOctadicSide, pow_zero, one_smul] using
      image_terminalUnitBase 0 (fun _ : Fin (n+1) => 0)
  simpa only [one_smul, hBase, attenuationUnitCenter, c] using
    image_resetDoublePyramid_affineScale c (s := 1) zero_lt_one (terminalUnitBase (n+1)) b

/-- Recenter an exact unit-aperture placement onto the literal attenuation
root. The word offset corrects for the root center before rotation. -/
theorem image_attenuationUnitPyramid_of_centered (b : ℝ)
    (offset : Ambient ((n+1)+1)) (s : ℝ)
    (turn : Ambient ((n+1)+1) ≃ₗᵢ[ℝ] Ambient ((n+1)+1)) :
    (fun z => offset - s • turn (attenuationUnitCenter (n+1)) + s • turn z) ''
      resetDoublePyramid (frameUnitOpenCube (n+1)) b =
    (fun z => offset + s • turn z) '' resetDoublePyramid (terminalUnitBase (n+1)) b := by
  rw [← image_translate_terminalUnitPyramid b, image_image]
  congr 1
  funext z
  simp only [map_add, smul_add]
  abel

/-- The normalized word at a positive physical side has the exact site
support after correcting its offset for the actual root center. -/
theorem ResetMotion.wordAperture_singleton_eq_attenuationSupport_of_centered
    {I : Type*} (G : ResetMotion ((n+1)+1) X I) (t : X) (i : I)
    (center : Ambient ((n+1)+1)) (b : ℝ) {S : Set (Ambient ((n+1)+1))}
    (hi : 0 < G.ratio t i)
    (hOffset : G.offset t i = center - G.ratio t i • G.turn i (attenuationUnitCenter (n+1)))
    (hImage : (fun z => center + G.ratio t i • G.turn i z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = S) :
    G.wordAperture t (resetDoublePyramid (frameUnitOpenCube (n+1)) b) [i] = S := by
  have hi' : 0 < G.siteWidth t [i] := by simpa using hi
  rw [wordAperture, ite_eq_left hi']
  simp only [wordMap, hOffset]
  rw [image_attenuationUnitPyramid_of_centered, hImage]

/-- The literal root cylinder and the open reset-wall cylinder of
the reference attenuation box coincide. -/
theorem attenuationRootCylinder_eq_resetWallCylinder :
    frameCylinder (initialRootBox (n+1)) =
      resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) := by
  change frameCylinder (initialRootBox (n+1)) =
    id '' (dropLast ⁻¹' frameUnitOpenCube (n+1))
  rw [image_id]
  ext z
  simp [frameCylinder, initialRootBox, frameInterior, frameUnitOpenCube]

/-- With a strict wall aperture, trimming the literal root which
normalizes the attenuation law leaves no actual frontier outside. -/
theorem attenuationRootFrontier_subset_pyramid_of_thin
    {D : Set (Ambient ((n+1)+1))} {η b : ℝ} (hηb : η < b)
    (hThin : ∀ z ∈ frontier D ∩ frameCylinder (initialRootBox (n+1)),
      |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z) :
    frontier D ∩ frameCylinder (initialRootBox (n+1)) ⊆
      resetDoublePyramid (frameUnitOpenCube (n+1)) b := by
  let Q := frameUnitOpenCube (n+1)
  let pose := IsometryEquiv.refl (Ambient ((n+1)+1))
  have hQ : IsOpen Q := by
    have he : Q = ⋂ j : Fin (n+1),
        {z : Ambient (n+1) | 0 < z j ∧ z j < 1} := by
      ext z
      simp [Q, frameUnitOpenCube]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
  have hQ' : Qᶜ.Nonempty := by
    refine ⟨0, fun h => ?_⟩
    have h' := (h (0 : Fin (n+1))).1
    simp at h'
  have h := frontier_inter_resetWallCylinder_subset_pyramid pose hQ hQ' hηb
    (D := D) (fun z hz => by
      have hz' := hz.1
      change z ∈ resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) at hz'
      rw [← attenuationRootCylinder_eq_resetWallCylinder] at hz'
      change |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z
      exact hThin z ⟨hz.2, hz'⟩)
  change frontier D ∩ resetWallCylinder Q pose ⊆ id '' resetDoublePyramid Q b at h
  rw [image_id] at h
  exact (attenuationRootCylinder_eq_resetWallCylinder ▸ h)

/-- The actual flux on the fixed root cylinder gives the rooted law
required by the physical attenuation score. A positive clock side proves
activity, including at the zero-amplitude and dormant flat labels. -/
theorem exists_attenuationRootAddress_of_apertureCoverage
    (P : FixedTerminalPrototype (n+1) Sites Edges L) {A a K M τ : ℝ}
    (minLevel : ℕ) (x : Icc (0 : ℝ) 1)
    (G : ResetMotion ((n+1)+1) X (AttenuationLabel (n+1) Sites)) (t : X)
    (a₀ : AttenuationLabel (n+1) Sites)
    (hClock : ∀ i, G.ratio t i = attenuationClockSide P A minLevel x.val i)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hDiameter : ∀ z ∈ R, ∀ y ∈ R, dist z y ≤ D₀)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    (hPlacement : ∀ i, 0 < G.ratio t i →
      G.wordMap t [i] '' R = attenuationRootSiteSupport P x.val a i) :
    let μ := planarEntranceMeasure (G.open_fluid t)
    let B := frameCylinder (initialRootBox (n+1))
    R ⊆ B → μ ((frontier (G.fluid t) ∩ B) \ R) = 0 →
    (∀ m, ∀ᵐ z ∂μ.restrict R, ∃ w : Fin m → AttenuationLabel (n+1) Sites,
      z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    ∃ (root : ProbabilityMeasure (ℕ → AttenuationLabel (n+1) Sites))
      (encode : Ambient ((n+1)+1) → ℕ → AttenuationLabel (n+1) Sites),
      MeasurePreserving encode (normalizeOn μ B)
        (root : Measure (ℕ → AttenuationLabel (n+1) Sites)) ∧
      (∀ m (w : Fin m → AttenuationLabel (n+1) Sites),
        (root : Measure (ℕ → AttenuationLabel (n+1) Sites)) (addressCylinder w) =
          (normalizeOn μ B) (G.wordBoundaryCell t R (List.ofFn w))) ∧
      ∀ᵐ z ∂normalizeOn μ B, attenuationRootSiteActive A minLevel x.val (encode z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val a (encode z 0) := by
  intro μ B hRB hTrim hCover
  have hActive (i : AttenuationLabel (n+1) Sites) (hi : 0 < G.ratio t i) :
      attenuationRootSiteActive A minLevel x.val i := by
    have h := attenuationClockSide_large P x.property.1 hi minLevel (A := A)
    rw [attenuationRootLargeSites_eq_labels P x.property.1 hi] at h
    have hMem : i ∈ {j | G.ratio t i ≤ attenuationClockSide P A minLevel x.val j} := by
      rw [mem_ofPred_eq, hClock i]
    rw [h] at hMem
    exact hMem.1
  obtain ⟨floor, hFloor⟩ := hShape.lower
  obtain ⟨hPos, hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) hShape
  exact G.exists_normalizedRootAddress_of_apertureCoverage t a₀ hR hD₀ hDiameter hChild hSiblings
    (attenuationRootSiteActive A minLevel x.val) (attenuationRootSiteSupport P x.val a)
    hActive hPlacement hRB
    (planarEntranceMeasure_ae_frontier (G.open_fluid t) hShape.upper hFloor)
    hTrim hPos hFin hCover

end
end ABG5
