module

public import ABG5.HighSeedCenteredReference
public import ABG5.HighSeedFixedCenteredCuts
public import ABG5.G26Forward

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ} {B : GeneratorBounds t}

abbrev G26PositiveInitialSeed.CenterSite (s : G26PositiveInitialSeed B) :=
  TiltedTerminalSite s.root.chart (sweepUnitBase 2) (IsometryEquiv.refl _) s.A (s.q+s.depth)

theorem G26PositiveInitialSeed.centerSite_support_in_root (s : G26PositiveInitialSeed B)
    (i : s.CenterSite) : i.support s.b ⊆ initialRootAperture := by
  have hEq : s.root.motion.placedWord () s.root.marked.ratio_pos [i] ''
      resetDoublePyramid (sweepUnitBase 2) s.b = i.support s.b := by
    rw [s.root.motion.placedWord_unitSupport_eq,(s.root.literal i).1,(s.root.literal i).2]
    exact resetOctadicCentered_pyramid_image _ _ _ _
  have hInc : resetDoublePyramid (sweepUnitBase 2) s.b ⊆ initialRootAperture := by
    change resetDoublePyramid (sweepUnitBase 2) s.b ⊆ rootDoublePyramid (0 : Ambient 3) 1 (1/4)
    rw [← initialResetDoublePyramid_eq_rootDoublePyramid (by norm_num : (0:ℝ) < 1/4)]
    exact resetDoublePyramid_mono_aperture _ (by rw [s.aperture_eq]; norm_num)
  rw [← hEq]
  exact (s.root.marked.first_inside i).trans hInc

theorem G26PositiveInitialSeed.chart_thin (s : G26PositiveInitialSeed B) (i : s.root.panels) :
    (s.root.chart i).physicalPatch ⊆ closedThinPyramid 0 1 s.η := by
  have hUpper : upperHalfSpace 2 ⊆ s.frozenPhase := by
    change upperHalfSpace 2 ⊆ initialArray B (resetOctadicSide_pos s.q)
      (tunableCollarWitness s.collar s.radius) s.signs s.flips s.depth
    rw [← s.root.frozen_eq]
    exact subset_union_left
  exact fun _ hx => root_frontier_thin_of_lower_part s.root.frozen_model.isOpen hUpper
    s.thin_pos.le s.root.frozen_thin (s.root.chart_patch i hx)

/-- The fixed native cut certificate is unchanged by the exact
translation of the saturated chart sites. -/
theorem G26PositiveInitialSeed.worldNear_of_centerNear (s : G26PositiveInitialSeed B)
    {E : Type*} (cut : E → TerminalAffineCut 3) {L : ℝ}
    (hNear : ∀ (i : s.CenterSite) x, x ∈ i.support s.b →
      ∃ k y, y ∈ (cut k).points ∧ dist x y < L*i.width)
    (j : s.WorldSite) (z : Ambient 3) (hz : z ∈ j.support s.b) :
    ∃ k y, y ∈ ((cut k).isometricImage (IsometryEquiv.addLeft (attenuationUnitCenter 2))).points ∧
      dist z y < L*j.width := by
  let shift := IsometryEquiv.addLeft (attenuationUnitCenter 2)
  let e := initialSeed_worldSiteEquiv s.root.chart s.A (s.q+s.depth)
  obtain ⟨i,rfl⟩ := e.surjective j
  change z ∈ (initialSeed_worldSiteEquiv _ _ _ i).support s.b at hz
  rw [initialSeed_worldSite_support] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨k,y,hy,hd⟩ := hNear i x hx
  refine ⟨k,shift y,?_,?_⟩
  · rw [TerminalAffineCut.points_isometricImage]
    exact mem_image_of_mem shift hy
  · change dist (shift x) (shift y) < L*(initialSeed_worldSiteEquiv _ _ _ i).width
    simpa only [shift.dist_eq,initialSeed_worldSite_width] using hd

/-- The witness at the selected positive seed depth has a continuous
flat-endpoint reference on the same aperture, pose, and site labels. -/
theorem G26PositiveInitialSeed.exists_centeredLiteral (s : G26PositiveInitialSeed B) :
    Nonempty s.CenteredLiteral := by
  classical
  have hb : 0 < s.b := by rw [s.aperture_eq]; norm_num
  have hηR : s.η < 1/4 := by linarith [s.thin_lt,s.aperture_eq]
  let E := TerminalSeamIndex s.root.test ⊕ (Fin 2 × Bool)
  let cut : E → TerminalAffineCut 3 := Sum.elim (terminalSeam s.root.test) initialTerminalRimCut
  obtain ⟨L,hL,hNear⟩ := initialSeed_fixedCentered_nearCuts
    (T := s.root.test) (chart := s.root.chart) (minLevel := s.q+s.depth)
    s.root.clearance_pos hb s.thin_pos.le hηR s.root.chart_patch s.root.chart_cover
    (fun i _ hx => s.chart_hasFlatGerm i hx) s.root.chart_nonflat s.chart_thin s.centerSite_support_in_root
  have hPoint (i : s.CenterSite) (x : Ambient 3) (hx : x ∈ i.support s.b) :
      ∃ k y, y ∈ (cut k).points ∧ dist x y < L*i.width := by
    obtain ⟨k,hk⟩ := hNear i x hx
    have hNonempty : ((cut k).points).Nonempty := ⟨(cut k).anchor, by
      change (cut k).anchor-(cut k).anchor ∈ (cut k).direction
      simp⟩
    obtain ⟨y,hy,hxy⟩ := (Metric.infDist_lt_iff hNonempty).mp hk
    exact ⟨k,y,hy,hxy⟩
  exact s.exists_centeredLiteral_of_fixedCuts
    (fun k => (cut k).isometricImage (IsometryEquiv.addLeft (attenuationUnitCenter 2)))
    hL (s.worldNear_of_centerNear cut hPoint)

/-- The positive unattenuated seed and the continuous reference on its
very same translated terminal panels. -/
structure G26ContinuousInitialSeed {t : Ambient 2 → ℝ} (B : GeneratorBounds t) where
  seed : G26PositiveInitialSeed B
  literal : seed.CenteredLiteral

def G26ContinuousInitialSeed.reference (s : G26ContinuousInitialSeed B) :
    OutwardReference 0 (Fin.last 2) := s.literal.data.reference

theorem G26ContinuousInitialSeed.flat_domain (s : G26ContinuousInitialSeed B) :
    s.reference.domain 0 = upperHalfSpace 2 := s.literal.data.zero_domain

theorem G26ContinuousInitialSeed.full_domain (s : G26ContinuousInitialSeed B) :
    s.reference.domain 1 = (horizontalTranslate (centeredAttenuationMidpoint 2)) ''
      s.seed.root.motion.fluid () := by
  let one : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  change s.literal.data.reference.domain one.val = _
  rw [s.literal.data.world_domain one,ResetMotion.centeredWorldDomain,← s.seed.centeredFull_eq s.literal]

theorem G26ContinuousInitialSeed.full_score (s : G26ContinuousInitialSeed B) :
    21667200125/1907769991315986 < s.reference.score 1 := by
  rw [reference,s.seed.centered_reference_score s.literal]
  exact s.seed.score

theorem G26ContinuousInitialSeed.cap_affine (s : G26ContinuousInitialSeed B) :
    FiniteAffineSet (g26CenteredCap s.seed.frozenPhase s.seed.root.capWidth) :=
  affine_initialTunableCap s.seed.root.frozen_affine s.seed.root.capWidth_pos

/-- The nextable seed in the literal forward interface. -/
def G26ContinuousInitialSeed.toPositiveReference (s : G26ContinuousInitialSeed B) :
    G26PositiveReference 0 where
  thinness := s.seed.η
  cap := g26CenteredCap s.seed.frozenPhase s.seed.root.capWidth
  pole := horizontalTranslate (centeredAttenuationMidpoint 2) s.seed.pole
  data := s.literal.data
  thin_enough := by linarith [s.seed.thin_lt,s.seed.aperture_eq]
  affine := s.cap_affine
  cap_inside := inter_subset_right.trans (resetDoublePyramid_mono_aperture _ s.seed.root.capWidth_lt.le)
  full_amplitude := s.literal.full_amplitude_eq
  contraction_le := by
    rw [s.literal.contraction_eq]
    change ((8:ℝ)⁻¹)^(s.seed.q+s.seed.depth) ≤ 1/8
    have hq := s.seed.q_pos
    simpa only [pow_one,one_div] using pow_le_pow_of_le_one (by norm_num : 0 ≤ (8:ℝ)⁻¹)
      (by norm_num) (show 1 ≤ s.seed.q+s.seed.depth by omega)
  positive_score := (by norm_num : (0:ℝ) < 21667200125/1907769991315986).trans s.full_score
  rigid_after_seed := by omega

theorem exists_g26ContinuousInitialSeed (B : GeneratorBounds t) (HS : HighSiteEstimates B) :
    Nonempty (G26ContinuousInitialSeed B) := by
  obtain ⟨s⟩ := exists_g26PositiveInitialSeed B HS
  obtain ⟨r⟩ := s.exists_centeredLiteral
  exact ⟨⟨s,r⟩⟩

/-- The actual positive start for the literal G26 recursion. -/
theorem exists_g26PositiveReference_seed (B : GeneratorBounds t) (HS : HighSiteEstimates B) :
    ∃ r : G26PositiveReference 0, 21667200125/1907769991315986 < r.data.reference.score 1 := by
  obtain ⟨s⟩ := exists_g26ContinuousInitialSeed B HS
  exact ⟨s.toPositiveReference,s.full_score⟩

end
end ABG5.HighSeedReference
