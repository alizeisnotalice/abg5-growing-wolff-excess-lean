module

public import ABG5.AttenuationWallStrips

/-!
# Metric trapping for the actual normalized entrance law
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators Function

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

theorem siteWidth_pos_of_mem_wordAperture (t : X)
    {R : Set (Ambient ((n+1)+1))} (w : List I) {z : Ambient ((n+1)+1)}
    (hz : z ∈ G.wordAperture t R w) : 0 < G.siteWidth t w := by
  by_contra hw
  simp [wordAperture, hw] at hz

private theorem unit_open_aperture_compl_nonempty (b : ℝ) :
    (resetDoublePyramid (frameUnitOpenCube (n+1)) b)ᶜ.Nonempty := by
  refine ⟨0, fun hz => ?_⟩
  have hWall : resetWall (frameUnitOpenCube (n+1)) (0 : Ambient ((n+1)+1)) = 0 := by
    apply infDist_zero_of_mem
    intro hx
    have h₀ := (hx (0 : Fin (n+1))).1
    simp [dropLast] at h₀
  have h' : |(0 : Ambient ((n+1)+1)) (Fin.last (n+1))| <
      b * resetWall (frameUnitOpenCube (n+1)) 0 := hz
  rw [hWall, mul_zero] at h'
  exact (abs_nonneg _).not_gt h'

private theorem wordAperture_compl_nonempty (t : X) {R : Set (Ambient ((n+1)+1))}
    (hR : Rᶜ.Nonempty) (w : List I) : (G.wordAperture t R w)ᶜ.Nonempty := by
  by_cases hw : 0 < G.siteWidth t w
  · let e := G.wordSimilarity t w hw
    rw [G.wordAperture_eq_image t R w hw]
    have he : e '' Rᶜ = (e '' R)ᶜ := e.toEquiv.image_compl R
    change (e '' R)ᶜ.Nonempty
    rw [← he]
    exact hR.image e
  · simp [wordAperture, hw]

open Classical in
/-- At level `m`, this is the ambient distance to the wall divided by
physical width and capped at one. Points outside all open cells have
value one. The added `none` index also covers an empty label type. -/
def wordApertureGap (t : X) (R : Set (Ambient ((n+1)+1))) (m : ℕ)
    (z : Ambient ((n+1)+1)) : ℝ :=
  ⨅ w : Option (Fin m → I),
    match w with
    | none => 1
    | some w =>
      let W := G.wordAperture t R (List.ofFn w)
      if z ∈ W then min 1 (infDist z Wᶜ / G.siteWidth t (List.ofFn w)) else 1

theorem measurable_wordApertureGap [Countable I] (t : X)
    {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R) (m : ℕ) :
    Measurable (G.wordApertureGap t R m) := by
  classical
  unfold wordApertureGap
  apply Measurable.iInf
  intro w
  cases w with
  | none => exact measurable_const
  | some w =>
    exact Measurable.ite (G.isOpen_wordAperture t hR _).measurableSet
      (measurable_const.min (measurable_infDist.div_const _)) measurable_const

theorem wordApertureGap_eq_on_cell (t : X) {R : Set (Ambient ((n+1)+1))}
    {m : ℕ} (hDisjoint : Pairwise (Disjoint on fun w : Fin m → I =>
      G.wordAperture t R (List.ofFn w))) (w : Fin m → I)
    {z : Ambient ((n+1)+1)} (hz : z ∈ G.wordAperture t R (List.ofFn w)) :
    G.wordApertureGap t R m z =
      min 1 (infDist z (G.wordAperture t R (List.ofFn w))ᶜ / G.siteWidth t (List.ofFn w)) := by
  classical
  let s := min 1 (infDist z (G.wordAperture t R (List.ofFn w))ᶜ / G.siteWidth t (List.ofFn w))
  have hs : s ≤ 1 := min_le_left _ _
  let f : Option (Fin m → I) → ℝ := fun u =>
    match u with
    | none => 1
    | some u =>
      let W := G.wordAperture t R (List.ofFn u)
      if z ∈ W then min 1 (infDist z Wᶜ / G.siteWidth t (List.ofFn u)) else 1
  have hLower (u) : s ≤ f u := by
    cases u with
    | none => exact hs
    | some v =>
      by_cases hv : v = w
      · subst v
        simp [f, hz, s]
      · have hOut : z ∉ G.wordAperture t R (List.ofFn v) :=
          fun hIn => (Set.disjoint_left.mp (hDisjoint hv)) hIn hz
        simpa only [f, hOut, ite_false] using hs
  change (⨅ u, f u) = s
  apply le_antisymm
  · simpa only [f, hz, ite_true, s] using (ciInf_le ⟨s, by rintro _ ⟨u,rfl⟩; exact hLower u⟩ (some w) :
      (⨅ u, f u) ≤ f (some w))
  · exact le_ciInf hLower

theorem wordApertureGap_bounds (t : X) {R : Set (Ambient ((n+1)+1))}
    (hR : IsOpen R) (hRne : Rᶜ.Nonempty)
    {m : ℕ} (hDisjoint : Pairwise (Disjoint on fun w : Fin m → I =>
      G.wordAperture t R (List.ofFn w))) (z : Ambient ((n+1)+1)) :
    0 < G.wordApertureGap t R m z ∧ G.wordApertureGap t R m z ≤ 1 := by
  classical
  by_cases hIn : ∃ w : Fin m → I, z ∈ G.wordAperture t R (List.ofFn w)
  · obtain ⟨w,hw⟩ := hIn
    rw [G.wordApertureGap_eq_on_cell t hDisjoint w hw]
    have hDist : 0 < infDist z (G.wordAperture t R (List.ofFn w))ᶜ :=
      ((G.isOpen_wordAperture t hR _).isClosed_compl.notMem_iff_infDist_pos
        (G.wordAperture_compl_nonempty t hRne _)).1 (by simpa using hw)
    exact ⟨lt_min one_pos (div_pos hDist (G.siteWidth_pos_of_mem_wordAperture t _ hw)),
      min_le_left _ _⟩
  · push Not at hIn
    have hGap : G.wordApertureGap t R m z = 1 := by
      have hEq (u : Option (Fin m → I)) :
          (match u with
          | none => (1:ℝ)
          | some w =>
            let W := G.wordAperture t R (List.ofFn w)
            if z ∈ W then min 1 (infDist z Wᶜ / G.siteWidth t (List.ofFn w)) else 1) = 1 := by
        cases u with
        | none => rfl
        | some w => simp [hIn w]
      simp only [wordApertureGap, hEq, ciInf_const]
    rw [hGap]
    exact ⟨one_pos, le_rfl⟩

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

set_option maxHeartbeats 2500000 in
/-- Uniform physical phase data and first-generation geometry provide
metric coding and a ball trap for the actual normalized root law. The
proof uses open word cells, whose cylinder masses equal those of the
frontier cells. No lower bound on individual nonzero widths is needed. -/
theorem UnitRootGeometry.exists_physical_metricTrap
    {η b K M τ : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I)) :
    let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
    let μ (t : X) := normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (frameCylinder (initialRootBox (n+1)))
    (∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) →
    (∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R)) →
    (∀ t i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base) →
    (∀ t m, ∀ᵐ z ∂μ t, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    (∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      μ t (G.wordBoundaryCell t R (List.ofFn w))) →
    ∀ t, ∃ metric : AddressMetricCoding (root t : Measure (ℕ → I)) (μ t),
      (∀ m w, metric.cell m w = G.wordAperture t R (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (G.ratio t)) := by
  intro R μ hChild hSiblings hFlat hCover hLaw t
  let o := attenuationUnitCenter (n+1)
  let r := (((n+1)+2 : ℝ)*(1+b))
  have hb := hη.trans_lt hηb
  have hROpen : IsOpen R := isOpen_resetDoublePyramid _ _
  have hRne : Rᶜ.Nonempty := unit_open_aperture_compl_nonempty b
  have hR : R = rootDoublePyramid o 1 b := initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb
  have hRBall : R ⊆ ball o r := by
    rw [hR]
    have hThin : rootDoublePyramid o 1 b ⊆ closedThinPyramid o 1 b := by
      intro z hz i
      have hh := hz i
      exact ⟨(pos_of_mul_pos_right ((abs_nonneg _).trans_lt hh) hb.le).le, hh.le⟩
    simpa only [r, mul_one, Nat.cast_succ] using
      hThin.trans (closedThinPyramid_subset_ball (Nat.succ_pos n) one_pos hb.le)
  have hD : 0 ≤ 2*r := by dsimp [r]; positivity
  have hDiam (y) (hy : y ∈ R) (z) (hz : z ∈ R) : dist y z ≤ 2*r := by
    have hy' := mem_ball.mp (hRBall hy)
    have hz' := mem_ball.mp (hRBall hz)
    exact (dist_triangle y o z).trans (by rw [dist_comm o z]; linarith)
  let C := G.nestedWordApertureCells t hROpen hD hDiam (hChild t) (hSiblings t) (hCover t)
  have hCell (m : ℕ) (w : Fin m → I) :
      C.cell m w = G.wordAperture t R (List.ofFn w) := rfl
  obtain ⟨hPos,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK
    (G.open_fluid t) (hShape t)
  have : IsProbabilityMeasure (μ t) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
  have : IsProbabilityMeasure (C.addressLaw a₀) := C.addressLaw_isProbabilityMeasure a₀
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper
    (fun y hy => G.lower_height_of_planar_base h.base h.mounted t hy)
  have hRootEq : (root t : Measure (ℕ → I)) = C.addressLaw a₀ := by
    apply addressLaw_eq_of_cylinder_eq
    intro m w
    rw [hLaw, C.addressLaw_cylinder_eq_cell, hCell]
    exact G.normalizeOn_wordBoundaryCell_eq_aperture t _ R hFront (List.ofFn w)
  obtain ⟨A,γ,hA,hγ,hStrip⟩ := h.uniform_wordAperture_ambient_margin G hη hηb
    hK hM hτ hτK hShape hChild hSiblings hFlat
  have hDisjoint (m : ℕ) : Pairwise (Disjoint on fun w : Fin m → I =>
      G.wordAperture t R (List.ofFn w)) := C.disjoint_cells m
  let gap := G.wordApertureGap t R
  have hClear (m : ℕ) (w : Fin m → I) (z) (hz : z ∈ C.cell m w) :
      G.siteWidth t (List.ofFn w) * gap m z ≤ infDist z (C.cell m w)ᶜ := by
    rw [hCell] at hz ⊢
    have hw := G.siteWidth_pos_of_mem_wordAperture t _ hz
    rw [show gap m z = _ from G.wordApertureGap_eq_on_cell t (hDisjoint m) w hz]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le).trans_eq
      (mul_div_cancel₀ _ hw.ne')
  have hExp (m : ℕ) (w : Fin m → I) (a : ℝ) (ha : 0 ≤ a) :
      μ t ({z | gap m z < Real.exp (-a)} ∩ C.cell m w) ≤
        ENNReal.ofReal (A * Real.exp (-γ*a)) * μ t (C.cell m w) := by
    rw [hCell]
    let W := G.wordAperture t R (List.ofFn w)
    change μ t ({z | gap m z < Real.exp (-a)} ∩ W) ≤
      ENNReal.ofReal (A * Real.exp (-γ*a)) * μ t W
    have hSubset : {z | gap m z < Real.exp (-a)} ∩ W ⊆
        {z | infDist z Wᶜ < Real.exp (-a) * G.siteWidth t (List.ofFn w)} ∩ W := by
      intro z hz
      refine ⟨?_,hz.2⟩
      have hW := G.siteWidth_pos_of_mem_wordAperture t _ hz.2
      have hz' := hz.1
      change gap m z < Real.exp (-a) at hz'
      rw [show gap m z = _ from G.wordApertureGap_eq_on_cell t (hDisjoint m) w hz.2] at hz'
      have hexp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
      exact (div_lt_iff₀ hW).1 ((min_lt_iff.mp hz').resolve_left (not_lt.mpr hexp))
    have hBound := hStrip t (List.ofFn w) (Real.exp (-a)) (Real.exp_pos _)
    have hEq : (Real.exp (-a)) ^ γ = Real.exp (-γ*a) := by rw [← Real.exp_mul]; ring_nf
    exact (measure_mono hSubset).trans (by rwa [hEq] at hBound)
  rw [hRootEq]
  refine ⟨C.toAddressMetricCoding a₀ 0, hCell, ⟨?_⟩⟩
  exact G.addressBallTrap_of_open_word_gaps t hD hDiam C hCell a₀ 0 gap
    (G.measurable_wordApertureGap t hROpen)
    (fun m z => G.wordApertureGap_bounds t hROpen hRne (hDisjoint m) z)
    hClear hA hγ hExp

end ResetMotion

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The mounted outward reference derives its metric coding and ball
trapping from the actual root cylinder law, first-generation apertures,
and the equality of physical contraction ratios with the reference clock. -/
def OutwardReference.of_mounted_attenuation_with_metric_returns
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    (G : ResetMotion ((k+2)+1) Amplitude (AttenuationLabel (k+2) Sites))
    {ηRoot K M τ η A a q : ℝ} (hGeometry : G.UnitRootGeometry ηRoot)
    (hZero : G.amplitude ⟨0, by simp⟩ = 0)
    (hηRoot : 0 ≤ ηRoot) (hThin : ηRoot < a)
    (hK₃ : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hDomain : ∀ x, physical.domain x = G.fluid x)
    (hRootPatch : ∀ x, physical.rootPatch x = frameCylinder (initialRootBox (k+2)))
    (hCylinder : ∀ x m w, physical.cylinder x m w =
      G.wordAperture x (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w))
    (hShapePos : ∀ x, 0 < G.amplitude x → OutwardPhaseModels (k+2) K M τ (G.fluid x))
    (a₀ : AttenuationLabel (k+2) Sites)
    (hChild : ∀ t i, 0 < G.ratio t i →
      G.wordMap t [i] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a ⊆
        resetDoublePyramid (frameUnitOpenCube (k+2)) a)
    (hSiblings : ∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a)
        (G.wordMap t [j] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a))
    (hFlat : ∀ t i, 0 < G.ratio t i → ∀ x ∈ resetDoublePyramid (frameUnitOpenCube (k+2)) a,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    (hCover : ∀ t m, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (frameCylinder (initialRootBox (k+2))),
      ∃ w : Fin m → AttenuationLabel (k+2) Sites, z ∈ G.wordBoundaryCell t
        (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w))
    (hRoot : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialRootBox (k+2)))
    (hCenter : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialCenterBox x.val (k+2)))
    {frozen : Amplitude → Set (Space k)}
    (hPlaced : ∀ x (m : InitialFrameLabel (k+2)) w,
      0 < pitch (frameBoxAt (initialFrameBox x.val m.val) w) →
      FrameThinResetSources (frozen x) (physical.domain x) η (frameBoxAt (initialFrameBox x.val m.val) w))
    (encode : Amplitude → Space k → ℕ → AttenuationLabel (k+2) Sites)
    (hLaw : ∀ x, MeasurePreserving (encode x)
      (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (k+2))))
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)))
    (hFirst : ∀ x, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (physical.open_domain x))
        (frameCylinder (initialRootBox (k+2))),
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val a (encode x z 0))
    (hClock : ∀ x i, G.ratio x i = attenuationClockSide P A minLevel x.val i)
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2)) :
    OutwardReference k (Fin.last (k+2)) := by
  classical
  have hK : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 3).trans hK₃
  have hShape (t : Amplitude) : OutwardPhaseModels (k+2) K M τ (G.fluid t) :=
    hGeometry.phaseModels_of_pos_amplitude G hK₃ hτ hShapePos t
  have hCylinderLaw (t : Amplitude) (m : ℕ) (w : Fin m → AttenuationLabel (k+2) Sites) :
      (root t : Measure (ℕ → AttenuationLabel (k+2) Sites)) (addressCylinder w) =
        (normalizeOn (planarEntranceMeasure (G.open_fluid t)) (frameCylinder (initialRootBox (k+2))))
          (G.wordBoundaryCell t (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w)) := by
    let μ := planarEntranceMeasure (G.open_fluid t)
    let B := frameCylinder (initialRootBox (k+2))
    let R := resetDoublePyramid (frameUnitOpenCube (k+2)) a
    have hFlux : planarEntranceMeasure (physical.open_domain t) = μ :=
      planarEntranceMeasure_congr_domain (hDomain t) (physical.open_domain t) (G.open_fluid t)
    obtain ⟨hPos,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) (hShape t)
    have : IsProbabilityMeasure (normalizeOn μ B) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper hFloor
    have hCell := G.normalizeOn_wordBoundaryCell_eq_aperture t B R hFront (List.ofFn w)
    have hReal := physical.cylinder_law t m w
    rw [hRootPatch, hCylinder, hFlux] at hReal
    rw [hCell]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hReal
  have hMetric := hGeometry.exists_physical_metricTrap G hηRoot hThin hK hM hτ hτK
    hShape a₀ root hChild hSiblings hFlat hCover hCylinderLaw
  have hMetric' (x : Amplitude) :
      ∃ metric : AddressMetricCoding (root x : Measure (ℕ → AttenuationLabel (k+2) Sites))
        (normalizeOn (planarEntranceMeasure (physical.open_domain x))
          (frameCylinder (initialRootBox (k+2)))),
        Nonempty (AddressBallTrap metric (attenuationClockSide P A minLevel x.val)) := by
    have hFlux := planarEntranceMeasure_congr_domain (hDomain x)
      (physical.open_domain x) (G.open_fluid x)
    rw [hFlux, ← funext (hClock x)]
    obtain ⟨metric,_,hTrap⟩ := hMetric x
    exact ⟨metric,hTrap⟩
  let metric (x : Amplitude) := Classical.choose (hMetric' x)
  let trapping (x : Amplitude) : AddressBallTrap (metric x)
      (attenuationClockSide P A minLevel x.val) :=
    Classical.choice (Classical.choose_spec (hMetric' x))
  exact OutwardReference.of_mounted_attenuation_with_prefix_returns packing G hGeometry hZero
    hηRoot hThin hK₃ hM hτ hτK hη hA ha hL minLevel hLevel hq₀ hq₁ hqP
    physical hDomain hRootPatch hCylinder hShapePos a₀ hChild hSiblings hFlat hCover
    hRoot hCenter hPlaced encode hLaw hFirst metric trapping p hp

end
end ABG5
