module

public import ABG5.CenteredAttenuationWorldAddress
public import ABG5.AttenuationPrefixReference

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}
local notation "Q" => sweepUnitBase (n+1)
local notation "Root" => frameCylinder (centeredAttenuationRootBox (n+1))
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))

theorem centered_resetDoublePyramid_eq_rootDoublePyramid {b : ℝ} (hb : 0 < b) :
    resetDoublePyramid Q b = rootDoublePyramid (0 : Ambient ((n+1)+1)) 1 b := by
  apply (T).injective.image_injective
  rw [horizontalTranslate_centeredAttenuationAperture, initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb]
  have hShift (y : Ambient ((n+1)+1)) (j : Fin ((n+1)+1)) :
      T y j - attenuationUnitCenter (n+1) j = y j := by
    rw [horizontalTranslate_centeredAttenuation_apply, PiLp.add_apply]
    ring
  have hMem (y : Ambient ((n+1)+1)) :
      T y ∈ rootDoublePyramid (attenuationUnitCenter (n+1)) 1 b ↔ y ∈ rootDoublePyramid 0 1 b := by
    simp only [rootDoublePyramid, mem_ofPred_eq, pyramidHeight, pyramidWallGap, hShift,
      PiLp.zero_apply, sub_zero]
  ext z
  constructor
  · intro hz
    exact ⟨(T).symm z, (hMem _).mp (by rwa [(T).apply_symm_apply]), (T).apply_symm_apply z⟩
  · rintro ⟨y,hy,rfl⟩
    exact (hMem y).mpr hy

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

theorem centeredThinCenter_for_return (t : X)
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b)
    (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    let F := doublePyramidRoot (G.fluid t) 0 1 b
    F ⊆ closedThinPyramid 0 1 η ∧ ∃ x ∈ F, ∀ j, (1/2:ℝ) ≤ pyramidWallGap 0 1 j x := by
  intro F
  have hAp := centered_resetDoublePyramid_eq_rootDoublePyramid (n := n) (hη.trans_lt hηb)
  refine ⟨?_,?_⟩
  · intro z hz
    have hR : z ∈ resetDoublePyramid Q b := hAp.symm ▸ hz.2
    have hCoord : dropLast z ∈ Q := by
      have hh := centeredAperture_subset_root b hR
      rwa [centeredAttenuationRootCylinder_eq] at hh
    have hNeg : z (Fin.last (n+1)) ≤ 0 := by
      by_contra! hp
      have hIn : z ∈ G.fluid t := hShape.upper hp
      have hFront := hz.1
      rw [frontier, (G.open_fluid t).interior_eq] at hFront
      exact hFront.2 hIn
    rcases lt_or_eq_of_le hNeg with hNeg | hZero
    · exact closure_minimal hThin (isClosed_closedThinPyramid 0 1 η)
        (G.lower_frontier_mem_closure_diff t hz.1 hNeg)
    · intro j
      have hGap : 0 ≤ pyramidWallGap 0 1 j z := by
        simp only [pyramidWallGap, PiLp.zero_apply, sub_zero]
        change 0 ≤ (1 : ℝ)/2 - |(dropLast z) j|
        exact sub_nonneg.mpr (hCoord j).le
      exact ⟨hGap, by simpa only [pyramidHeight, hZero, PiLp.zero_apply, sub_zero, abs_zero]
        using mul_nonneg hη hGap⟩
  · obtain ⟨floor,hFloor⟩ := hShape.lower
    obtain ⟨z,hz,hCenter⟩ := exists_frontier_on_frame_vertical (G.open_fluid t) hShape.upper hFloor 0
    have hzRoot : z ∈ Root := by
      rw [centeredAttenuationRootCylinder_eq]
      change dropLast z ∈ Q
      rw [hCenter]
      intro j
      norm_num
    have hR := centeredFrontier_inter_root_subset_aperture hηb
      (fun _ hp => G.centered_frontier_thin_from_global_lower hη t hBase hThin hp) ⟨hz,hzRoot⟩
    have hCoord (j : Fin (n+1)) : z j.castSucc = 0 := by
      change dropLast z j = 0
      simp [hCenter]
    exact ⟨z, ⟨hz,hAp ▸ hR⟩, fun j => by simp [pyramidWallGap,hCoord]⟩

theorem centeredRootMeasure_eq_return (t : X) {η b K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b)
    (hBase : G.base = upperHalfSpace (n+1))
    (hThin : G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    G.centeredRootMeasure t =
      normalizeOn (planarEntranceMeasure (G.open_fluid t)) (doublePyramidRoot (G.fluid t) 0 1 b) := by
  obtain ⟨floor,hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) hShape.upper hFloor
  have hEq : Root =ᵐ[planarEntranceMeasure (G.open_fluid t)] doublePyramidRoot (G.fluid t) 0 1 b := by
    filter_upwards [hFront] with z hz
    change z ∈ Root ↔ z ∈ frontier (G.fluid t) ∩ rootDoublePyramid 0 1 b
    rw [← centered_resetDoublePyramid_eq_rootDoublePyramid (hη.trans_lt hηb)]
    exact ⟨fun h => ⟨hz,centeredFrontier_inter_root_subset_aperture hηb
      (fun _ hp => G.centered_frontier_thin_from_global_lower hη t hBase hThin hp) ⟨hz,h⟩⟩,
      fun h => centeredAperture_subset_root b h.2⟩
  unfold centeredRootMeasure normalizeOn
  rw [measure_congr hEq, Measure.restrict_congr_set hEq]

universe u v

set_option maxHeartbeats 1500000 in
/-- The centered root comparison uses one pair of constants for every
parameter space, alphabet, and actual motion with the given phase bounds.
Each root law has an equivalent stationary ergodic law with the same constants. -/
theorem exists_uniform_centeredAddressPower_and_stationarity {η b K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Y : Type u} {J : Type v} [TopologicalSpace Y] [Countable J] [MeasurableSpace J]
      [MeasurableSingletonClass J] (G : ResetMotion ((n+1)+1) Y J),
      G.base = upperHalfSpace (n+1) →
      (∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) →
      (∀ t, G.CenteredFirstGeneration t b η) →
      (∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) →
      J → ∀ (root : Y → ProbabilityMeasure (ℕ → J)),
      let R := resetDoublePyramid Q b
      let μ := G.centeredRootMeasure
      (∀ t m, ∀ᵐ z ∂μ t, ∃ w : Fin m → J, z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
      (∀ t m (w : Fin m → J), (root t : Measure (ℕ → J)) (addressCylinder w) =
        μ t (G.wordBoundaryCell t R (List.ofFn w))) →
      (∀ t, AddressPowerComparison
        (root t : Measure (ℕ → J)) (root t : Measure (ℕ → J)) C θ) ∧
      ∃ π : Y → ProbabilityMeasure (ℕ → J), ∀ t,
        Ergodic (addressShift 1) (π t : Measure (ℕ → J)) ∧
        AddressPowerComparison (π t : Measure (ℕ → J)) (root t : Measure (ℕ → J)) C θ ∧
        (π t : Measure (ℕ → J)) ≪ (root t : Measure (ℕ → J)) ∧
        (root t : Measure (ℕ → J)) ≪ (π t : Measure (ℕ → J)) := by
  obtain ⟨C,θ,_,hθ,hθ₁,hCompare⟩ :=
    uniform_phase_aperture_power_comparison_similarity (n+1) (Nat.succ_pos n)
      hK hM hτ hτK hη hηb (show 0 < (1/2:ℝ) by norm_num)
  have hC₁ : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨max 1 C,θ,hC₁,hθ,hθ₁,?_⟩
  intro Y J _ _ _ _ G hBase hThin hLayout hShape a₀ root R μ hCover hLaw
  have hb := hη.trans_lt hηb
  let o : Ambient ((n+1)+1) := 0
  have hR : R = rootDoublePyramid o 1 b := centered_resetDoublePyramid_eq_rootDoublePyramid hb
  have hROpen : IsOpen R := isOpen_resetDoublePyramid _ _
  obtain ⟨D,hD,hDiam⟩ := centeredAperture_bounded (n := n) hb
  have hAll : ∀ t, AddressPowerComparison
      (root t : Measure (ℕ → J)) (root t : Measure (ℕ → J)) (max 1 C) θ := by
    intro t
    have hChild := (hLayout t).wordMap_subset G
    let cells := G.nestedWordBoundaryCells t hROpen hD hDiam hChild
      ((hLayout t).wordMap_disjoint G) (hCover t)
    have hNorm := G.centeredRootMeasure_eq_return t hη hηb hBase (hThin t) (hShape t)
    let m₀ := planarEntranceMeasure (G.open_fluid t)
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have hFin : m₀ Root < ∞ := frameCylinder_planarFlux_lt_top (G.open_fluid t) (hShape t).upper
      (H := -floor) (by simpa only [neg_neg] using hFloor) _
    have hPos : 0 < m₀ Root := by
      by_contra! hh
      have h := centeredRoot_planar_flux_pos (G.open_fluid t) (hShape t) hK hM hτ hτK
      have hn : m₀ Root = 0 := le_antisymm hh bot_le
      change 0 < (m₀ Root).toReal at h
      simp [hn] at h
    have : IsProbabilityMeasure (μ t) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
    have : IsProbabilityMeasure (cells.addressLaw a₀) := cells.addressLaw_isProbabilityMeasure a₀
    have hRootEq : (root t : Measure (ℕ → J)) = cells.addressLaw a₀ := by
      apply addressLaw_eq_of_cylinder_eq
      intro m w
      rw [hLaw, cells.addressLaw_cylinder_eq_cell]
      rfl
    have hPower : AddressPowerComparison (cells.addressLaw a₀) (cells.addressLaw a₀) C θ := by
      apply cells.addressPowerComparison_of_aperture_charts (Y := Ambient ((n+1)+1)) a₀ _
      intro m w hw
      let v := List.ofFn w
      have hv : 0 < G.siteWidth t v := by
        by_contra hNot
        have hEmpty : cells.cell m w = ∅ := by
          change G.wordBoundaryCell t R v = ∅
          simp [wordBoundaryCell, wordAperture, hNot]
        rw [cells.addressLaw_cylinder_eq_cell, hEmpty, measure_empty] at hw
        exact hw rfl
      let e := G.wordSimilarity t v hv
      let F := chartDoublePyramidRoot (G.fluid t) e o b
      let B := doublePyramidRoot (G.fluid t) o 1 b
      have hCell : cells.cell m w = F := by
        change G.wordBoundaryCell t R v = _
        rw [wordBoundaryCell, G.wordAperture_eq_image t R v hv, hR]
        rfl
      have hSub : F ⊆ B := by
        rw [← hCell]
        change frontier (G.fluid t) ∩ G.wordAperture t R v ⊆
          frontier (G.fluid t) ∩ rootDoublePyramid o 1 b
        rw [← hR]
        exact inter_subset_inter_right _ (G.wordAperture_subset t R hChild v)
      have hBSub : B ⊆ Root := inter_subset_right.trans (hR ▸ centeredAperture_subset_root b)
      have hMeas : MeasurableSet F := isClosed_frontier.measurableSet.inter
        (e.isOpenMap _ (isOpen_rootDoublePyramid o 1 b)).measurableSet
      have hNorm' : μ t = normalizeOn m₀ B := hNorm
      have hCond : normalizeOn (μ t) (cells.cell m w) = normalizeOn m₀ F := by
        rw [hCell,hNorm']
        exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot _ _ _ _)
          hMeas (measure_ne_top_of_subset hBSub hFin.ne) hSub (Eventually.of_forall fun _ => Iff.rfl)
      have hAgree := G.fluid_word_agrees_of_first_generation t R ((hLayout t).cap_subset G) hChild
        ((hLayout t).wordMap_disjoint G) ((hLayout t).wordMap_flat G) v hv
      have hThin' := G.centeredThinCenter_for_return t hη hηb hBase (hThin t) (hShape t)
      obtain ⟨hFor,hBack⟩ := hCompare (G.open_fluid t) (G.open_fluid t) (hShape t) (hShape t)
        o (G.wordMap t v 0) hv (G.wordTurn v) (hR ▸ hAgree) hThin'.1 hThin'.2
      refine ⟨(normalizeOn m₀ F).map e.symm, normalizeOn m₀ B, cells.encode a₀,
        cells.measurable_encode a₀, hFor, hBack, ?_, ?_⟩
      · have hLabel := cells.ae_addressShift_encode_eq_encode_chartSymm a₀ w e.toMeasurableEquiv
          (fun k z => by
            change G.wordBoundaryCell t R (List.ofFn (Fin.addCases w z))
              =ᵐ[_] e '' G.wordBoundaryCell t R (List.ofFn z)
            have he : List.ofFn (Fin.addCases w z) = v ++ List.ofFn z := List.ofFn_fin_append w z
            rw [he, G.wordBoundaryCell_append_of_agreement t hROpen hChild v (List.ofFn z) hv hAgree])
        rw [hCond] at hLabel
        rw [hCond, Measure.map_map (cells.measurable_encode a₀) e.symm.measurable]
        exact Measure.map_congr hLabel
      · exact congrArg (fun μ' => μ'.map (cells.encode a₀)) hNorm

    intro m w hm A hA
    rw [hRootEq] at hm ⊢
    obtain ⟨h₁,h₂⟩ := hPower m w hm A hA
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (measureReal_nonneg) _)),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (measureReal_nonneg) _))⟩
  exact ⟨hAll, exists_stationary_addressFamily_of_uniform_prefix_power root hC₁ hθ hAll⟩

/-- The observed world law has the same uniform comparison and stationary
law. The constants use the comparison aperture `B` and apply for any
narrower coverage aperture between the thinness bound and `B`. -/
theorem exists_uniform_centeredWorldAddressPower_and_stationarity {η B K M τ : ℝ}
    (hη : 0 ≤ η) (hηB : η < B)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {b : ℝ} {Y : Type u} {J : Type v} [TopologicalSpace Y] [Countable J]
      [MeasurableSpace J] [MeasurableSingletonClass J] (G : ResetMotion ((n+1)+1) Y J),
      η < b → b ≤ B →
      G.base = upperHalfSpace (n+1) →
      (∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) →
      (∀ t, G.CenteredFirstGeneration t B η) →
      (∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) →
      J → ∀ (root : Y → ProbabilityMeasure (ℕ → J)),
      (∀ t m, ∀ᵐ z ∂G.centeredWorldRootMeasure t, ∃ w : Fin m → J,
        z ∈ G.centeredWorldBoundaryCell t b (List.ofFn w)) →
      (∀ t m (w : Fin m → J), (root t : Measure (ℕ → J)) (addressCylinder w) =
        G.centeredWorldRootMeasure t (G.centeredWorldBoundaryCell t B (List.ofFn w))) →
      (∀ t, AddressPowerComparison
        (root t : Measure (ℕ → J)) (root t : Measure (ℕ → J)) C θ) ∧
      ∃ π : Y → ProbabilityMeasure (ℕ → J), ∀ t,
        Ergodic (addressShift 1) (π t : Measure (ℕ → J)) ∧
        AddressPowerComparison (π t : Measure (ℕ → J)) (root t : Measure (ℕ → J)) C θ ∧
        (π t : Measure (ℕ → J)) ≪ (root t : Measure (ℕ → J)) ∧
        (root t : Measure (ℕ → J)) ≪ (π t : Measure (ℕ → J)) := by
  obtain ⟨C,θ,hC,hθ,hθ₁,hUniform⟩ :=
    exists_uniform_centeredAddressPower_and_stationarity (n := n) hη hηB hK hM hτ hτK
  refine ⟨C,θ,hC,hθ,hθ₁,?_⟩
  intro b Y J _ _ _ _ G hηb hbB hBase hThin hLayout hShape a₀ root hCover hMass
  refine hUniform G hBase hThin hLayout hShape a₀ root ?_
    (fun t m w => (hMass t m w).trans (G.centeredWorldRootMeasure_boundaryCell t B _))
  intro t m
  have hc := hCover t m
  rw [← G.centeredRootMeasure_map_midpoint] at hc
  have hCentered := (T).measurableEmbedding.ae_map_iff.mp hc
  filter_upwards [hCentered] with z hz
  obtain ⟨w,hw⟩ := hz
  rw [← G.image_centeredWordBoundaryCell] at hw
  have hIn := (T).injective.mem_set_image.mp hw
  refine ⟨w,?_⟩
  have hAgree := G.fluid_word_agrees_of_first_generation t _ ((hLayout t).cap_subset G)
    ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G) ((hLayout t).wordMap_flat G) (List.ofFn w)
  rw [← G.centered_word_cells_eq_shrunk hη hηb hbB t (List.ofFn w) hBase (hThin t) hAgree]
  exact hIn

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Both directions of conditional power comparison hold before translation.
The same numeric coefficient therefore controls the unchanged world clock law. -/
theorem uniform_centeredAddressPowerComparison {η b K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t b η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I)) :
    let R := resetDoublePyramid Q b
    let μ := G.centeredRootMeasure
    (∀ t m, ∀ᵐ z ∂μ t, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    (∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      μ t (G.wordBoundaryCell t R (List.ofFn w))) →
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ t,
      AddressPowerComparison (root t : Measure (ℕ → I)) (root t : Measure (ℕ → I)) C θ := by
  intro R μ hCover hLaw
  obtain ⟨C,θ,hC,hθ,hθ₁,hUniform⟩ :=
    exists_uniform_centeredAddressPower_and_stationarity (n := n) hη hηb hK hM hτ hτK
  exact ⟨C,θ,hC,hθ,hθ₁,(hUniform G hBase hThin hLayout hShape a₀ root hCover hLaw).1⟩

/-- Prefix power comparison can be obtained directly from the translated
boundary-cell masses and coverage of a possibly narrower world aperture. -/
theorem uniform_centeredWorldAddressPowerComparison {η b B K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hbB : b ≤ B) (hBase : G.base = upperHalfSpace (n+1))
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t B η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I))
    (hCover : ∀ t m, ∀ᵐ z ∂G.centeredWorldRootMeasure t, ∃ w : Fin m → I,
      z ∈ G.centeredWorldBoundaryCell t b (List.ofFn w))
    (hMass : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      G.centeredWorldRootMeasure t (G.centeredWorldBoundaryCell t B (List.ofFn w))) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ t,
      AddressPowerComparison (root t : Measure (ℕ → I)) (root t : Measure (ℕ → I)) C θ := by
  obtain ⟨C,θ,hC,hθ,hθ₁,hUniform⟩ :=
    exists_uniform_centeredWorldAddressPower_and_stationarity (n := n) hη (hηb.trans_le hbB)
      hK hM hτ hτK
  exact ⟨C,θ,hC,hθ,hθ₁,(hUniform G hηb hbB hBase hThin hLayout hShape a₀ root hCover hMass).1⟩

end ResetMotion

end

end ABG5
