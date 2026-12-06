module

public import ABG5.HighSeedRepeatedScore
public import ABG5.HighSeedTunableWindows

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- Choose the tunable witness and the collar budget before the pitch.
The actual unit reset family, with common physical terminal records,
has a strictly positive score at every chosen positive-height pole
once the cutoff depth is large enough. -/
theorem exists_initialTunableRepeated_indexed_score_budget {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (HS : HighSiteEstimates B)
    {η₀ η b C a : ℝ} (hη₀ : 0 < η₀) (hThinStrict : η₀ ≤ η) (hηb : η < 1/4) (hb : 0 ≤ b)
    (hC : 0 < C) (ha : 0 < a) :
    ∃ gain w u ρ : ℝ, 21667200125/1907769991315986 < gain ∧ 0 < w ∧ w < 1/2 ∧ 0 < u ∧ u ≤ 1/2 ∧
      0 < ρ ∧ ρ ≤ (w/2)/16 ∧ ρ ≤ 2*η₀*(w/2) ∧
      ∀ {l L : ℝ} (hl : 0 < l), l < w/2 → l/10 < η₀*(w/2) → 1 < L →
        ∀ (σ : InitialCell l (w/2) → Equiv.Perm (Fin 2))
          (flip : InitialCell l (w/2) → Fin 2 → Bool),
        let F := initialArray B hl (tunableCollarWitness (w/2) ρ) σ flip
        ∀ {J : ℕ → Type*} (G : (m : ℕ) → ResetMotion 3 Unit (J m))
          (_P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m)),
        ∀ {KU MU τU : ℝ}, 1 ≤ KU → (KU+3)*(32*KU) ≤ MU → 0 ≤ τU → τU ≤ 1/(16*KU^2) →
          (∀ m, OutwardPhaseModels 2 KU MU τU ((G m).fluid ())) →
        ∀ (pole : ℕ → Ambient 3), (∀ m, pole m ∈ upperHalfSpace 2) →
        ∀ {I : ℕ → Type*} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
          [∀ m, MeasurableSingletonClass (I m)],
          ∀ (S : OctadicIndexedSweptCoding (n := 1) I (fun m => planarEntranceMeasure ((G m).open_fluid ()))
            initialRootAperture L C a b),
            InitialIndexedRepeatTerminalRecords (fun m => (G m).open_fluid ()) S →
            ∀ᶠ m in atTop, gain < wolff ((G m).fluid ()) (pole m) := by
  have hη : 0 < η := hη₀.trans_le hThinStrict
  obtain ⟨K,hK,hGeom⟩ := exists_sweepPredecessorGeometry B
  let K' := max 8 K
  have h₈ : 8 ≤ K' := le_max_left _ _
  have h₃ : 3 ≤ K' := by linarith
  have hGeom' : SweepPredecessorGeometry (motion B) () K' (1/10) :=
    ⟨hGeom.upper_base,hGeom.depth,fun m =>
      (hGeom.uniform_cutoff m).mono_constant (by linarith) (le_max_right _ _)⟩
  obtain ⟨d,Λ,hd,hΛ,hGrid⟩ := exists_initialArray_grid_concentration B HS h₃ hGeom'
  let loss := (d-2)/2
  have hLoss : 0 < loss := by dsimp [loss]; linarith
  have hd₂ : 2 < d := by linarith
  obtain ⟨cut,ε,hcut,_,hD,hε,_,hFactor,hTarget⟩ :=
    exists_octadic_list_loss_parameters (D := d) (C := C) (by linarith) zero_lt_one hLoss ha
  let K₀ := 80*K'^2
  let M₀ := (K₀+3)*(32*K₀)
  have hK₀ : 1 ≤ K₀ := by dsimp [K₀]; nlinarith
  have hτK₀ : (0:ℝ) ≤ 1/(16*K₀^2) := by positivity
  obtain ⟨q,_,hq,_,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass hK₀ (le_refl M₀)
    (le_refl (0:ℝ)) hτK₀ hη.le hηb 0 (by norm_num : (0:ℝ) < 1)
  obtain ⟨s,hs,hTransfer⟩ := exists_initialMarkedRepeat_root_list_budget hK₀ (le_refl M₀)
    (le_refl (0:ℝ)) hτK₀ hη.le hηb hb hq (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ,hδ,hδs⟩ := exists_between hs
  obtain ⟨w,u,hw,hw₁,hu,hu₁,hDiscard⟩ := exists_tunableInitialDiscard_planar_flux_lt B hδ
  have hc : 0 < w/2 := by positivity
  have hc₁ : w/2 ≤ 1/4 := by linarith
  obtain ⟨ρ,hρ,hρc,hρFit,_⟩ := exists_tunableCollarWitness_thin_root hc hc₁ hη₀
  refine ⟨d-loss-2,w,u,ρ,by dsimp [loss]; linarith only [hd],hw,hw₁,hu,hu₁,hρ,hρc,hρFit,?_⟩
  intro l L hl hlw hPitch hL σ flip F J G P KU MU τU hKU hMU hτU hτKU hPhaseU pole hPole I _ _ _ S T
  have hL₀ := zero_lt_one.trans hL
  have hl₁ : l ≤ 1 := by linarith
  let hF m := isOpen_initialArray B hl (tunableCollarWitness_uniform (w/2) ρ).isOpen σ flip m
  have hSupp x (hx : x ∈ tunableCollarWitness (w/2) ρ \ upperHalfSpace 2) :=
    (tunableCollarWitness_support_and_depth hc hc₁ hρ hρc hx).1
  have hDepth x (hx : x ∈ tunableCollarWitness (w/2) ρ \ upperHalfSpace 2) :=
    (tunableCollarWitness_support_and_depth hc hc₁ hρ hρc hx).2.2
  have hFloor : ∀ z ∈ tunableCollarWitness (w/2) ρ, -(1/10) ≤ planarHeight z := by
    intro z hz
    linarith [tunableCollarWitness_floor hρ.le hz]
  have hW := (tunableCollarWitness_uniform (w/2) ρ).mono_constant (by norm_num) h₈
  have hUpper := tunableCollarWitness_upper (w/2) ρ hρ.le
  have hThin (m : ℕ) : F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η :=
    (initialArray_tunableCollarWitness_thin_root B hl hc hc₁ hρ hρc hη.le
      (hρFit.trans (mul_le_mul_of_nonneg_right (by linarith) hc.le))
      (hPitch.trans_le (mul_le_mul_of_nonneg_right hThinStrict hc.le))
      σ flip m).trans (unitResetDoublePyramid_subset_closedThin hη)
  have hPhase (m : ℕ) : OutwardPhaseModels 2 K₀ M₀ 0 (F m) :=
    initialArray_outwardPhaseModels B hl h₃ (le_refl M₀) (le_refl _) hτK₀ hGeom'
      (by linarith : l/10 ≤ 1/10) hUpper hSupp hDepth hFloor hW σ flip m
  have hLower m : ∀ z ∈ F m, -(η/2) ≤ planarHeight z := fun z hz =>
    (P m).fluid_floor hη.le (hThin m) z ((P m).frozen_subset_fluid hz)
  have hRoot m : (q : ENNReal) ≤ planarEntranceMeasure (hF m) initialRootAperture :=
    (hMass (hF m) (hPhase m) (hLower m)).1
  obtain ⟨r,hr,_,W,hWinst,i,x,hAnc,hCover⟩ := exists_tunableInitialArray_retained_windows B hl hl₁
    hc hc₁ hρ hρc (w := w) (Λ := Λ) hu hu₁ (by linarith) σ flip
  let _ := hWinst
  let E m := initialDiscard (F m) l (w/2) w u
  have hCheck m : (initialRootAperture ∩ frontier (F m)) \ E m ⊆
      ⋃ j, (F m)ᶜ ∩ ball (x m j) (r/2) := by
    intro y hy
    exact hCover m ⟨⟨hy.1.2,hy.1.1⟩,hy.2⟩
  let D := d-cut
  have hAbs := hGrid hl (H := 1/10) (s := r) (u := r) (R := 15) (by linarith)
    (by norm_num) (by norm_num) hr le_rfl hL₀ hW hUpper hSupp hDepth hFloor σ flip i
    x (fun _ _ => r) (fun m j => (hAnc m j).1) (fun m j => (hAnc m j).2.1)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) (fun m j => (hAnc m j).2.2)
    (fun _ => initialRootAperture) E hCheck (D := D) (by dsimp [D]; linarith) (2^3*3^3) hδs
    (Eventually.of_forall fun m => (hDiscard hl hlw hρ hρc σ flip m).le)
  have hAbs' : ∀ᶠ m in atTop, ∀ V : Finset (Grid 3),
      V.card ≤ (octadicListLength L D m*2^3)*3^3 →
        planarEntranceMeasure (hF m) (initialRootAperture ∩ cellEvent (octadicCoarseSide L m) V) ≤ s := by
    filter_upwards [hAbs] with m hm V hV
    exact (hm V (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hV)).le
  have hRep := (hTransfer hL₀ F G hF P hPhase hThin hRoot (fun m => octadicListLength L D m*2^3) hAbs').2
  exact eventually_initialMarkedRepeat_wolff_gt_of_indexed_recorded_grid F G hL hb hη.le hηb
    hKU hMU hτU hτKU hC ha P hThin hPhaseU pole hPole S T hD hε.le hFactor hTarget
    (hRep.mono fun _ hm V hV => (hm V hV).le)

/-- Fixed-alphabet specialization of the tunable initial score budget. -/
theorem exists_initialTunableRepeated_score_budget {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (HS : HighSiteEstimates B)
    {η₀ η b C a : ℝ} (hη₀ : 0 < η₀) (hThinStrict : η₀ ≤ η) (hηb : η < 1/4) (hb : 0 ≤ b)
    (hC : 0 < C) (ha : 0 < a) :
    ∃ gain w u ρ : ℝ, 21667200125/1907769991315986 < gain ∧ 0 < w ∧ w < 1/2 ∧ 0 < u ∧ u ≤ 1/2 ∧
      0 < ρ ∧ ρ ≤ (w/2)/16 ∧ ρ ≤ 2*η₀*(w/2) ∧
      ∀ {l L : ℝ} (hl : 0 < l), l < w/2 → l/10 < η₀*(w/2) → 1 < L →
        ∀ (σ : InitialCell l (w/2) → Equiv.Perm (Fin 2))
          (flip : InitialCell l (w/2) → Fin 2 → Bool),
        let F := initialArray B hl (tunableCollarWitness (w/2) ρ) σ flip
        ∀ {J : ℕ → Type*} (G : (m : ℕ) → ResetMotion 3 Unit (J m))
          (_P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m)),
        ∀ {KU MU τU : ℝ}, 1 ≤ KU → (KU+3)*(32*KU) ≤ MU → 0 ≤ τU → τU ≤ 1/(16*KU^2) →
          (∀ m, OutwardPhaseModels 2 KU MU τU ((G m).fluid ())) →
        ∀ (pole : ℕ → Ambient 3), (∀ m, pole m ∈ upperHalfSpace 2) →
        ∀ {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I],
          ∀ (S : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure ((G m).open_fluid ()))
            initialRootAperture L C a b),
            InitialRepeatTerminalRecords (fun m => (G m).open_fluid ()) S →
            ∀ᶠ m in atTop, gain < wolff ((G m).fluid ()) (pole m) := by
  obtain ⟨gain,w,u,ρ,hGain,hw,hw₁,hu,hu₁,hρ,hρc,hρFit,hScore⟩ :=
    exists_initialTunableRepeated_indexed_score_budget B HS hη₀ hThinStrict hηb hb hC ha
  refine ⟨gain,w,u,ρ,hGain,hw,hw₁,hu,hu₁,hρ,hρc,hρFit,?_⟩
  intro l L hl hlw hPitch hL σ flip F J G P KU MU τU hKU hMU hτU hτKU hPhaseU pole hPole I _ _ _ S T
  exact hScore hl hlw hPitch hL σ flip G P hKU hMU hτU hτKU hPhaseU pole hPole S.toIndexed T.toIndexed

end
end ABG5.HighSeedReference
