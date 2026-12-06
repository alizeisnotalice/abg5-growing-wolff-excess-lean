module

public import ABG5.HighSeedMaximalPhysicalScore
public import ABG5.HighSeedActualIndexedCoding

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout Filter Harmonic MeasureTheory Metric Set
open scoped NNReal Topology

noncomputable section

/-- Each literal repeated witness window contains a boundary companion
once its physical first-letter widths are sufficiently short. -/
theorem initialTunableRepeat_witness_companion {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {l c r s b η : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hSmall : (1+1/16)*(b*s) < NormalWitness.windowRadius r/8)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) {I : Type*} (G : ResetMotion 3 Unit I)
    (P : InitialMarkedRepeat (initialArray B hl (tunableCollarWitness c r) σ flip m) G b η s)
    (i : Option (Fin 2)) :
    ∃ x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r/4),
      x + planeEmbed (collarCenter c) ∈ frontier (G.fluid ()) := by
  let R := NormalWitness.windowRadius r
  let z := NormalWitness.panelCenter (1/16) r 0 i
  let T := Homeomorph.addRight (planeEmbed (collarCenter c))
  let D := T ⁻¹' G.fluid ()
  let u := z+(R/8) • NormalWitness.verticalUnit 2
  let v := z-(R/8) • NormalWitness.verticalUnit 2
  have hR : 0 < R := by dsimp [R,NormalWitness.windowRadius]; positivity
  have hRoom : b*s ≤ R/2 := by nlinarith [mul_nonneg hb hs]
  have hDist (k : ℝ) : dist (z+k • NormalWitness.verticalUnit 2) z = |k| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,NormalWitness.norm_verticalUnit,mul_one,Real.norm_eq_abs]
  have hu : u ∈ ball z (R/4) := by
    rw [mem_ball,show u = z+(R/8) • NormalWitness.verticalUnit 2 from rfl,hDist,abs_of_pos (by positivity)]
    linarith
  have hv : v ∈ ball z (R/4) := by
    rw [mem_ball,show v = z-(R/8) • NormalWitness.verticalUnit 2 from rfl,
      sub_eq_add_neg,← neg_smul,hDist,abs_neg,abs_of_pos (by positivity)]
    linarith
  have hSub : ball z (R/4) ⊆ ball z (R/2) := ball_subset_ball (by linarith)
  have huL : NormalWitness.panelLinear (1/16) i (u-z) = R/8 := by
    simp [u,NormalWitness.panelLinear_verticalUnit]
  have hvL : NormalWitness.panelLinear (1/16) i (v-z) = -(R/8) := by
    rw [show v-z = -((R/8) • NormalWitness.verticalUnit 2) by dsimp [v]; abel]
    simp [NormalWitness.panelLinear_verticalUnit]
  have huD : u ∈ D := (initialTunableRepeat_witness_phase B hl hc hc₁ hr hrc hb hs hRoom
    σ flip m G P i (hSub hu)).1 (huL.symm ▸ (by positivity : 0 < R/8))
  have hvD : v ∉ D := by
    intro h
    have hh := (initialTunableRepeat_witness_phase B hl hc hc₁ hr hrc hb hs hRoom
      σ flip m G P i (hSub hv)).2 (subset_closure h)
    change -(1+1/16)*(b*s) ≤ NormalWitness.panelLinear (1/16) i (v-z) at hh
    rw [hvL] at hh
    linarith only [hSmall,hh]
  let W := ball z (R/4)
  let val : W → Ambient 3 := Subtype.val
  have _ : PreconnectedSpace W := Subtype.preconnectedSpace (convex_ball z (R/4)).isPreconnected
  have hne : (val ⁻¹' D).Nonempty := ⟨⟨u,hu⟩,huD⟩
  have hnot : val ⁻¹' D ≠ univ := fun he => hvD (show (⟨v,hv⟩ : W) ∈ val ⁻¹' D from he.symm ▸ mem_univ _)
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨hne,hnot⟩
  rw [← isOpen_ball.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
    ← T.preimage_frontier] at hp
  exact ⟨p,p.property,hp⟩

/-- The full-amplitude starting motion for the G26 sweep, with the
actual seed geometry and finite-pole law kept together. -/
structure G26PositiveInitialSeed {t : Ambient 2 → ℝ} (B : GeneratorBounds t) where
  collar : ℝ
  collar_pos : 0 < collar
  collar_le : collar ≤ 1/4
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ collar/16
  q : ℕ
  q_pos : 0 < q
  pitch_le : resetOctadicSide q < collar
  signs : InitialCell (resetOctadicSide q) collar → Equiv.Perm (Fin 2)
  flips : InitialCell (resetOctadicSide q) collar → Fin 2 → Bool
  depth : ℕ
  A : ℝ
  b : ℝ
  η : ℝ
  K : ℝ
  M : ℝ
  τ : ℝ
  phase_K_ge : 3 ≤ K
  aperture_eq : b = 1/10
  thin_pos : 0 < η
  thin_lt : 2*η < b
  root : InitialMaximalRepeat
    (initialArray B (resetOctadicSide_pos q) (tunableCollarWitness collar radius) signs flips depth)
    A b η K M τ (q+depth)
  pole : Ambient 3
  pole_upper : pole ∈ upperHalfSpace 2
  score : 21667200125/1907769991315986 < wolff (root.motion.fluid ()) pole
  rate : ℝ≥0
  aperture_mass : harmonicMeasure (root.motion.fluid ()) pole initialRootAperture ≠ 0
  law : let μ := harmonicApertureMeasure (root.motion.fluid ()) pole initialRootAperture
    ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (rate : ℝ))
  rate_eq : wolff (root.motion.fluid ()) pole = max 0 ((rate : ℝ)-2)
  witness_companion : ∀ i : Option (Fin 2),
    ∃ x ∈ ball (NormalWitness.panelCenter (1/16) radius 0 i) (NormalWitness.windowRadius radius/4),
      x + planeEmbed (collarCenter collar) ∈ frontier (root.motion.fluid ())
  witness_slab : ∀ (i : Option (Fin 2)) (x : Ambient 3),
    x ∈ ball (NormalWitness.panelCenter (1/16) radius 0 i) (NormalWitness.windowRadius radius/2) →
    x + planeEmbed (collarCenter collar) ∈ frontier (root.motion.fluid ()) →
    NormalWitness.panelLinear (1/16) i (x - NormalWitness.panelCenter (1/16) radius 0 i) ∈
      Icc (-(radius/1000)) 0

/-- The actual positive initial seed, assuming the signed estimates of
the physical ABG4 generator. The root law and terminal records are
derived on the same saturated signed atlas. -/
theorem exists_g26PositiveInitialSeed_of_eventual_depth {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (HS : HighSiteEstimates B) (P : ℝ → ℝ → ℕ → ℕ → Prop)
    (hDepth : ∀ r η q, 0 < r → 0 < η → 0 < q → ∀ᶠ m in atTop, P r η q m) :
    ∃ s : G26PositiveInitialSeed B, P s.radius s.η s.q s.depth := by
  classical
  obtain ⟨K,M,τ,A,b,η,η₀,hK,hM,hτ,hτK,hA,hb,hη₀,hη₀η,hηb,hBudget⟩ :=
    exists_initialTunableMaximal_indexed_score_budget B HS
  have hη := hη₀.trans hη₀η
  have hb₀ : 0 < b := by linarith
  have hb₁ : b ≤ 1/4 := by linarith
  have hK₁ : 1 ≤ K := by linarith
  obtain ⟨C,a,hC,ha,_,hPrefix⟩ := exists_uniform_initialIndexedRoot_prefixPower.{0}
    hη.le (by linarith) hb₁ hK₁ hM hτ hτK
  obtain ⟨gain,w,u,r,hGain,hw,hw₁,_,_,hr,hrc,hBuild⟩ := hBudget hC ha
  let c := w/2
  have hc : 0 < c := half_pos hw
  have hc₁ : c ≤ 1/4 := by dsimp [c]; linarith
  have hShrinks : Tendsto resetOctadicSide atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (hShrinks.eventually_lt_const (lt_min hc (show 0 < η₀*c by positivity)))
  let q := n+1
  have hq : 0 < q := Nat.succ_pos _
  let l := resetOctadicSide q
  have hl : 0 < l := resetOctadicSide_pos q
  have hlc : l < c := (hn q (Nat.le_succ n)).trans_le (min_le_left _ _)
  have hl₁ : l ≤ 1 := by linarith
  have hPitch : l/10 < η₀*c := by
    have hStrong := (hn q (Nat.le_succ n)).trans_le (min_le_right c (η₀*c))
    linarith
  let σ : InitialCell l c → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _
  let flip : InitialCell l c → Fin 2 → Bool := fun _ _ => false
  let F := initialArray B hl (tunableCollarWitness c r) σ flip
  obtain ⟨H,hScore⟩ := hBuild hl hlc hPitch σ flip q hq
  let G m := (H m).motion
  let Labels m := (H m).panels
  let chart m := (H m).chart
  let I m := InitialPhysicalSite (chart m) A (q+m)
  let seam m := terminalSeam (H m).test
  let _ : ∀ m, Countable (Labels m) := fun m => @Finite.to_countable (Labels m) (H m).panels_finite
  let _ : ∀ m, MeasurableSpace (I m) := fun _ => ⊤
  let _ : ∀ m, MeasurableSingletonClass (I m) :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hWidth m : resetOctadicSide (q+m) = ((8:ℝ)^q)⁻¹*resetOctadicSide m := by
    simp only [resetOctadicSide,pow_add,inv_pow]
  have hLayout m : InitialMarkedRepeat (F m) (G m) b η (((8:ℝ)^q)⁻¹*resetOctadicSide m) :=
    hWidth m ▸ (H m).layout
  have hMarked m i : (chart m i).physicalPatch ⊆ frontier (F m) ∩ closedThinPyramid 0 1 η := by
    have hOp : IsOpen (F m) :=
      isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m
    have hUpper : upperHalfSpace 2 ⊆ F m := calc
      upperHalfSpace 2 = (G m).base := (H m).layout.base_eq.symm
      _ ⊆ (G m).base ∪ (G m).piece () [] := subset_union_left
      _ = F m := (H m).layout.frozen_eq
    exact fun x hx => ⟨((H m).chart_patch i hx).1,
      root_frontier_thin_of_lower_part hOp hUpper hη.le
        (H m).frozen_thin ((H m).chart_patch i hx)⟩
  obtain ⟨S,hDep,hSide,hPlaced,_,_,_⟩ := exists_initialAtlas_indexedCoding B hl hl₁ hc hc₁ hr hrc
    hA hη hηb hb₁ hK₁ hM hτ hτK hC ha hPrefix (affine_tunableCollarWitness c r) σ flip
    (chart := chart) seam G hLayout (fun m => (H m).marked) (fun m => (H m).mounted)
    (fun m => (H m).frozen_thin) (fun m => (H m).phase) (fun m => (H m).chart_cover)
    hMarked (fun m => (H m).chart_nonflat) (fun m => (H m).literal)
  let p := horizontalLayer 1 (0 : Ambient 2)
  have hp : p ∈ upperHalfSpace 2 := by norm_num [p,upperHalfSpace,planarHeight]
  have hScore' := hScore (fun _ => p) (fun _ => hp) S (fun _ i => i)
    hDep (fun m i => (hSide m i).symm) hPlaced (by positivity : 0 < r/1000)
  have hCutoff : Tendsto (fun m => resetOctadicSide (q+m)) atTop (𝓝 0) := by
    simpa only [hWidth,mul_zero] using hShrinks.const_mul (((8:ℝ)^q)⁻¹)
  have hScaled : Tendsto (fun m => (1+1/16)*(b*resetOctadicSide (q+m))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hCutoff.const_mul b).const_mul (1+1/16:ℝ)
  have hRoom : 0 < NormalWitness.windowRadius r/8 := by unfold NormalWitness.windowRadius; positivity
  obtain ⟨m,⟨⟨hm,⟨d,_,hMass,hRate,hEq⟩,hSlab⟩,hSmall⟩,hExtra⟩ :=
    ((hScore'.and (hScaled.eventually_lt_const hRoom)).and (hDepth r η q hr hη hq)).exists
  refine ⟨⟨c,hc,hc₁,r,hr,hrc,q,hq,hlc,σ,flip,m,A,b,η,K,M,τ,hK,hb,hη,hηb,H m,p,hp,
    hGain.trans hm,d,hMass,hRate,hEq,?_,hSlab⟩,hExtra⟩
  intro i
  exact initialTunableRepeat_witness_companion B hl hc hc₁ hr hrc hb₀.le
    (resetOctadicSide_pos _).le hSmall σ flip m (G m) (H m).layout i

theorem exists_g26PositiveInitialSeed {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (HS : HighSiteEstimates B) : Nonempty (G26PositiveInitialSeed B) := by
  obtain ⟨s,-⟩ := exists_g26PositiveInitialSeed_of_eventual_depth B HS (fun _ _ _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall (fun _ ↦ trivial))
  exact ⟨s⟩

end
end ABG5.HighSeedReference
