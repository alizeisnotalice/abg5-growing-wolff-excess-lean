module

public import ABG5.HighSeedRepeatedGeometry
public import ABG5.HighSeedTunableCollarWitness
public import ABG5.NormalWitnessReset

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Filter Harmonic Metric Set
open scoped Topology

noncomputable section

/-- The marked first-level shadow also controls the actual repeated
phase in the three translated witness windows. -/
theorem initialTunableRepeat_witness_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {l c r s b η : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hRoom : b*s ≤ NormalWitness.windowRadius r/2)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) {I : Type*} (G : ResetMotion 3 Unit I)
    (P : InitialMarkedRepeat (initialArray B hl (tunableCollarWitness c r) σ flip m) G b η s)
    (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r/2)) :
    let u := x + planeEmbed (collarCenter c)
    let p := NormalWitness.panelLinear (1/16) i (x - NormalWitness.panelCenter (1/16) r 0 i)
    (0 < p → u ∈ G.fluid ()) ∧ (u ∈ closure (G.fluid ()) → -(1+1/16)*(b*s) ≤ p) := by
  intro u p
  let F := initialArray B hl (tunableCollarWitness c r) σ flip m
  let T := Homeomorph.addRight (planeEmbed (collarCenter c))
  let z := NormalWitness.panelCenter (1/16) r 0 i
  let R := NormalWitness.windowRadius r
  have hR : 0 < R := by dsimp [R,NormalWitness.windowRadius]; positivity
  have hF (v : Ambient 3) (hv : v ∈ ball z R) :
      v ∈ T ⁻¹' F ↔ 0 < NormalWitness.panelLinear (1/16) i (v-z) :=
    initialArray_tunableCollarWitness_panel B hl hc hc₁ hr hrc σ flip m i hv
  have hFx := hF x (ball_subset_ball (half_le_self hR.le) hx)
  refine ⟨fun hp => P.frozen_subset_fluid (hFx.mpr hp),?_⟩
  intro hu
  have hs₀ := mul_nonneg hb hs
  have hNear : G.fluid () ⊆ cthickening (b*s) (closure F) := by
    intro v hv
    obtain ⟨y,hy,hd⟩ := P.frontier_shadow hb hs v hv
    exact mem_cthickening_of_dist_le v y _ _ hy (dist_comm v y ▸ hd)
  have hu' := closure_minimal hNear isClosed_cthickening hu
  rw [isClosed_closure.cthickening_eq_biUnion_closedBall hs₀] at hu'
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp hu'
  let v := y - planeEmbed (collarCenter c)
  have hv : v ∈ closure (T ⁻¹' F) := by
    rw [← T.preimage_closure]
    change v + planeEmbed (collarCenter c) ∈ closure F
    simpa [v] using hy
  have hd' : dist v x ≤ b*s := by
    rw [← dist_add_right v x (planeEmbed (collarCenter c)),dist_comm]
    simpa only [v,sub_add_cancel] using (mem_closedBall.mp hd)
  have hvR : v ∈ ball z R := by
    apply mem_ball.mpr
    exact (dist_triangle v x z).trans_lt (by linarith [mem_ball.mp hx])
  have hNonneg := NormalWitness.closure_panel_nonnegative hF hvR hv
  have hDiff := NormalWitness.panelLinear_dist_bound (show (0:ℝ) ≤ 1/16 by norm_num) i (v-z) (x-z)
  rw [dist_sub_right] at hDiff
  have hBound := (le_abs_self _).trans (hDiff.trans (mul_le_mul_of_nonneg_left hd' (by norm_num)))
  change -(1+1/16)*(b*s) ≤ NormalWitness.panelLinear (1/16) i (x-z)
  linarith only [hBound,hNonneg]

/-- The actual repeated frontier on the fixed inner witness windows lies
in an arbitrarily thin one-sided affine slab at large root cutoff depth. -/
theorem eventually_initialTunableRepeat_witness_frontier {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {l c r L b η : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16) (hL : 0 < L) (hb : 0 ≤ b)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {I : ℕ → Type*} (G : (m : ℕ) → ResetMotion 3 Unit (I m))
    (P : ∀ m, InitialMarkedRepeat (initialArray B hl (tunableCollarWitness c r) σ flip m)
      (G m) b η (L⁻¹*resetOctadicSide m)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ (i : Option (Fin 2)) (x : Ambient 3),
      x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r/2) →
      x + planeEmbed (collarCenter c) ∈ frontier ((G m).fluid ()) →
      NormalWitness.panelLinear (1/16) i (x - NormalWitness.panelCenter (1/16) r 0 i) ∈ Icc (-δ) 0 := by
  have hSide : Tendsto (fun m => L⁻¹*resetOctadicSide m) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ < 1)).const_mul L⁻¹
    simpa only [resetOctadicSide,mul_zero] using h
  have hBound := hSide.const_mul b
  rw [mul_zero] at hBound
  have hSmall := hBound.const_mul (1+1/16 : ℝ)
  rw [mul_zero] at hSmall
  have hWindow : 0 < NormalWitness.windowRadius r/2 := by
    unfold NormalWitness.windowRadius
    positivity
  filter_upwards [hBound.eventually_lt_const hWindow,hSmall.eventually_lt_const hδ]
    with m hRoom hError i x hx hFr
  have hs : 0 ≤ L⁻¹*resetOctadicSide m :=
    mul_nonneg (inv_nonneg.mpr hL.le) (resetOctadicSide_pos m).le
  obtain ⟨hIn,hClosure⟩ :=
    initialTunableRepeat_witness_phase B hl hc hc₁ hr hrc hb hs hRoom.le σ flip m (G m) (P m) i hx
  refine ⟨(neg_le_neg hError.le).trans ?_,le_of_not_gt ?_⟩
  · simpa only [neg_mul] using hClosure (frontier_subset_closure hFr)
  intro hp
  exact hFr.2 (((G m).open_fluid ()).interior_eq.symm ▸ hIn hp)

end
end ABG5.HighSeedReference
