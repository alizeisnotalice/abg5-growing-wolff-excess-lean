module

public import ABG5.G26LiteralCenteredReference
public import ABG5.G26AffineRecursiveGeometry

@[expose] public section

namespace ABG5

open Filter Harmonic
open scoped Topology

/-- Fix the pure sweep and the witnessed cap parameters before choosing a
pitch or a finite cutoff. The same literal microcell array gives both phases. -/
theorem exists_g26_successor_scales
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K bOld : ℝ} (P : SweepPredecessorGeometry G u K bOld)
    (hK : 3 ≤ K) (hb : 0 ≤ bOld) (hb₁ : bOld ≤ 1/8) (hn : 0 < n)
    (hBase : FiniteAffineSet G.base) (hPrototype : FiniteAffineSet G.prototype) :
    let Kf := 8*(80*K^2)^3
    let Mf := (Kf+3)*(32*Kf)
    let τf := 1/(16*Kf^2)
    ∃ (W Kn M τ η B A : ℝ) (hW : 1 ≤ W),
      3 ≤ Kn ∧ M = (Kn+3)*(32*Kn) ∧ τ = 1/(16*Kn^2) ∧
      0 < B ∧ B < η ∧ η ≤ 1/8 ∧ 0 < A ∧
      2*(4*η*(1+1)/(1-η)) ≤ 1 ∧ (4*η*(1+1)/(1-η))*(2*M) ≤ τ ∧
      1 ≤ ((η-B)/(1+η))*A ∧ (1+2*Kn)*(2*1) ≤ A ∧ 1 ≤ η*A ∧
      (4*((n+2:ℝ)*(bOld+1))/W)*Mf ≤ τf ∧
      ∀ (m : ℕ) {l c : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4)
        (hFit : l*((n+2:ℝ)*(bOld+1)) < B*c)
        (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l c → Fin n → Bool),
        let F := g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c
          (zero_lt_one.trans_le hW) σ flip
        let D := F.withG26Witness l c
        let cap := g26CenteredCap D B
        IsOpen D ∧ upperHalfSpace (n+1) ∪ cap = D ∧
          UniformPhaseModel (upperHalfSpace (n+1) ∪ cap) Kn ∧
          FiniteAffineSet cap ∧ FiniteAffineSet (upperHalfSpace (n+1) ∪ g26WorldCap D B) ∧
          OutwardPhaseModels (n+1) Kf Mf τf (capVerticalSwap n ⁻¹' F.domain) := by
  intro Kf Mf τf
  obtain ⟨W₀,Kn,hW₀,hKn,hCap⟩ := exists_g26_affine_frozenPrototype G u P hK hb hb₁ hn hBase hPrototype
  obtain ⟨M,τ,η,B,A,hM,hτ,hB,hBη,hηb,hA,hReset,hSmall,hCentral,hDisk,hFitA⟩ :=
    exists_g26_reset_geometry_parameters hKn (by norm_num : (0:ℝ) < 1)
  have hKf : 0 < Kf := by
    dsimp [Kf]
    positivity
  have hτf : 0 < τf := by dsimp [τf]; positivity
  let W := max W₀ (max 1 (4*((n+2:ℝ)*(bOld+1))*Mf/τf))
  have hW : 1 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hW₁ : W₀ ≤ W := le_max_left _ _
  have hRamp : (4*((n+2:ℝ)*(bOld+1))/W)*Mf ≤ τf := by
    have hBound := (div_le_iff₀ hτf).mp ((le_max_right _ _).trans (le_max_right _ _) :
      4*((n+2:ℝ)*(bOld+1))*Mf/τf ≤ W)
    rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le hW),mul_comm τf W]
    exact hBound
  have hη₈ : η ≤ 1/8 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)] at hReset
    linarith
  refine ⟨W,Kn,M,τ,η,B,A,hW,hKn,hM,hτ,hB,hBη,hη₈,hA,hReset,hSmall,hCentral,hDisk,hFitA,hRamp,?_⟩
  intro m l c hl hlc hc hFit σ flip F D cap
  obtain ⟨_,heq,hUniform,hAffine,hWorld⟩ := hCap m hl hlc hc hW₁ hB hFit σ flip
  have hModels := g26FrozenMicrocell_outwardPhaseModels G u P hK hb hb₁ hn m hl c
    (zero_lt_one.trans_le hW) hRamp σ flip
  exact ⟨F.isOpen_withG26Witness l c,heq,hUniform,hAffine,hWorld,hModels⟩

/-- The collar, ramp, cap and witness observation scales are fixed first.
A single octadic pitch satisfies all of them for every truncation depth. -/
theorem exists_g26_raise_pitch {n : ℕ} {T W B bRoot b' w rWitness : ℝ}
    (hw : 0 < w) (hB : 0 < B) (hbRoot : 0 < bRoot) (hb' : 0 < b')
    (hrWitness : 0 < rWitness) :
    ∃ q : ℕ, 0 < q ∧
      let l := g26OctadicPitch q
      l ≤ w/4 ∧ W*l ≤ w/2 ∧ l*T < B*(w/4) ∧ l*T ≤ b'*(w/4) ∧
        l*T ≤ bRoot/8 ∧ (n+2:ℝ)*(l/16) ≤ rWitness/2 := by
  have hLimit : Tendsto resetOctadicSide atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSmall (c x : ℝ) (hx : 0 < x) : ∀ᶠ q in atTop, c*resetOctadicSide q < x := by
    have h := (hLimit.const_mul c).eventually_lt_const (show c*0 < x by simpa using hx)
    exact h
  have hAll : ∀ᶠ q in atTop, 0 < q ∧
      let l := g26OctadicPitch q
      l ≤ w/4 ∧ W*l ≤ w/2 ∧ l*T < B*(w/4) ∧ l*T ≤ b'*(w/4) ∧
        l*T ≤ bRoot/8 ∧ (n+2:ℝ)*(l/16) ≤ rWitness/2 := by
    filter_upwards [eventually_ge_atTop (1:ℕ), hLimit.eventually_lt_const (show 0 < w/4 by positivity),
      hSmall W (w/2) (by positivity), hSmall T (B*(w/4)) (by positivity),
      hSmall T (b'*(w/4)) (by positivity), hSmall T (bRoot/8) (by positivity),
      hSmall ((n+2:ℝ)/16) (rWitness/2) (by positivity)] with q hq hl hW hFit hThin hAnchor hWitness
    refine ⟨by omega,hl.le,hW.le,?_,?_,?_,?_⟩
    · simpa only [mul_comm T] using hFit
    · simpa only [mul_comm T] using hThin.le
    · simpa only [mul_comm T] using hAnchor.le
    · change (n+2:ℝ)*(resetOctadicSide q/16) ≤ rWitness/2
      nlinarith only [hWitness]
  exact hAll.exists

/-- Fix the ramp threshold and cap aperture before the collar, pitch,
cutoff depth and orientations. The resulting reference retains its actual
finite-pole rate and its centered motion for the next lift. -/
theorem exists_g26_successor_references_before_pitch
    {k : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (k+3) X J) (u : X) {K b : ℝ}
    (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8)
    (hBase : FiniteAffineSet G.base) (hPrototype : FiniteAffineSet G.prototype) :
    ∃ (W₀ B : ℝ) (hW₀ : 0 < W₀), 0 < B ∧ 2*B ≤ 1/8 ∧
      ∀ (m minLevel : ℕ) (hLevel : 0 < minLevel) {l c W : ℝ}
        (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4) (hW : W₀ ≤ W)
        (hFit : l*((k+2+2:ℝ)*(b+1)) < B*c)
        (σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)))
        (flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool)
        (p : Space (k+1)), p ∈ upperHalfSpace (k+3) →
        let D := (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ (by omega : 0 < k+2)
          m hl c (hW₀.trans_le hW) σ flip).withG26Witness l c
        ∃ data : G26LiteralReferenceData (k+1) (2*B) (g26CenteredCap D B) p,
          FiniteAffineSet data.motion.base ∧ FiniteAffineSet data.motion.prototype := by
  obtain ⟨W₀,U,hW₀,hU,hCap⟩ := exists_g26_affine_frozenPrototype (n := k+2)
    G u P hK hb hb₁ (by omega) hBase hPrototype
  have hU₀ : 0 < U := by linarith
  let B := (1/(16*U^2))/(64*((U+3)*(32*U)))
  have hB : 0 < B := by dsimp [B]; positivity
  have hBsmall : B ≤ (1/(16*U^2))/(64*((U+3)*(32*U))) := le_rfl
  refine ⟨W₀,B,hW₀,hB,g26_small_cap_sweep_width_le hU hBsmall,?_⟩
  intro m minLevel hLevel l c W hl hlc hc hW hFit σ flip p hp D
  obtain ⟨_, hExact, hUniform, hAffine, _⟩ := hCap m hl hlc hc hW hB
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hFit) σ flip
  have hOpen : IsOpen D := Eq.mp (congrArg IsOpen hExact) hUniform.isOpen
  obtain ⟨data,hAffinePrototype⟩ := exists_g26_literal_centered_reference_data_of_small_affine_cap
    D hOpen hB hU hBsmall hUniform hAffine hLevel p hp
  exact ⟨data,data.base_affine,hAffinePrototype⟩

end ABG5
