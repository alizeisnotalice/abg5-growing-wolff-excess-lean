module

public import ABG5.G26AdjustedNormalWitness
public import ABG5.CenteredAttenuationPrefix

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The literal centered clock supplies the common first-width bound for
flat and central sites, and the mounted normal sum has one bound
independent of the cutoff depth and the attenuation. -/
theorem centeredAttenuationMotion_g26_clock_budgets
    {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
    {P : FixedTerminalPrototype (n+1) Sites Edges L} [Fintype Faces]
    (packing : FixedTerminalFacePacking P Faces) (hA : 0 < A)
    (q m : ℕ) (hqm : 0 < q+m)
    (cap : Set (Ambient (n+1+1))) (hOpen : IsOpen cap)
    (center : Sites → Ambient (n+1+1))
    (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1))
    {R D C : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCap : ∀ z ∈ cap, ‖z‖ ≤ R)
    (hFlat : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ D)
    (hCenter : ∀ i, ‖center i-attenuationUnitCenter (n+1)‖ ≤ C)
    (hSides : ∀ i, P.side i ∈ Icc (0:ℝ) (resetOctadicSide (q+m))) :
    let s := resetOctadicSide (q+m)
    let hs : s < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hqm.ne'
    let G := centeredAttenuationMotion packing hA (q+m) cap hOpen center turn
      hR hD hC hCap hFlat hCenter hs hSides le_rfl
    G.heightBound/(1-G.contraction) ≤ (8/7)*R ∧
      (∀ (x : Amplitude) i, G.ratio x i ≤ s) := by
  intro s hs G
  have hs' : s ≤ 1/8 := by
    change (8:ℝ)⁻¹ ^ (q+m) ≤ 1/8
    calc
      _ ≤ (8:ℝ)⁻¹ ^ (1:ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hqm
      _ = _ := by norm_num
  constructor
  · change R/(1-s) ≤ _
    have hPos : 0 < 1-s := sub_pos.mpr hs
    rw [div_le_iff₀ hPos]
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hs')]
  · intro x i
    exact (G.ratio_bounds x i).2

namespace NormalWitness

/-- A positive-width G26 word carries the independent normal tests into
any patch containing its aperture. The pullback uses the literal word
orientation and the witness homothety at the chosen attenuation. -/
theorem no_local_translation_in_g26_witness_word
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1+1) X I) (t : X)
    {l c x b δ : ℝ} (hl : 0 < l) (hx : 0 < x)
    (i₀ : Fin (n+1)) (w : List I) (hw : 0 < G.siteWidth t w)
    (hThin₁ : 2*δ < segmentTime (n+1) (l/16))
    (hThin₂ : 4*δ < (1/2)*segmentTime (n+1) (l/16))
    (hBands : WindowBands (1/2) (l/16) i₀
      (((g26WitnessChart n c hx).trans (G.wordSimilarity t w hw)) ⁻¹' frontier (G.fluid t))
      (g26WitnessChart n c hx ⁻¹' resetDoublePyramid (sweepUnitBase (n+1)) b) δ)
    {U : Set (Ambient (n+1+1))}
    (hRoom : (G.wordSimilarity t w hw) '' resetDoublePyramid (sweepUnitBase (n+1)) b ⊆ U)
    {v : Ambient (n+1+1)} (h : LocallyTranslates (frontier (G.fluid t)) U v) : v = 0 := by
  let e := g26WitnessChart n c hx
  let Q := G.wordSimilarity t w hw
  let T := e.trans Q
  let r := G.siteWidth t w
  let L := G.wordTurn w
  let u := (r*x)⁻¹ • L.symm v
  have hu : r • L (x • u) = v := by
    rw [map_smul,smul_smul,show u = (r*x)⁻¹ • L.symm v from rfl,
      map_smul,L.apply_symm_apply,smul_smul,mul_inv_cancel₀ (mul_pos hw hx).ne',one_smul]
  have he (z : Ambient (n+1+1)) (a : ℝ) :
      e (z+a • u) = e z+a • (x • u) := by
    rw [g26WitnessChart_apply,g26WitnessChart_apply]
    simp only [← add_assoc,smul_add]
    rw [smul_comm x a u]
  have hShift (z : Ambient (n+1+1)) (a : ℝ) :
      T (z+a • u) = T z+a • v := by
    change Q (e (z+a • u)) = Q (e z)+a • v
    rw [he]
    change G.wordSimilarity t w hw (e z+a • (x • u)) =
      G.wordSimilarity t w hw (e z)+a • v
    simp only [ResetMotion.wordSimilarity,exitSimilarity_apply,map_add,map_smul,smul_add,add_assoc]
    have hu' : r • x • L u = v := by simpa only [map_smul] using hu
    rw [smul_comm r a,hu']
  have hPull : LocallyTranslates (T ⁻¹' frontier (G.fluid t))
      (e ⁻¹' resetDoublePyramid (sweepUnitBase (n+1)) b) u := by
    intro z hz
    have hzU : T z ∈ U := hRoom ⟨e z,hz.2,rfl⟩
    obtain ⟨ε,hε,hA⟩ := h (T z) ⟨hz.1,hzU⟩
    refine ⟨ε,hε,fun a ha ↦ ?_⟩
    change T (z+a • u) ∈ frontier (G.fluid t)
    rw [hShift]
    exact hA a ha
  have hZero := no_local_translation (by norm_num : (0:ℝ) < 1/2)
    (show 0 < l/16 by positivity) (isClosed_frontier.preimage T.continuous)
    hBands hThin₁ hThin₂ hPull
  rw [hZero,smul_zero,map_zero,smul_zero] at hu
  exact hu.symm

/-- The full physical cylinder contained in a relatively open active
patch transports the witness tests to that patch. -/
theorem no_local_translation_on_g26_adjusted_active_patch
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1+1) X I) (t : X)
    {l c x b δ K M ε : ℝ} (hl : 0 < l) (hx : 0 < x) (hb : 0 < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (shape : OutwardPhaseModels (n+1) K M ε (G.fluid t))
    (cells : NestedAddressCells I (Ambient (n+1+1)) (normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (doublePyramidRoot (G.fluid t) 0 1 b)))
    (hCell : ∀ j (w : Fin j → I),
      cells.cell j w = G.wordBoundaryCell t (resetDoublePyramid (sweepUnitBase (n+1)) b) (List.ofFn w))
    (i₀ : Fin (n+1))
    (hThin₁ : 2*δ < segmentTime (n+1) (l/16))
    (hThin₂ : 4*δ < (1/2)*segmentTime (n+1) (l/16))
    (hBands : ∀ w (hw : 0 < G.siteWidth t w), WindowBands (1/2) (l/16) i₀
      (((g26WitnessChart n c hx).trans (G.wordSimilarity t w hw)) ⁻¹' frontier (G.fluid t))
      (g26WitnessChart n c hx ⁻¹' resetDoublePyramid (sweepUnitBase (n+1)) b) δ)
    {U : Set (Ambient (n+1+1))} (hU : IsOpen U)
    (hMeet : (doublePyramidRoot (G.fluid t) 0 1 b ∩ U).Nonempty)
    {v : Ambient (n+1+1)} (h : LocallyTranslates (frontier (G.fluid t)) U v) : v = 0 := by
  have hEq := centered_resetDoublePyramid_eq_rootDoublePyramid (n := n) hb
  obtain ⟨j,_,w,hw,hRoom,_,_⟩ := exists_full_reset_word_in_active_patch G t (Nat.succ_pos n)
    hK hM hε hεK shape 0 hb cells (by simpa only [hEq] using hCell) hU hMeet 1
  apply no_local_translation_in_g26_witness_word G t hl hx i₀ (List.ofFn w) hw
    hThin₁ hThin₂ (hBands _ hw) _ h
  rw [hEq]
  exact subset_closure.trans (hRoom.trans inter_subset_right)

#print axioms centeredAttenuationMotion_g26_clock_budgets
#print axioms no_local_translation_in_g26_witness_word
#print axioms no_local_translation_on_g26_adjusted_active_patch

end NormalWitness
end
end ABG5
