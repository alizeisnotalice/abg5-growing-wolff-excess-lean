module

public import ABG5.OctadicFrozenLayout
public import ABG5.PhaseUniformization
public import ABG5.NormalWitness

/-! Uniform phase models for the literal frozen G26 sweep with its collar witness. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

variable {n : ℕ}

private theorem capVerticalSwap_transverse_coordinate (x : Ambient ((n+1)+1)) :
    capVerticalSwap n x (Fin.last (n+1)) = (dropLast x) (Fin.last n) := by
  change x (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last (n+1))) =
    x (Fin.last n).castSucc
  rw [Equiv.swap_apply_left]

private theorem capVerticalSwap_vertical_coordinate (x : Ambient ((n+1)+1)) :
    (dropLast (capVerticalSwap n x)) (Fin.last n) = x (Fin.last (n+1)) := by
  change x (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) =
    x (Fin.last (n+1))
  rw [Equiv.swap_apply_right]

theorem FrozenCapArray.upperHalfSpace_subset_swept
    {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C) :
    upperHalfSpace (n+1) ⊆ capVerticalSwap n ⁻¹' F.domain := by
  intro x hx
  change dropLast (capVerticalSwap n x) ∈ upperHalfSpace n ∪ _
  left
  change 0 < (dropLast (capVerticalSwap n x)) (Fin.last n)
  rw [capVerticalSwap_vertical_coordinate]
  exact hx

/-- All lower fibers outside the transverse cap interval are exactly
flat, including the endpoint at which cap amplitude vanishes. -/
theorem FrozenCapArray.phase_flat_left {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    (x : Ambient ((n+1)+1)) (hx : (dropLast x) (Fin.last n) ≤ F.lo) :
    x ∈ capVerticalSwap n ⁻¹' F.domain ↔ x ∈ upperHalfSpace (n+1) := by
  have ht : capVerticalSwap n x (Fin.last (n+1)) ≤ F.lo := by rwa [capVerticalSwap_transverse_coordinate]
  have hp : capAmplitude F.lo F.hi F.width (capVerticalSwap n x (Fin.last (n+1))) = 0 := by
    apply max_eq_right
    exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
      ((min_le_left _ _).trans (sub_nonpos.mpr ht)) F.width_pos.le)
  change (dropLast (capVerticalSwap n x) ∈ upperHalfSpace n ∨
    (0 < capAmplitude F.lo F.hi F.width (capVerticalSwap n x (Fin.last (n+1))) ∧ _)) ↔ _
  rw [hp]
  simp only [lt_self_iff_false,false_and,or_false]
  change 0 < (dropLast (capVerticalSwap n x)) (Fin.last n) ↔ 0 < x (Fin.last (n+1))
  rw [capVerticalSwap_vertical_coordinate]

/-- The vertical shear that inserts the physical outward tent. The norm
inside the tent is the supremum norm of the horizontal coordinates. -/
def g26WitnessShear {d : ℕ} (center : Ambient d) (a ρ : ℝ) (y : Ambient d) : ℝ :=
  a*max (ρ-‖(y-center).ofLp‖) 0

theorem g26WitnessShear_nonneg {d : ℕ} (center : Ambient d) {a : ℝ} (ha : 0 ≤ a)
    (ρ : ℝ) (y : Ambient d) : 0 ≤ g26WitnessShear center a ρ y :=
  mul_nonneg ha (le_max_right _ _)

theorem g26WitnessShear_abs_le {d : ℕ} (center : Ambient d) {a : ℝ} (ha : 0 ≤ a)
    (ρ : ℝ) (u v : Ambient d) :
    |g26WitnessShear center a ρ u-g26WitnessShear center a ρ v| ≤ a*dist u v := by
  have hUV : ‖(u-center).ofLp-(v-center).ofLp‖ ≤ dist u v := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j ↦ ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    change |u j-center j-(v j-center j)| ≤ dist u v
    rw [show u j-center j-(v j-center j) = u j-v j by ring]
    exact (Real.dist_eq (u j) (v j)) ▸ PiLp.dist_apply_le u v j
  unfold g26WitnessShear
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ ≤ |(ρ-‖(u-center).ofLp‖)-(ρ-‖(v-center).ofLp‖)| := abs_max_sub_max_le_abs _ _ _
    _ = |‖(v-center).ofLp‖ - ‖(u-center).ofLp‖| := by congr 1; ring
    _ ≤ ‖(u-center).ofLp-(v-center).ofLp‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    _ ≤ _ := hUV

/-- The normalized physical witness is the actual graph tent translated
to the indicated horizontal location. -/
theorem g26WitnessShear_epigraph_eq_witness {d : ℕ} (center : Ambient d) (a ρ : ℝ) :
    {x : Ambient (d+1) | -g26WitnessShear center a ρ (dropLast x) < x (Fin.last d)} =
      (fun x ↦ resetFrameBasePoint center+x) '' NormalWitness.fluid a ρ := by
  let e := IsometryEquiv.addLeft (resetFrameBasePoint center)
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [show (fun x : Ambient (d+1) ↦ resetFrameBasePoint center+x) = e from rfl,
    e.injective.mem_set_image]
  have he : dropLast (e z) - center = dropLast z := by
    apply WithLp.ofLp_injective 2
    funext j
    change (resetFrameBasePoint center + z) j.castSucc-center j = z j.castSucc
    simp [resetFrameBasePoint,PiLp.add_apply]
  change -g26WitnessShear center a ρ (dropLast (e z)) < (e z) (Fin.last d) ↔
    NormalWitness.negativeTent a ρ (NormalWitness.baseCoords z) < z (Fin.last d)
  have hHeight : (e z) (Fin.last d) = z (Fin.last d) := by
    change (resetFrameBasePoint center+z) (Fin.last d) = _
    simp [resetFrameBasePoint,PiLp.add_apply]
  rw [hHeight,g26WitnessShear,he,← neg_mul]
  rfl

/-- A literal collar witness on the flat side of the transverse cap is
an exact graph shear of the swept domain, with no comparison error. -/
theorem FrozenCapArray.union_witness_uniformPhaseModel
    {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    {U : ℝ} (hU : 0 < U) (hModel : UniformPhaseModel (capVerticalSwap n ⁻¹' F.domain) U)
    (center : Ambient (n+1)) {α ρ : ℝ} (hα : 0 ≤ α)
    (hCollar : center (Fin.last n)+ρ ≤ F.lo) :
    UniformPhaseModel (capVerticalSwap n ⁻¹' F.domain ∪
      (fun z ↦ resetFrameBasePoint center+z) '' NormalWitness.fluid α ρ) ((1+α)^2*U) := by
  let V := capVerticalSwap n ⁻¹' F.domain
  let g := g26WitnessShear center α ρ
  have hUpper : upperHalfSpace (n+1) ⊆ V := F.upperHalfSpace_subset_swept
  have hFlat (x : Ambient ((n+1)+1)) (hg : g (dropLast x) ≠ 0) :
      x ∈ V ↔ x ∈ upperHalfSpace (n+1) := by
    apply F.phase_flat_left
    have hR : ‖(dropLast x-center).ofLp‖ < ρ := by
      by_contra! hh
      apply hg
      change α * max (ρ - ‖(dropLast x-center).ofLp‖) 0 = 0
      rw [max_eq_right (sub_nonpos.mpr hh),mul_zero]
    have hc : |(dropLast x) (Fin.last n)-center (Fin.last n)| ≤ ‖(dropLast x-center).ofLp‖ := by
      simpa [PiLp.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm ((dropLast x-center).ofLp) (Fin.last n)
    linarith [le_abs_self ((dropLast x) (Fin.last n)-center (Fin.last n))]
  have hModel' := hModel.arrayShear_image hU hα (g26WitnessShear_abs_le center hα ρ)
  rw [arrayShear_image_eq_union_of_flat_fibers V g hUpper
      (g26WitnessShear_nonneg center hα ρ) hFlat, g26WitnessShear_epigraph_eq_witness] at hModel'
  exact hModel'


/-- At a fixed ramp factor above a threshold chosen from the predecessor
uniformity, the actual swept successor with its separated collar witness
has a common frozen uniform phase model for all old cutoffs and pitches. -/
theorem exists_g26_witnessed_frozen_uniform
    {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) :
    ∃ (W₀ U : ℝ) (hW₀ : 0 < W₀), 3 ≤ U ∧
      ∀ (m : ℕ) {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : W₀ ≤ W)
        (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l c → Fin n → Bool)
        (center : Ambient (n+1)) {a ρ : ℝ}, a ∈ Icc (0 : ℝ) 1 →
        center (Fin.last n)+ρ ≤ -(1/2)+c →
        UniformPhaseModel (capVerticalSwap n ⁻¹'
          (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c
            (lt_of_lt_of_le hW₀ hW) σ flip).domain ∪
          (fun z ↦ resetFrameBasePoint center+z) '' NormalWitness.fluid a ρ) U := by
  let C := 8*(80*K^2)^3
  let M := (C+3)*(32*C)
  let τ := 1/(16*C^2)
  have hK₂ : 1 ≤ K^2 := by nlinarith
  have hC : 1 ≤ C := by
    have h80 : 1 ≤ 80*K^2 := by linarith
    have hp : 1 ≤ (80*K^2)^3 := one_le_pow₀ h80
    change 1 ≤ 8*(80*K^2)^3
    linarith
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨L,hL,hUniform⟩ := uniformPhaseModel_of_outward_models (n+1) hC (M := M) (ε := τ)
    le_rfl hτ.le le_rfl
  let T := (n+2:ℝ)*(b+1)
  let W₀ := max 1 (4*T*M/τ)
  have hW₀ : 0 < W₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨W₀,4*L,hW₀,by linarith,?_⟩
  intro m l hl c W hW σ flip center a ρ ha hCollar
  have hW₁ := hW₀.trans_le hW
  have hRamp : (4*((n+2:ℝ)*(b+1))/W)*M ≤ τ := by
    have hWidth : (4*T*M)/τ ≤ W := (le_max_right _ _).trans hW
    have hBound := (div_le_iff₀ hτ).mp hWidth
    change (4*T/W)*M ≤ τ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hW₁).mpr (by rw [mul_comm τ W]; exact hBound)
  let F := g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c hW₁ σ flip
  have hModels : OutwardPhaseModels (n+1) C M τ (capVerticalSwap n ⁻¹' F.domain) :=
    g26FrozenMicrocell_outwardPhaseModels G u P hK hb hb₁ hn m hl c hW₁ hRamp σ flip
  have hOpen : IsOpen (capVerticalSwap n ⁻¹' F.domain) :=
    F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hV := F.union_witness_uniformPhaseModel hL₀ (hUniform hOpen hModels) center ha.1 hCollar
  have ha₀ : 0 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  have hsq : (1+a)^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (by linarith : 0 ≤ 3+a)]
  exact hV.mono_constant (by positivity) (mul_le_mul_of_nonneg_right hsq hL₀.le)


end

end ABG5
