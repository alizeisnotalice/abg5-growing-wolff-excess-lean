module

public import ABG5.G26AffinePrototype

/-! Order of geometric choices for the affine successor. -/

@[expose] public section

namespace ABG5

open Harmonic Set

/-- The centered varying clock preserves finite affine geometry of
every actual finite width cutoff, including the zero-amplitude endpoint. -/
theorem centeredAttenuationMotion_affine_widthCutoff
    {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
    {P : FixedTerminalPrototype (n+1) Sites Edges L} [Fintype Faces]
    (packing : FixedTerminalFacePacking P Faces) (hA : 0 < A) (minLevel : ℕ)
    (D : Set (Ambient (n+1+1))) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (hD : FiniteAffineSet D) (hOpen : IsOpen (g26CenteredCap D B₀))
    (center : Sites → Ambient (n+1+1))
    (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1))
    {R B C q : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hCap : ∀ x ∈ g26CenteredCap D B₀, ‖x‖ ≤ R)
    (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ B)
    (hCenterBound : ∀ i, ‖center i-attenuationUnitCenter (n+1)‖ ≤ C)
    (hq : q < 1) (hSides : ∀ i, P.side i ∈ Icc (0:ℝ) q)
    (hLevel : resetOctadicSide minLevel ≤ q) :
    let G := centeredAttenuationMotion packing hA minLevel (g26CenteredCap D B₀) hOpen center turn
      hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel
    ∀ x m, FiniteAffineSet (G.widthCutoff x m) := by
  intro G x m
  exact G.affine_widthCutoff (FiniteAffineSet.upper (n+1)) (hD.g26CenteredCap (Nat.succ_pos _) hB₀) x m

/-- Once the frozen uniformity and aperture are fixed, choose one reset
comparison tolerance, then the thin root and its smaller cap aperture.
The pitch can be chosen afterwards with `exists_g26_octadic_pitch`. -/
theorem exists_g26_reset_geometry_parameters {U b : ℝ} (hU : 3 ≤ U) (hb : 0 < b) :
    ∃ M ε η B A : ℝ,
      M = (U+3)*(32*U) ∧ ε = 1/(16*U^2) ∧
      0 < B ∧ B < η ∧ 2*η < b ∧ 0 < A ∧
      2*(4*η*(1+b)/(b-η)) ≤ 1 ∧ (4*η*(1+b)/(b-η))*(2*M) ≤ ε ∧
      b ≤ ((η-B)/(1+η))*A ∧ (1+2*U)*(2*b) ≤ A ∧ b ≤ η*A := by
  have hU₀ : 0 < U := by linarith
  let M := (U+3)*(32*U)
  let ε := 1/(16*U^2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  let η := min (b/(32*(1+b))) ((ε*b)/(32*(1+b)*M))
  let B := η/2
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η*(32*(1+b)) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hη₂ : η*(32*(1+b)*M) ≤ ε*b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hηb : 2*η < b := by nlinarith [mul_pos hη hb]
  have hDen : 0 < b-η := by linarith
  have hB : B < η := by dsimp [B]; linarith
  let A := max (((1+η)*b)/(η-B)) ((1+2*U)*(2*b))
  have hA : 0 < A := (div_pos (by positivity) (sub_pos.mpr hB)).trans_le (le_max_left _ _)
  have hAFit : b ≤ ((η-B)/(1+η))*A := by
    have h := (div_le_iff₀ (sub_pos.mpr hB)).mp
      (le_max_left ((1+η)*b/(η-B)) ((1+2*U)*(2*b)))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm b, mul_comm (η-B)])
  refine ⟨M,ε,η,B,A,rfl,rfl,by dsimp [B]; positivity,hB,hηb,hA,?_,?_,hAFit,le_max_right _ _,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hDen,one_mul]
    nlinarith [mul_nonneg hη.le hb.le]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hDen]
    have h := mul_lt_mul_of_pos_left hηb hε
    nlinarith only [hη₂,h,mul_pos hε hb]
  · apply hAFit.trans (mul_le_mul_of_nonneg_right _ hA.le)
    apply (div_le_iff₀ (by positivity : 0 < 1+η)).mpr
    dsimp [B]
    nlinarith only [hη, sq_nonneg η]

end ABG5
