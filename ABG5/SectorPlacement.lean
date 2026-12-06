module

public import ABG5.GluedBoundaryCover
import Mathlib.Topology.MetricSpace.Thickening

/-! Placement of the closed inherited perturbation in the next box. -/

open Harmonic Metric Set

@[expose] public section

namespace ABG5

noncomputable section

theorem permutedSectorProjection_radial_coordinate {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (R : ℝ) (v : Ambient ((n+1)+1)) :
    (permutedSectorProjection σ R v).ofLp (σ (Fin.last n)) + R =
      Real.sqrt ((v.ofLp (σ (Fin.last n)).castSucc + R)^2 + (v.ofLp (Fin.last (n+1)))^2) := by
  rw [← permutedSectorBase_fst, permutedSectorProjection_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  change Real.sqrt ((v.ofLp (σ (Fin.last n)).castSucc + R)^2 +
    (v.ofLp (Fin.last (n+1)))^2) - R + R = _
  exact sub_add_cancel _ _

/-- Radial projection displaces the old coordinates by at most the
absolute value of the appended coordinate in the positive sector. -/
theorem dist_dropLast_permutedSectorProjection_le {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (R : ℝ) (v : Ambient ((n+1)+1))
    (hx : 0 ≤ v.ofLp (σ (Fin.last n)).castSucc + R) :
    dist (dropLast v) (permutedSectorProjection σ R v) ≤ |v.ofLp (Fin.last (n+1))| := by
  let X := v.ofLp (σ (Fin.last n)).castSucc + R
  let Y := v.ofLp (Fin.last (n+1))
  let ρ := Real.sqrt (X^2+Y^2)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  have hXρ : X ≤ ρ := (sq_le_sq₀ hx hρ).mp (by nlinarith [sq_nonneg Y])
  have hρX : ρ ≤ X+|Y| := (sq_le_sq₀ hρ (by positivity)).mp
    (by nlinarith [sq_abs Y, mul_nonneg hx (abs_nonneg Y)])
  have hDiff : (dropLast v - permutedSectorProjection σ R v).ofLp (σ (Fin.last n)) =
      X - ρ := by
    have hRad := permutedSectorProjection_radial_coordinate σ R v
    change (permutedSectorProjection σ R v).ofLp (σ (Fin.last n)) + R = ρ at hRad
    change v.ofLp (σ (Fin.last n)).castSucc -
      (permutedSectorProjection σ R v).ofLp (σ (Fin.last n)) = X - ρ
    dsimp [X]
    linarith
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  rw [Finset.sum_eq_single (σ (Fin.last n))]
  · rw [hDiff, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hXρ)]
    change -(X-ρ) ≤ |Y|
    linarith
  · intro i _ hi
    have hOther := permutedSectorProjection_other_coordinate σ R v i hi
    change ‖v.ofLp i.castSucc - (permutedSectorProjection σ R v).ofLp i‖^2 = 0
    simp [hOther]
  · simp

/-- A compact lower perturbation of the old half-space gives a
protected inherited support in the next clipping box. The aperture
is chosen so that the closed lower support stays inside the box. -/
theorem exists_protected_inherited_support {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (vertical : Fin (n+1))
    (hDistinct : vertical ≠ σ (Fin.last n)) {G P : Set (Ambient (n+1))}
    (hP : IsOpen P) (hK : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hKP : closure (G \ gluingHalfSpace vertical) ⊆ P) :
    ∃ R c T : ℝ, 0 < R ∧ 0 < c ∧ 0 < T ∧
      (∀ x ∈ G, x ∉ gluingHalfSpace vertical → 0 < x.ofLp (σ (Fin.last n)) + R) ∧
      closure (inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc) ⊆
        dropLast ⁻¹' P ∩ {v | |v.ofLp (Fin.last (n+1))| < T} := by
  let K := closure (G \ gluingHalfSpace vertical)
  obtain ⟨η, hη, hThick⟩ := hK.exists_thickening_subset_open hP hKP
  let rCoord := fun x : Ambient (n+1) ↦ x.ofLp (σ (Fin.last n))
  have hCont : Continuous rCoord := PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) _
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image hCont.abs.continuousOn
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound {x : Ambient (n+1)} (hx : x ∈ K) : |rCoord x| ≤ B :=
    (hB₀ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  let R := B+1
  let c := η/(2*(B+R))
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : c*(B+R) = η/2 := by dsimp [c]; field_simp
  refine ⟨R, c, η, hR, hc, hη, ?_, ?_⟩
  · intro x hx hxH
    have h := (abs_le.mp (hBound (subset_closure ⟨hx, hxH⟩))).1
    change 0 < rCoord x+R
    dsimp [R]
    linarith
  let f := permutedSectorProjection σ R
  let X := fun v : Ambient ((n+1)+1) ↦ v.ofLp (σ (Fin.last n)).castSucc + R
  let Y := fun v : Ambient ((n+1)+1) ↦ v.ofLp (Fin.last (n+1))
  have hX : Continuous X := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _).add continuous_const
  have hY : Continuous Y := PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _
  have hClosed : IsClosed (f ⁻¹' K ∩ {v | |Y v| ≤ c*X v}) :=
    (isClosed_closure.preimage f.continuous).inter (isClosed_le hY.abs (continuous_const.mul hX))
  have hSub : inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc ⊆
      f ⁻¹' K ∩ {v | |Y v| ≤ c*X v} := by
    rintro v ⟨h | ⟨hAng, hG⟩, hLower⟩
    · exact (hLower h).elim
    · have hOpenAngle : |Y v| < c*X v := hAng
      refine ⟨subset_closure ⟨hG, ?_⟩, hOpenAngle.le⟩
      intro hUpper
      apply hLower
      change 0 < v.ofLp vertical.castSucc
      rwa [← permutedSectorProjection_other_coordinate σ R v vertical hDistinct]
  intro v hv
  obtain ⟨hvK, hAng⟩ := closure_minimal hSub hClosed hv
  change |Y v| ≤ c*X v at hAng
  have hXV : 0 ≤ X v :=
    nonneg_of_mul_nonneg_right ((abs_nonneg (Y v)).trans hAng) hc
  let ρ := Real.sqrt ((X v)^2+(Y v)^2)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ^2 = (X v)^2+(Y v)^2 := Real.sq_sqrt (by positivity)
  have hXρ : X v ≤ ρ := (sq_le_sq₀ hXV hρ).mp (by nlinarith [sq_nonneg (Y v)])
  have hρEq : ρ = rCoord (f v)+R :=
    (permutedSectorProjection_radial_coordinate σ R v).symm
  have hρBound : ρ ≤ B+R := by
    rw [hρEq]
    exact add_le_add_left ((le_abs_self _).trans (hBound hvK)) _
  have hYBound : |Y v| ≤ η/2 := by
    rw [← hC]
    exact hAng.trans (mul_le_mul_of_nonneg_left (hXρ.trans hρBound) hc.le)
  have hSmall : |Y v| < η := hYBound.trans_lt (half_lt_self hη)
  exact ⟨hThick (mem_thickening_iff.mpr ⟨f v, hvK,
    (dist_dropLast_permutedSectorProjection_le σ R v hXV).trans_lt hSmall⟩), hSmall⟩

/-- The new box contains all of the lower support, so adjoining the
upper half-space to the clipped domain recovers the precursor. The
lower support remains in the open box for the next step. -/
theorem protectedGluing_precursor_and_lowerSupport {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (vertical : Fin (n+1)) (R c : ℝ)
    (G : Set (Ambient (n+1))) (A : Set (Ambient ((n+1)+1)))
    (lower upper : Fin ((n+1)+1) → ℝ)
    (hInherited : closure
      (inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc) ⊆
        gluingBox lower upper)
    (hActive : closure (A \ gluingHalfSpace vertical.castSucc) ⊆ gluingBox lower upper) :
    let D := protectedGluing σ vertical R c G A lower upper
    let H := gluingHalfSpace vertical.castSucc
    inheritedPrecursor σ vertical R c G ∪ A = H ∪ D ∧
      closure ((H ∪ D) \ H) ⊆ gluingBox lower upper := by
  intro D H
  let G' := inheritedPrecursor σ vertical R c G ∪ A
  have hH : H ⊆ G' := fun _ hv ↦ Or.inl (Or.inl hv)
  have hClosed : closure (G' \ H) ⊆ gluingBox lower upper := by
    change closure ((inheritedPrecursor σ vertical R c G ∪ A) \ H) ⊆ _
    rw [union_sdiff_distrib, closure_union]
    exact union_subset hInherited hActive
  have hEq : G' = H ∪ D := by
    apply subset_antisymm
    · intro v hv
      by_cases hvH : v ∈ H
      · exact Or.inl hvH
      · exact Or.inr ⟨hv, hClosed (subset_closure ⟨hv, hvH⟩)⟩
    · exact union_subset hH inter_subset_left
  exact ⟨hEq, hEq ▸ hClosed⟩

end

end ABG5
