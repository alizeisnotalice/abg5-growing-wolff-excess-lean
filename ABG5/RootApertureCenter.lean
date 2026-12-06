module

public import ABG5.RootWallCover
public import Harmonic.PlanarLayers
import Mathlib.Topology.Order.Monotone

/-! A central boundary point in a thin outward aperture. -/

open Harmonic Metric Set

@[expose] public section
namespace ABG5

/-- The thin lower-fluid containment gives an actual boundary point
on the central vertical line of the aperture. Every lateral clearance
of this point equals half the side length. -/
theorem exists_centralRoot_point_of_thin_lowerFluid {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient (n+1))} (hD : IsOpen D) (hOut : upperHalfSpace n ⊆ D)
    {o : Ambient (n+1)} (hPlane : o (Fin.last n) = 0)
    {ell b b' : ℝ} (hEll : 0 < ell) (hSmall : 0 ≤ b') (hGap : b' < b)
    (hThin : D \ upperHalfSpace n ⊆ closedThinPyramid o ell b') :
    ∃ x ∈ doublePyramidRoot D o ell b, ∀ i, ell/2 = pyramidWallGap o ell i x := by
  let p (t : ℝ) := horizontalLayer t (Harmonic.dropLast o)
  let I := p ⁻¹' D
  have hp : Continuous p := continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
  have hI : IsOpen I := hD.preimage hp
  have hPos {t : ℝ} (ht : 0 < t) : t ∈ I := by
    apply hOut
    change 0 < (horizontalLayer t (Harmonic.dropLast o)).ofLp (Fin.last n)
    rwa [horizontalLayer_height]
  have hN : I.Nonempty := ⟨1, hPos (by norm_num)⟩
  have hWall (t : ℝ) (i : Fin n) : pyramidWallGap o ell i (p t) = ell/2 := by
    unfold pyramidWallGap
    change ell/2 - |Fin.snoc (α := fun _ : Fin (n+1) ↦ ℝ)
      (Harmonic.dropLast o).ofLp t i.castSucc - o.ofLp i.castSucc| = ell/2
    simp [Harmonic.dropLast]
  have hHeight (t : ℝ) : pyramidHeight o (p t) = |t| := by
    unfold pyramidHeight
    rw [hPlane]
    change |(horizontalLayer t (Harmonic.dropLast o)).ofLp (Fin.last n) - 0| = |t|
    rw [horizontalLayer_height, sub_zero]
  have hLower : -b'*(ell/2) ∈ lowerBounds I := by
    intro t ht
    by_cases ht₀ : 0 ≤ t
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hSmall) (by positivity)).trans ht₀
    have ht' : p t ∉ upperHalfSpace n := by
      change ¬ 0 < (horizontalLayer t (Harmonic.dropLast o)).ofLp (Fin.last n)
      rw [horizontalLayer_height]
      exact fun h ↦ ht₀ h.le
    have h := (hThin ⟨ht, ht'⟩ ⟨0, hn⟩).2
    rw [hHeight, hWall] at h
    simpa only [neg_mul] using (abs_le.mp h).1
  let a := sInf I
  have hB : BddBelow I := ⟨_, hLower⟩
  have ha₀ : -b'*(ell/2) ≤ a := le_csInf hN hLower
  have ha₁ : a ≤ 0 := by
    by_contra! h
    exact (half_lt_self h).not_ge (csInf_le hB (hPos (half_pos h)))
  have haI : a ∉ I := by
    intro ha
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hI a ha
    have hBelow : a-δ/2 ∈ I := hBall (by
      rw [mem_ball, Real.dist_eq]
      rw [show a-δ/2-a = -(δ/2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    exact (show a-δ/2 < a by linarith).not_ge (csInf_le hB hBelow)
  have haClosure : p a ∈ closure D := by
    have hSub : I ⊆ p ⁻¹' closure D := fun _ ht ↦ subset_closure ht
    exact closure_minimal hSub (isClosed_closure.preimage hp) (csInf_mem_closure hN hB)
  refine ⟨p a, ⟨⟨haClosure, ?_⟩, ?_⟩, fun i ↦ (hWall a i).symm⟩
  · rw [hD.interior_eq]
    exact haI
  · intro i
    rw [hHeight, hWall, abs_of_nonpos ha₁]
    exact (by linarith only [ha₀] : -a ≤ b'*(ell/2)).trans_lt
      (mul_lt_mul_of_pos_right hGap (half_pos hEll))

end ABG5
