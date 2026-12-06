module

public import ABG5.HighSeedTunableDiscard
public import ABG5.HighSeedDiscardWindows

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

/-- The exact local equality in the open cell keeps its real frontier
anchor when the witness radius changes. -/
theorem exists_tunableInitialCell_frontier_center (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1/4) {ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) :
    ∃ x ∈ frontier (initialArray B hl (tunableCollarWitness c ρ) σ flip m),
      ‖x‖ ≤ 15 ∧ dropLast x = sweepLatticeCenter (g26LatticeOrigin 2) l i.val := by
  obtain ⟨x,hx,hxN,hxBase⟩ := exists_initialCell_frontier_center B hl hl₁ hc hc₁ σ flip m i
  let W := dropLast ⁻¹' initialFootprint i
  have hw : IsOpen W := (isOpen_sweepMicrocell _ _ i.val).preimage (continuous_dropLast 2)
  have hxW : x ∈ W := by
    intro k
    rw [hxBase]
    change |sweepLatticeCenter _ _ _ k-sweepLatticeCenter _ _ _ k| < l/2
    rw [sub_self,abs_zero]
    exact half_pos hl
  let F := initialArray B hl (collarWitness c) σ flip m
  let V := initialArray B hl (tunableCollarWitness c ρ) σ flip m
  have hEq : F ∩ W = V ∩ W :=
    (initialArray_inter_prism B hl
      (fun _ hy => (collarWitness_support_depth hc hc₁ hy).1) σ flip m i).trans
    (initialArray_inter_prism B hl
      (fun _ hy => (tunableCollarWitness_support_and_depth hc hc₁ hρ hρc hy).1) σ flip m i).symm
  have hFront : frontier F ∩ W = frontier V ∩ W := by
    rw [← frontier_inter_open_inter hw,hEq,frontier_inter_open_inter hw]
  exact ⟨x,(show x ∈ frontier V ∩ W from hFront ▸ ⟨hx,hxW⟩).1,hxN,hxBase⟩

theorem exists_tunableInitialArray_retained_windows (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1/4) {ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ c/16)
    {w u Λ : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1/2) (hΛ : 0 < Λ)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    let F := initialArray B hl (tunableCollarWitness c ρ) σ flip
    let T := fun m => doublePyramidRoot (F m) 0 1 (1/4)
    let E := fun m => initialDiscard (F m) l c w u
    ∃ r > 0, r = u*l/Λ ∧
      ∃ (J : Type) (_ : Fintype J) (i : J → InitialCell l c) (x : ℕ → J → Ambient 3),
        (∀ m j, x m j ∈ frontier (F m) ∧ ‖x m j‖ ≤ 15 ∧
          ball (x m j) (Λ*r) ⊆ dropLast ⁻¹' initialFootprint (i j)) ∧
        ∀ m, T m \ E m ⊆ ⋃ j, (F m)ᶜ ∩ ball (x m j) (r/2) := by
  intro F T E
  let r := u*l/Λ
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : Λ*r ≤ u*l := le_of_eq (by dsimp [r]; field_simp)
  let hOpen m := isOpen_initialArray B hl (tunableCollarWitness_uniform c ρ).isOpen σ flip m
  have hDummy m (i : InitialCell l c) : ∃ x ∈ frontier (F m), ‖x‖ ≤ 15 ∧
      ball x (Λ*r) ⊆ dropLast ⁻¹' initialFootprint i := by
    obtain ⟨x,hx,hNorm,hBase⟩ := exists_tunableInitialCell_frontier_center B hl hl₁ hc hc₁ hρ hρc σ flip m i
    refine ⟨x,hx,hNorm,initialRetainedCell_ball i ?_ hR⟩
    intro k
    rw [pyramidWallGap, initialCenter_coord, show x k.castSucc = dropLast x k from rfl,
      hBase, sub_self, abs_zero, sub_zero]
    linarith only [mul_le_mul_of_nonneg_right hu₁ hl.le]
  have hRetained m z (hz : z ∈ T m \ E m) : z ∈ frontier (F m) ∧ ‖z‖ ≤ 15 ∧
      ∃ i : InitialCell l c, ball z (Λ*r) ⊆ dropLast ⁻¹' initialFootprint i := by
    have hThin := tunableInitialArray_root_thin B hl hc hc₁ hρ hρc σ flip m hz.1
    have hb : z ∈ ball 0 15 := ball_subset_ball (by norm_num)
      (closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
        (by norm_num : (0:ℝ) ≤ 1/8) hThin)
    have hMem : z ∈ ⋃ i : InitialCell l c, initialRetainedCell i u := by
      by_contra hn
      exact hz.2 ⟨hz.1,Or.inr hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hMem
    have hNorm : ‖z‖ < 15 := by simpa only [mem_ball,dist_zero_right] using hb
    exact ⟨hz.1.1,hNorm.le,i,initialRetainedCell_ball i hi hR⟩
  exact ⟨r,hr,rfl,exists_initialMacrocell_window_net F (fun m => T m \ E m) hOpen
    initialFootprint hr hDummy hRetained⟩

end
end ABG5.HighSeedReference
