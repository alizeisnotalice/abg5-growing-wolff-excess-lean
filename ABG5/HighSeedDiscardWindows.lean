module

public import ABG5.HighSeedDiscardFlux

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

theorem initialRetainedCell_ball {r u : ℝ} (i : InitialCell l c)
    {x : Ambient 3} (hx : x ∈ initialRetainedCell i u) (hr : r ≤ u*l) :
    ball x r ⊆ dropLast ⁻¹' initialFootprint i := by
  intro y hy k
  have hg := hx k
  rw [pyramidWallGap, initialCenter_coord] at hg
  have hStep : |y k.castSucc - x k.castSucc| < r := by
    have ht := (PiLp.dist_apply_le y x k.castSucc).trans_lt (mem_ball.mp hy)
    rwa [Real.dist_eq] at ht
  have hTri := abs_sub_le (y k.castSucc) (x k.castSucc)
    (sweepLatticeCenter (g26LatticeOrigin 2) l i.val k)
  change |y k.castSucc - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| < l/2
  linarith

theorem exists_initialArray_frontier_above (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (y : Ambient 2) :
    ∃ x ∈ frontier (initialArray B hl (collarWitness c) σ flip m), dropLast x = y := by
  let F := initialArray B hl (collarWitness c) σ flip m
  let p := horizontalLayer 1 y
  let q := horizontalLayer (-1) y
  have hp : p ∈ F := by
    apply initialArray_upper B hl hc.le σ flip m
    change 0 < (horizontalLayer 1 y) (Fin.last 2)
    rw [horizontalLayer_height]
    norm_num
  have hq : q ∉ F := by
    intro h
    have hb := initialArray_floor B hl hc.le σ flip m q h
    change -max (l/10) (c/256) ≤ (horizontalLayer (-1) y) (Fin.last 2) at hb
    rw [horizontalLayer_height] at hb
    have hMax : max (l/10) (c/256) ≤ 1/10 := max_le (by linarith) (by linarith)
    linarith
  obtain ⟨z,hz,hzF⟩ := frontier_in_segment
    (isOpen_initialArray B hl (collarWitness_uniform c).isOpen σ flip m) hp hq
  obtain ⟨a,b,_,_,hs,rfl⟩ := hz
  let x := a • p + b • q
  have hBase : dropLast x = y := by
    apply WithLp.ofLp_injective 2
    funext k
    change a*(horizontalLayer 1 y) k.castSucc + b*(horizontalLayer (-1) y) k.castSucc = y k
    simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc]
    rw [← add_mul, hs, one_mul]
  exact ⟨x,hzF,hBase⟩

theorem exists_initialCell_frontier_center (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) :
    ∃ x ∈ frontier (initialArray B hl (collarWitness c) σ flip m),
      ‖x‖ ≤ 15 ∧ dropLast x = sweepLatticeCenter (g26LatticeOrigin 2) l i.val := by
  let y := sweepLatticeCenter (g26LatticeOrigin 2) l i.val
  obtain ⟨x,hzF,hBase⟩ := exists_initialArray_frontier_above B hl hl₁ hc hc₁ σ flip m y
  have hOpenCell : y ∈ initialFootprint i := by
    intro k
    change |y k-y k| < l/2
    rw [sub_self, abs_zero]
    exact half_pos hl
  have hxThin := initialArray_closed_cell_thin B hl hc hc₁ σ flip m i hzF
    (hBase ▸ fun h => Set.disjoint_left.mp (initialCollar_disjoint hl i) h hOpenCell)
    (fun k => by rw [hBase]; exact (hOpenCell k).le)
  have hxNear := closedThinPyramid_subset_ball (by decide : 0 < 2) hl
    (by norm_num : (0:ℝ) ≤ 1/8) hxThin
  have hxBall : x ∈ ball 0 15 := initialCenter_enclosing hl hl₁ hc.le i
    (ball_subset_ball (by linarith) hxNear)
  have hNorm : ‖x‖ < 15 := by simpa only [mem_ball,dist_zero_right] using hxBall
  exact ⟨x,hzF,hNorm.le,hBase⟩

/-- The retained portion of the actual frozen root has a fixed finite
window list through all cutoffs with radius proportional to pitch. Every
window has a genuine frontier anchor in its open microcell. -/
theorem exists_initialArray_retained_windows (B : GeneratorBounds t) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1/4) {w u Λ : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1/2) (hΛ : 0 < Λ)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    let F := initialArray B hl (collarWitness c) σ flip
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
  let hOpen m := isOpen_initialArray B hl (collarWitness_uniform c).isOpen σ flip m
  have hDummy m (i : InitialCell l c) : ∃ x ∈ frontier (F m), ‖x‖ ≤ 15 ∧
      ball x (Λ*r) ⊆ dropLast ⁻¹' initialFootprint i := by
    obtain ⟨x,hx,hNorm,hBase⟩ := exists_initialCell_frontier_center B hl hl₁ hc hc₁ σ flip m i
    refine ⟨x,hx,hNorm,initialRetainedCell_ball i ?_ hR⟩
    intro k
    rw [pyramidWallGap, initialCenter_coord, show x k.castSucc = dropLast x k from rfl,
      hBase, sub_self, abs_zero, sub_zero]
    linarith only [mul_le_mul_of_nonneg_right hu₁ hl.le]
  have hRetained m z (hz : z ∈ T m \ E m) : z ∈ frontier (F m) ∧ ‖z‖ ≤ 15 ∧
      ∃ i : InitialCell l c, ball z (Λ*r) ⊆ dropLast ⁻¹' initialFootprint i := by
    have hThin := initialArray_root_thin B hl hc hc₁ σ flip m hz.1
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
