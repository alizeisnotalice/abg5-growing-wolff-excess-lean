module

public import ABG5.HighSeedMacrocell

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout
open Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

theorem isOpen_initialArray (B : GeneratorBounds t) {l c : ℝ} (hl : 0 < l)
    {witness : Set (Ambient 3)} (hw : IsOpen witness)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) : IsOpen (initialArray B hl witness σ flip m) :=
  isOpen_sameDimFrozenArray hw fun i => (initialPlacement hl i (σ i) (flip i)).isOpenMap _
    ((motion B).isOpen_widthCutoff () m)

/-- A fixed system of retained windows transfers the same-dimensional list
estimate to the actual frozen root. The removed set keeps its own flux budget. -/
theorem exists_initialArray_grid_concentration (B : GeneratorBounds t) (S : HighSiteEstimates B)
    {K : ℝ} (hK : 3 ≤ K) (P : SweepPredecessorGeometry (motion B) () K (1/10)) :
    ∃ d Λ : ℝ, 2 + 21667200125/953884995657993 < d ∧ 1 < Λ ∧
      ∀ {J : Type*} [Fintype J] {l c H R s u L : ℝ} (hl : 0 < l),
        l/10 ≤ H → 0 < H → 0 ≤ R → 0 < s → s ≤ u → 0 < L →
        ∀ {witness : Set (Ambient 3)} (hwm : UniformPhaseModel witness K),
          upperHalfSpace 2 ⊆ witness →
          witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' initialCollar c →
          (∀ x ∈ witness \ upperHalfSpace 2,
            -(infDist (dropLast x) (initialCollar c)ᶜ/8) ≤ planarHeight x) →
          (∀ x ∈ witness, -H ≤ planarHeight x) →
        ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
          (i : J → InitialCell l c) (x : ℕ → J → Ambient 3) (r : ℕ → J → ℝ),
        let F := initialArray B hl witness σ flip
        let W := fun m j => (F m)ᶜ ∩ ball (x m j) (r m j/2)
        (∀ m j, x m j ∈ frontier (F m)) → (∀ m j, ‖x m j‖ ≤ R) →
        (∀ m j, s ≤ r m j ∧ r m j ≤ u) →
        (∀ m j, ball (x m j) (Λ*r m j) ⊆ dropLast ⁻¹' initialFootprint (i j)) →
        ∀ (T E : ℕ → Set (Ambient 3)), (∀ m, (T m ∩ frontier (F m)) \ E m ⊆ ⋃ j, W m j) →
          ∀ {D : ℝ}, D < d → ∀ (N : ℕ) {δ ε : ENNReal}, δ < ε →
            (∀ᶠ m in atTop, planarEntranceMeasure
              (isOpen_initialArray B hl hwm.isOpen σ flip m) (E m) ≤ δ) →
            ∀ᶠ m in atTop, ∀ A : Finset (Grid 3), A.card ≤ N*octadicListLength L D m →
              planarEntranceMeasure (isOpen_initialArray B hl hwm.isOpen σ flip m)
                (T m ∩ cellEvent (octadicCoarseSide L m) A) < ε := by
  obtain ⟨d,hd,hCut⟩ := exists_initialCut_grid_concentration B S
  let K' := 80*K^2
  let M := (K'+3)*(32*K')
  have hKK' : K ≤ K' := by dsimp [K']; nlinarith
  have hK' : 1 ≤ K' := (by linarith : 1 ≤ K).trans hKK'
  have hτK : (0:ℝ) ≤ 1/(16*K'^2) := by positivity
  obtain ⟨Λ,hΛ,hFrozen⟩ := uniform_initialMacrocell_frozen_small_lists hK' (le_refl M)
    (le_refl (0:ℝ)) hτK
  refine ⟨d,Λ,hd,hΛ,?_⟩
  intro J _ l c H R s u L hl hlH hH hR hs hsu hL witness hwm hwu hws hwd hwf σ flip i
    x r F W hx hxR hr hWin T E hCover D hD N δ ε hδε hDiscard
  let cut m (j : InitialCell l c) := initialCut B hl j (σ j) (flip j) m
  have hModel m j := initialCut_uniform B P hl j (σ j) (flip j) m
  have hFloor m j z (hz : z ∈ cut m j) : -H ≤ planarHeight z := by
    have h := placed_fluid_floor B hl j (σ j) (flip j) z
      (image_mono ((motion B).widthCutoff_subset_fluid () m) hz)
    linarith
  have hOut m j := initialCut_upper B hl j (σ j) (flip j) m
  have hShapeCut m j : OutwardPhaseModels 2 K' M 0 (cut m j) := by
    apply outwardPhaseModels_of_localModels (hModel m j).isOpen (hOut m j) ⟨-H,hFloor m j⟩
      hK' (le_refl M) (le_refl _) hτK
    intro z _ q _
    refine ⟨cut m j,(hModel m j).mono_constant (by linarith) hKK',?_⟩
    constructor <;> intro y _ hy <;> exact ⟨y,hy,by simp⟩
  have hFloorF m z (hz : z ∈ F m) : -H ≤ planarHeight z := by
    rcases hz with hw | hc
    · exact hwf z hw
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      exact hFloor m j z hj
  refine hFrozen hH hR hs hsu witness hwm.isOpen cut (fun m j => (hModel m j).isOpen)
    initialFootprint (initialCollar c) (initialFootprint_pairwise hl) (initialCollar_disjoint hl)
    hOut (fun m j _ hz => (initialCut_support_and_depth B hl j (σ j) (flip j) m hz).1) hws i
    (fun m => initialArray_outwardPhaseModels B hl hK (le_refl M) (le_refl _) hτK P hlH
      hwu hws hwd hwf hwm σ flip m) (fun m j => hShapeCut m (i j)) hFloorF
    x r hx hxR hr hWin T E hCover (octadicCoarseSide L) (fun m => N*octadicListLength L D m)
    ?_ hδε hDiscard
  intro j e he
  let R₀ := R+u+1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith
  have hB m : W m j ⊆ ball 0 R₀ := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    have h := dist_triangle y (x m j) 0
    rw [dist_zero_right, dist_zero_right] at h
    dsimp [R₀]
    linarith [mem_ball.mp hy.2, hxR m j, (hr m j).2]
  refine hCut hK P hl (i j) (σ (i j)) (flip (i j)) hL hR₀ (R := R₀+1) (W · j)
    (fun m => (isOpen_initialArray B hl hwm.isOpen σ flip m).measurableSet.compl.inter
      measurableSet_ball) hB ?_ hD N he
  filter_upwards [(tendsto_octadicCoarseSide_zero hL).eventually_lt_const (half_pos hs),
    (tendsto_octadicCoarseSide_zero hL).eventually_lt_const (by norm_num : (0:ℝ) < 1)]
    with m hm hm' y hy z hz
  have hDist := (dist_triangle z y (x m j)).trans_lt
    (by linarith [mem_closedBall.mp hz, mem_ball.mp hy.2, (hr m j).1] :
      dist z y+dist y (x m j) < r m j)
  refine ⟨hWin m j (mem_ball.mpr (hDist.trans
    (lt_mul_of_one_lt_left (hs.trans_le (hr m j).1) hΛ))), ?_⟩
  exact mem_ball.mpr ((dist_triangle z y 0).trans_lt
    (by linarith [mem_closedBall.mp hz, mem_ball.mp (hB m hy)]))

end
end ABG5.HighSeedReference
