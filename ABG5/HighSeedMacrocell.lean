module

public import ABG5.HighSeedAperture
public import ABG5.InitialMacrocellWindows

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout ABG4.SixFaces
open Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

abbrev InitialCell (l c : ℝ) := g26CellIndices 2 l c

def initialFootprint (i : InitialCell l c) : Set (Ambient 2) :=
  sweepMicrocell (g26LatticeOrigin 2) l i.val

def initialCollar (c : ℝ) : Set (Ambient 2) :=
  sweepUnitBase 2 ∩ ⋃ k : Fin 2, {x | 1/2-c < |x k|}

theorem isOpen_initialCollar (c : ℝ) : IsOpen (initialCollar c) := by
  unfold initialCollar
  rw [sweepUnitBase_eq_microcell]
  exact (isOpen_sweepMicrocell _ _ _).inter (isOpen_iUnion fun k =>
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k).abs)

theorem initialFootprint_pairwise (hl : 0 < l) :
    Pairwise fun i j : InitialCell l c => Disjoint (initialFootprint i) (initialFootprint j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply hij
  exact Subtype.ext (eq_of_mem_open_and_closed_sweepMicrocells _ hl (fun k => (hi k).le) hj)

theorem initialCollar_disjoint (hl : 0 < l) (i : InitialCell l c) :
    Disjoint (initialCollar c) (initialFootprint i) := by
  apply Set.disjoint_left.mpr
  intro x hx hi
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx.2
  exact (not_lt_of_ge (g26Microcell_inside_collared hl i hi k)) hk

def initialPlacement (hl : 0 < l) (i : InitialCell l c)
    (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) : Ambient 3 ≃ₜ Ambient 3 :=
  exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin 2) l i.val) hl
    (sweepSignedOrientation σ flip)

def initialCut (B : GeneratorBounds t) (hl : 0 < l) (i : InitialCell l c)
    (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (m : ℕ) : Set (Ambient 3) :=
  initialPlacement hl i σ flip '' (motion B).widthCutoff () m

theorem initialPlacement_upper (hl : 0 < l) (i : InitialCell l c)
    (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) :
    initialPlacement hl i σ flip '' upperHalfSpace 2 = upperHalfSpace 2 :=
  sweep_horizon_similarity_image _ (g26Center_height l c i) hl σ flip

theorem initialCut_upper (B : GeneratorBounds t) (hl : 0 < l) (i : InitialCell l c)
    (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (m : ℕ) :
    upperHalfSpace 2 ⊆ initialCut B hl i σ flip m :=
  (initialPlacement_upper hl i σ flip).symm.subset.trans (image_mono subset_union_left)

theorem initialCut_uniform (B : GeneratorBounds t) {K : ℝ}
    (P : SweepPredecessorGeometry (motion B) () K (1/10)) (hl : 0 < l)
    (i : InitialCell l c) (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (m : ℕ) :
    UniformPhaseModel (initialCut B hl i σ flip m) K :=
  (P.uniform_cutoff m).exitSimilarity_image _ hl _

theorem placed_fluid_floor (B : GeneratorBounds t) (hl : 0 < l) (i : InitialCell l c)
    (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) :
    ∀ x ∈ initialPlacement hl i σ flip '' (motion B).fluid (), -(l/10) ≤ planarHeight x := by
  rintro _ ⟨x,hx,rfl⟩
  rw [show planarHeight (initialPlacement hl i σ flip x) = l*planarHeight x
    from sweepPlaced_height _ hl i.val σ flip x]
  rw [fluid_eq_highGraft] at hx
  have hh := mul_le_mul_of_nonneg_left
    (horizontalRoot_bounded_below (mixedGraft_topology B 1).1 x hx) hl.le
  change l * (-(1/10:ℝ)) ≤ l*planarHeight x at hh
  linarith

theorem initialCut_support_and_depth (B : GeneratorBounds t) (hl : 0 < l)
    (i : InitialCell l c) (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (m : ℕ)
    {y : Ambient 3} (hy : y ∈ initialCut B hl i σ flip m \ upperHalfSpace 2) :
    dropLast y ∈ initialFootprint i ∧
      -(infDist (dropLast y) (initialFootprint i)ᶜ/8) ≤ planarHeight y := by
  obtain ⟨x,hx,rfl⟩ := hy.1
  have hHeight := sweepPlaced_height (g26LatticeOrigin 2) hl i.val σ flip x
  have hPlanar : planarHeight x ≤ 0 := by
    apply le_of_not_gt
    intro hp
    apply hy.2
    change 0 < planarHeight (initialPlacement hl i σ flip x)
    rw [show planarHeight (initialPlacement hl i σ flip x) = l*planarHeight x from hHeight]
    exact mul_pos hl hp
  have hFluid := (motion B).widthCutoff_subset_fluid () m hx
  refine ⟨(sweepPlaced_mem_microcell_iff _ hl i.val σ flip x).mpr
    (sweep_nonpositive_mem_unitBase ((motion B).open_fluid ()) (wall_depth B) hFluid hPlanar), ?_⟩
  have hDist : infDist (dropLast (initialPlacement hl i σ flip x)) (initialFootprint i)ᶜ =
      l*infDist (dropLast x) (sweepUnitBase 2)ᶜ :=
    sweepPlaced_depth_distance (g26LatticeOrigin 2) hl i.val σ flip x
  rw [hDist, show planarHeight (initialPlacement hl i σ flip x) = l*planarHeight x from hHeight]
  have h := mul_le_mul_of_nonneg_left (wall_depth B x hFluid) hl.le
  have hI := mul_nonneg hl.le (infDist_nonneg (x := dropLast x) (s := (sweepUnitBase 2)ᶜ))
  nlinarith only [h,hI]

/-- Every installed cutoff has the same limiting concentration exponent.
The comparison region lies above its own open microcell. -/
theorem exists_initialCut_grid_concentration (B : GeneratorBounds t) (H : HighSiteEstimates B) :
    ∃ d : ℝ, 2 + 21667200125/953884995657993 < d ∧
      ∀ {K l c : ℝ}, 3 ≤ K → SweepPredecessorGeometry (motion B) () K (1/10) →
        ∀ (hl : 0 < l) (i : InitialCell l c) (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool)
          {L R₀ R : ℝ}, 0 < L → 0 < R₀ →
        ∀ (V : ℕ → Set (Ambient 3)), (∀ m, MeasurableSet (V m)) →
          (∀ m, V m ⊆ ball 0 R₀) →
          (∀ᶠ m in atTop, ∀ x ∈ V m, closedBall x (octadicCoarseSide L m) ⊆
            sweepOldRegion (g26LatticeOrigin 2) l i.val R) →
          ∀ {D : ℝ}, D < d → ∀ (N : ℕ) {ε : ENNReal}, 0 < ε →
            ∀ᶠ m in atTop, ∀ S : Finset (Grid 3), S.card ≤ N * octadicListLength L D m →
              planarEntranceMeasure ((initialPlacement hl i σ flip).isOpenMap _
                ((motion B).isOpen_widthCutoff () m))
                (V m ∩ cellEvent (octadicCoarseSide L m) S) < ε := by
  obtain ⟨d,hd,hExact⟩ := exists_finitePole_aperture_dimension B H
  refine ⟨d,hd,?_⟩
  intro K l c hK P hl i σ flip L R₀ R hL hR₀ V hV hVR hclear D hD N ε hε
  let o := sweepPredecessorCenter (g26LatticeOrigin 2) l i.val
  let O := sweepSignedOrientation σ flip
  let f := initialPlacement hl i σ flip
  let p := f mountPoint
  have hp : p ∈ upperHalfSpace 2 := by
    rw [← initialPlacement_upper hl i σ flip]
    exact mem_image_of_mem f mountPoint_oldFluid.2
  have hMass : harmonicMeasure (f '' (motion B).fluid ()) p (f '' aperture B) ≠ 0 := by
    change harmonicMeasure (exitSimilarity o hl O '' (motion B).fluid ())
      (exitSimilarity o hl O mountPoint) (exitSimilarity o hl O '' aperture B) ≠ 0
    rw [harmonicMeasure_similarity_apply_image o hl O ((motion B).open_fluid ())
      (measurableSet_aperture B)]
    exact aperture_mass_ne_zero B mountPoint_oldFluid.2
  have hLocal := harmonicAperture_exact_dimension_similarity ((motion B).open_fluid ())
    (measurableSet_aperture B) mountPoint o hl O (hExact mountPoint mountPoint_oldFluid.2)
  exact actual_predecessor_octadic_cutoff_small_lists_three (motion B) (motion_mounted B)
    () o hl O (one_div_pos.mpr (by linarith : 0 < K)) (by positivity : 0 ≤ l/10) hL hR₀
    (fun m => initialCut_upper B hl i σ flip m) (placed_fluid_floor B hl i σ flip)
    (fun m => (initialCut_uniform B P hl i σ flip m).corkscrews) hp
    (isOpen_sweepOldRegion _ _ _ _).measurableSet
    (Metric.isBounded_ball.subset inter_subset_right)
    (sweepPlaced_frontier_carrier (aperture_carrier B) _ hl i.val σ flip R)
    hMass hLocal V hV hVR hclear (by linarith) hD N hε

/-- The first frozen macrolattice consists of literal three-dimensional width
cutoffs and a witness already mounted in its open outer collar. -/
def initialArray (B : GeneratorBounds t) (hl : 0 < l) (witness : Set (Ambient 3))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) : Set (Ambient 3) :=
  sameDimFrozenArray witness (fun i => initialCut B hl i (σ i) (flip i) m)

theorem initialArray_inter_prism (B : GeneratorBounds t) (hl : 0 < l)
    {witness : Set (Ambient 3)} (hw : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' initialCollar c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) :
    initialArray B hl witness σ flip m ∩ (dropLast ⁻¹' initialFootprint i) =
      initialCut B hl i (σ i) (flip i) m ∩ (dropLast ⁻¹' initialFootprint i) :=
  sameDimFrozenArray_inter_prism initialFootprint (initialCollar c)
    (initialFootprint_pairwise hl) (initialCollar_disjoint hl)
    (fun j => initialCut_upper B hl j (σ j) (flip j) m)
    (fun j _ hx => (initialCut_support_and_depth B hl j (σ j) (flip j) m hx).1) hw i

theorem initialArray_outwardPhaseModels (B : GeneratorBounds t) (hl : 0 < l)
    {K M τ H : ℝ} (hK : 3 ≤ K) (hM : (80*K^2+3)*(32*(80*K^2)) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*(80*K^2)^2))
    (P : SweepPredecessorGeometry (motion B) () K (1/10)) (hH : l/10 ≤ H)
    {witness : Set (Ambient 3)} (hwu : upperHalfSpace 2 ⊆ witness)
    (hws : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' initialCollar c)
    (hwd : ∀ x ∈ witness \ upperHalfSpace 2,
      -(infDist (dropLast x) (initialCollar c)ᶜ/8) ≤ planarHeight x)
    (hwf : ∀ x ∈ witness, -H ≤ planarHeight x) (hwm : UniformPhaseModel witness K)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) : OutwardPhaseModels 2 (80*K^2) M τ (initialArray B hl witness σ flip m) := by
  apply initialMacrocell_outwardPhaseModels initialFootprint (initialCollar c) hK hM hτ hτK
    (initialFootprint_pairwise hl) (initialCollar_disjoint hl)
    (fun i => isOpen_sweepMicrocell _ _ i.val) (isOpen_initialCollar c)
    (fun i => initialCut_upper B hl i (σ i) (flip i) m) hwu
    (fun i _ hx => (initialCut_support_and_depth B hl i (σ i) (flip i) m hx).1) hws
    (fun i _ hx => (initialCut_support_and_depth B hl i (σ i) (flip i) m hx).2) hwd
  · intro i x hx
    have h := placed_fluid_floor B hl i (σ i) (flip i) x
      (image_mono ((motion B).widthCutoff_subset_fluid () m) hx)
    linarith
  · exact hwf
  · exact fun i => initialCut_uniform B P hl i (σ i) (flip i) m
  · exact hwm

end
end ABG5.HighSeedReference
