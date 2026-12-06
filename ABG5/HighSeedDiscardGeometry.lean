module

public import ABG5.HighSeedCollarWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

def initialCenter (i : InitialCell l c) : Ambient 3 :=
  sweepPredecessorCenter (g26LatticeOrigin 2) l i.val

theorem initialCenter_coord (i : InitialCell l c) (k : Fin 2) :
    initialCenter i k.castSucc = sweepLatticeCenter (g26LatticeOrigin 2) l i.val k := by
  simp only [initialCenter, sweepPredecessorCenter, horizontalLayer, WithLp.ofLp_toLp,
    Fin.snoc_castSucc]

theorem initialCenter_height (i : InitialCell l c) : planarHeight (initialCenter i) = 0 :=
  g26Center_height l c i

def initialPartition (l c : ℝ) : Option (InitialCell l c) → Set (Ambient 2) :=
  fun j => j.elim (initialCollar c) initialFootprint

theorem initialPartition_disjoint (hl : 0 < l) :
    Pairwise fun i j : Option (InitialCell l c) => Disjoint (initialPartition l c i) (initialPartition l c j) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact initialCollar_disjoint hl j
  | some i =>
    cases j with
    | none => exact (initialCollar_disjoint hl i).symm
    | some j => exact initialFootprint_pairwise hl (fun h => hij (congrArg some h))

theorem initialPartition_subset_unit (hl : 0 < l) (hc : 0 < c) (i : Option (InitialCell l c)) :
    initialPartition l c i ⊆ sweepUnitBase 2 := by
  cases i with
  | none => exact inter_subset_left
  | some i =>
    intro x hx k
    exact (g26Microcell_inside_collared hl i hx k).trans_lt (by linarith)

theorem initialArray_upper (B : GeneratorBounds t) (hl : 0 < l) (hc : 0 ≤ c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    upperHalfSpace 2 ⊆ initialArray B hl (collarWitness c) σ flip m :=
  fun _ hx => Or.inl (collarWitness_upper hc hx)

theorem initialArray_floor (B : GeneratorBounds t) (hl : 0 < l) (hc : 0 ≤ c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    ∀ z ∈ initialArray B hl (collarWitness c) σ flip m, -max (l/10) (c/256) ≤ planarHeight z := by
  intro z hz
  rcases hz with hw | hcuts
  · exact (neg_le_neg (le_max_right _ _)).trans (collarWitness_floor hc z hw)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hcuts
    exact (neg_le_neg (le_max_left _ _)).trans (placed_fluid_floor B hl i (σ i) (flip i) z
      (image_mono ((motion B).widthCutoff_subset_fluid () m) hi))

theorem initialArray_frontier_envelope (B : GeneratorBounds t) (hl : 0 < l)
    (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) {z : Ambient 3} (hz : z ∈ frontier (initialArray B hl (collarWitness c) σ flip m)) :
    -wallEnvelope (initialPartition l c) (dropLast z) ≤ planarHeight z ∧ planarHeight z ≤ 0 := by
  let Q := initialPartition l c
  let F := initialArray B hl (collarWitness c) σ flip m
  have hPairs := initialPartition_disjoint (c := c) hl
  have hCont : Continuous (wallEnvelope Q) := by
    apply (show LipschitzWith (1/8) (wallEnvelope Q) from LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨wallEnvelope_lipschitz Q hPairs x y, dist_comm x y ▸ wallEnvelope_lipschitz Q hPairs y x⟩
  have hFluid : F ⊆ {x | -wallEnvelope Q (dropLast x) ≤ planarHeight x} := by
    intro x hx
    change -wallEnvelope Q (dropLast x) ≤ planarHeight x
    by_cases hUp : x ∈ upperHalfSpace 2
    · exact (neg_nonpos.mpr (wallEnvelope_nonneg Q _)).trans (show 0 < planarHeight x from hUp).le
    · rcases hx with hw | hc'
      · have h := collarWitness_support_depth hc hc₁ ⟨hw,hUp⟩
        rw [wallEnvelope_at Q hPairs (i := none) h.1]
        exact h.2
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hc'
        have h := initialCut_support_and_depth B hl i (σ i) (flip i) m ⟨hi,hUp⟩
        rw [wallEnvelope_at Q hPairs (i := some i) h.1]
        exact h.2
  refine ⟨closure_minimal hFluid (isClosed_le (hCont.comp (continuous_dropLast 2)).neg
    continuous_planarHeight) (frontier_subset_closure hz), le_of_not_gt ?_⟩
  intro hp
  apply hz.2
  rw [(isOpen_initialArray B hl (collarWitness_uniform c).isOpen σ flip m).interior_eq]
  exact initialArray_upper B hl hc.le σ flip m hp

private theorem unit_compl_nonempty : (sweepUnitBase 2)ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1:ℝ)), fun h => ?_⟩
  have hh : |(1:ℝ)| < 1/2 := h 0
  norm_num at hh

private theorem initialEnvelope_le_unit (hl : 0 < l) (hc : 0 < c) (y : Ambient 2) :
    wallEnvelope (initialPartition l c) y ≤ infDist y (sweepUnitBase 2)ᶜ / 8 := by
  unfold wallEnvelope
  split
  · exact div_le_div_of_nonneg_right (infDist_le_infDist_of_subset
      (compl_subset_compl.mpr (initialPartition_subset_unit hl hc _)) unit_compl_nonempty) (by norm_num)
  · exact div_nonneg infDist_nonneg (by norm_num)

theorem initialArray_root_thin (B : GeneratorBounds t) (hl : 0 < l)
    (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    doublePyramidRoot (initialArray B hl (collarWitness c) σ flip m) 0 1 (1/4) ⊆
      closedThinPyramid 0 1 (1/8) := by
  intro z hz k
  have hGap := hz.2 k
  have hp : 0 < pyramidWallGap (0 : Ambient 3) 1 k z := by
    have h : 0 ≤ pyramidHeight (0 : Ambient 3) z := abs_nonneg _
    linarith
  have hFoot : dropLast z ∈ sweepUnitBase 2 := by
    intro j
    have hh := hz.2 j
    have h : 0 ≤ pyramidHeight (0 : Ambient 3) z := abs_nonneg _
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at hh
    change |z j.castSucc| < 1/2
    linarith
  have hFoot' : dropLast z ∈ sweepMicrocell (g26LatticeOrigin 2) 1 (fun _ => 0) :=
    sweepUnitBase_eq_microcell 2 ▸ hFoot
  have hClosed (j : Fin 2) : |dropLast z j -
      sweepLatticeCenter (g26LatticeOrigin 2) 1 (fun _ => 0) j| ≤ 1/2 := (hFoot' j).le
  have hDist := sweepMicrocell_depth_le_gap (g26LatticeOrigin 2) (by norm_num : (0:ℝ) < 1)
    (fun _ => 0) hClosed k
  have hGapDist : infDist (dropLast z) (sweepUnitBase 2)ᶜ ≤ pyramidWallGap 0 1 k z := by
    rw [sweepUnitBase_eq_microcell]
    simpa [pyramidWallGap, sweepLatticeCenter, g26LatticeOrigin, dropLast] using hDist
  have hEnv := initialArray_frontier_envelope B hl hc hc₁ σ flip m hz.1
  have hOrd := initialEnvelope_le_unit hl hc (dropLast z)
  refine ⟨hp.le,?_⟩
  rw [show pyramidHeight (0 : Ambient 3) z = -planarHeight z by
    simp only [pyramidHeight, PiLp.zero_apply, sub_zero, planarHeight]
    exact abs_of_nonpos hEnv.2]
  linarith only [hGapDist, hEnv.1, hOrd]

theorem initialArray_closed_cell_thin (B : GeneratorBounds t) (hl : 0 < l)
    (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) {z : Ambient 3}
    (hz : z ∈ frontier (initialArray B hl (collarWitness c) σ flip m))
    (hCollar : dropLast z ∉ initialCollar c)
    (hCell : ∀ k, |dropLast z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2) :
    z ∈ closedThinPyramid (initialCenter i) l (1/8) := by
  have hEnv := initialArray_frontier_envelope B hl hc hc₁ σ flip m hz
  have hBound : wallEnvelope (initialPartition l c) (dropLast z) ≤
      infDist (dropLast z) (initialFootprint i)ᶜ/8 := by
    by_cases hi : dropLast z ∈ initialFootprint i
    · exact (wallEnvelope_at _ (initialPartition_disjoint hl) (i := some i) hi).le
    · have hNone : ¬∃ j, dropLast z ∈ initialPartition l c j := by
        rintro ⟨j,hj⟩
        cases j with
        | none => exact hCollar hj
        | some j =>
          have he : i = j := Subtype.ext (eq_of_mem_open_and_closed_sweepMicrocells _ hl hCell hj)
          exact hi (he ▸ hj)
      rw [wallEnvelope, dite_eq_right hNone, infDist_zero_of_mem hi, zero_div]
  intro k
  have hDist := sweepMicrocell_depth_le_gap (g26LatticeOrigin 2) hl i.val hCell k
  change infDist (dropLast z) (initialFootprint i)ᶜ ≤
      l/2 - |dropLast z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| at hDist
  have hGap : pyramidWallGap (initialCenter i) l k z =
      l/2 - |dropLast z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| := by
    rw [pyramidWallGap, initialCenter_coord]
    rfl
  refine ⟨by rw [hGap]; exact sub_nonneg.mpr (hCell k),?_⟩
  rw [hGap, show pyramidHeight (initialCenter i) z = -planarHeight z by
    change |planarHeight z-planarHeight (initialCenter i)| = _
    rw [initialCenter_height, sub_zero, abs_of_nonpos hEnv.2]]
  linarith only [hEnv.1, hBound, hDist]

/-- The floor index of every point away from the outer strip is installed,
including points on the common walls of closed microcells. -/
theorem exists_initialClosedCell (hl : 0 < l) {w : ℝ} (hw : c+l < w)
    {z : Ambient 3} (hz : z ∉ pyramidWallStrip 0 1 w) :
    ∃ i : InitialCell l c, ∀ k, |dropLast z k -
      sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2 := by
  have hcoord (k : Fin 2) : |dropLast z k| ≤ 1/2-w := by
    have h : w ≤ pyramidWallGap 0 1 k z := le_of_not_gt fun hk => hz ⟨k,hk⟩
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at h
    change |z k.castSucc| ≤ 1/2-w
    linarith
  have hInterval (k : Fin 2) : (g26FirstCell l c : ℝ) ≤
      (dropLast z k - g26LatticeOrigin 2 k)/l ∧
      (dropLast z k - g26LatticeOrigin 2 k)/l < (g26LastCell l c : ℝ)+1 := by
    obtain ⟨ha,hb⟩ := g26Lattice_fit_outer_width hl hw k
    exact ⟨(le_div_iff₀ hl).mpr (by linarith [(abs_le.mp (hcoord k)).1]),
      (div_lt_iff₀ hl).mpr (by linarith [(abs_le.mp (hcoord k)).2])⟩
  let j : Grid 2 := fun k => ⌊(dropLast z k - g26LatticeOrigin 2 k)/l⌋
  refine ⟨⟨j,mem_g26CellIndices.mpr fun k => ⟨Int.le_floor.mpr (hInterval k).1,
    Int.floor_le_iff.mpr (by simpa using (hInterval k).2)⟩⟩,?_⟩
  intro k
  have ha := (le_div_iff₀ hl).mp (Int.floor_le ((dropLast z k - g26LatticeOrigin 2 k)/l))
  have hb := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((dropLast z k - g26LatticeOrigin 2 k)/l))
  change |dropLast z k - (g26LatticeOrigin 2 k + ((j k:ℝ)+1/2)*l)| ≤ l/2
  dsimp [j]
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb]

end
end ABG5.HighSeedReference
