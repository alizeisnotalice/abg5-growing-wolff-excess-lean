module

public import ABG5.HighSeedDiscardFlux
public import ABG5.HighSeedTunableCollarWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

/-- The tunable collar, together with every installed cutoff, still contains the
common upper half-space. -/
theorem tunableInitialArray_upper (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (_hc : 0 ≤ c) (hr : 0 ≤ r)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    upperHalfSpace 2 ⊆ initialArray B hl (tunableCollarWitness c r) σ flip m :=
  fun _ hx => Or.inl (tunableCollarWitness_upper c r hr hx)

/-- The common floor for the tunable array is independent of the witness radius
once `r ≤ c / 16`. -/
theorem tunableInitialArray_floor (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (_hc : 0 ≤ c) (hr : 0 ≤ r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    ∀ z ∈ initialArray B hl (tunableCollarWitness c r) σ flip m,
      -max (l/10) (c/256) ≤ planarHeight z := by
  intro z hz
  rcases hz with hw | hcuts
  · have h := tunableCollarWitness_floor hr hw
    have hrc' : r/16 ≤ c/256 := by linarith
    exact (neg_le_neg (le_max_right _ _)).trans ((neg_le_neg hrc').trans h.le)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hcuts
    exact (neg_le_neg (le_max_left _ _)).trans (placed_fluid_floor B hl i (σ i) (flip i) z
      (image_mono ((motion B).widthCutoff_subset_fluid () m) hi))

/-- The wall-envelope estimate on the full frontier of the tunable array.
This is radius-free; the only use of the radius is its support/depth lemma. -/
theorem tunableInitialArray_frontier_envelope (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) {z : Ambient 3}
    (hz : z ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m)) :
    -wallEnvelope (initialPartition l c) (dropLast z) ≤ planarHeight z ∧ planarHeight z ≤ 0 := by
  let Q := initialPartition l c
  let F := initialArray B hl (tunableCollarWitness c r) σ flip m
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
      · have h := tunableCollarWitness_support_and_depth hc hc₁ hr hrc ⟨hw,hUp⟩
        rw [wallEnvelope_at Q hPairs (i := none) h.1]
        exact h.2.2
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hc'
        have h := initialCut_support_and_depth B hl i (σ i) (flip i) m ⟨hi,hUp⟩
        rw [wallEnvelope_at Q hPairs (i := some i) h.1]
        exact h.2
  refine ⟨closure_minimal hFluid (isClosed_le (hCont.comp (continuous_dropLast 2)).neg
    continuous_planarHeight) (frontier_subset_closure hz), le_of_not_gt ?_⟩
  intro hp
  apply hz.2
  rw [(isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m).interior_eq]
  exact tunableInitialArray_upper B hl hc.le hr.le σ flip m hp

private theorem tunable_unit_compl_nonempty : (sweepUnitBase 2)ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1:ℝ)), fun h => ?_⟩
  have hh : |(1:ℝ)| < 1/2 := h 0
  norm_num at hh

private theorem tunableInitialEnvelope_le_unit (hl : 0 < l) (hc : 0 < c) (y : Ambient 2) :
    wallEnvelope (initialPartition l c) y ≤ infDist y (sweepUnitBase 2)ᶜ / 8 := by
  unfold wallEnvelope
  split
  · exact div_le_div_of_nonneg_right (infDist_le_infDist_of_subset
      (compl_subset_compl.mpr (initialPartition_subset_unit hl hc _)) tunable_unit_compl_nonempty) (by norm_num)
  · exact div_nonneg infDist_nonneg (by norm_num)

/-- The physical root of the tunable array has the same fixed thin envelope. -/
theorem tunableInitialArray_root_thin (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    doublePyramidRoot (initialArray B hl (tunableCollarWitness c r) σ flip m) 0 1 (1/4) ⊆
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
  have hEnv := tunableInitialArray_frontier_envelope B hl hc hc₁ hr hrc σ flip m hz.1
  have hOrd := tunableInitialEnvelope_le_unit hl hc (dropLast z)
  refine ⟨hp.le,?_⟩
  rw [show pyramidHeight (0 : Ambient 3) z = -planarHeight z by
    simp only [pyramidHeight, PiLp.zero_apply, sub_zero, planarHeight]
    exact abs_of_nonpos hEnv.2]
  linarith only [hGapDist, hEnv.1, hOrd]

/-- Closed microcell faces retain the same local thin estimate for every
admissible tunable witness radius. -/
theorem tunableInitialArray_closed_cell_thin (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) {z : Ambient 3}
    (hz : z ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m))
    (hCollar : dropLast z ∉ initialCollar c)
    (hCell : ∀ k, |dropLast z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2) :
    z ∈ closedThinPyramid (initialCenter i) l (1/8) := by
  have hEnv := tunableInitialArray_frontier_envelope B hl hc hc₁ hr hrc σ flip m hz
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

/-- The discarded collar and closed microcell seams lie in the same finite-type
tube cover, uniformly in the independent witness radius. -/
theorem tunableInitialDiscard_tube_cover (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    {w u : ℝ} (hw : c+l < w) (hu : 0 < u)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    initialDiscard (initialArray B hl (tunableCollarWitness c r) σ flip m) l c w u ⊆
      (⋃ e : InitialWall, entryTube (pyramidWallEdge 0 1 e.1 e.2) (w*5) ∩ ball 0 5) ∪
      ⋃ j : InitialCell l c × InitialWall,
        entryTube (pyramidWallEdge (initialCenter j.1) l j.2.1 j.2.2) (u*(5*l)) ∩
          ball (initialCenter j.1) (5*l) := by
  intro z hz
  by_cases hWall : z ∈ pyramidWallStrip 0 1 w
  · apply Or.inl
    have hThin := tunableInitialArray_root_thin B hl hc hc₁ hr hrc σ flip m hz.1
    obtain ⟨k,hk⟩ := hWall
    obtain ⟨e,he⟩ := thin_pyramid_wall_tube (by norm_num : (0:ℝ) ≤ 1/8) hThin k hk
    have hB := closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
      (show (0:ℝ) ≤ 1/8 by norm_num) hThin
    refine mem_iUnion.mpr ⟨(k,e), ?_, (ball_subset_ball (by norm_num) hB)⟩
    exact lt_of_lt_of_le he (by linarith : (1+(1:ℝ)/8)*w ≤ w*5)
  · apply Or.inr
    have hRet := hz.2.resolve_left hWall
    obtain ⟨i,hi⟩ := exists_initialClosedCell hl hw hWall
    have hzCollar : dropLast z ∉ initialCollar c := by
      intro hz'
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz'.2
      have hg : w ≤ pyramidWallGap 0 1 k z := le_of_not_gt fun h => hWall ⟨k,h⟩
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at hg
      change 1/2-c < |z k.castSucc| at hk
      linarith
    have hLocal := tunableInitialArray_closed_cell_thin B hl hc hc₁ hr hrc σ flip m i hz.1.1 hzCollar hi
    have hzStrip : ∃ k : Fin 2, pyramidWallGap (initialCenter i) l k z < u*l := by
      by_contra! hh
      exact hRet (mem_iUnion.mpr ⟨i,hh⟩)
    obtain ⟨k,hk⟩ := hzStrip
    obtain ⟨e,he⟩ := thin_pyramid_wall_tube (by norm_num : (0:ℝ) ≤ 1/8) hLocal k hk
    have hb := closedThinPyramid_subset_ball (by decide : 0 < 2) hl
      (show (0:ℝ) ≤ 1/8 by norm_num) hLocal
    have hBound : (2+2:ℝ)*((1+1/8)*l) ≤ 5*l := by linarith
    refine mem_iUnion.mpr ⟨(i,k,e), ?_, ball_subset_ball hBound hb⟩
    exact lt_of_lt_of_le he (by nlinarith [mul_nonneg hu.le hl.le] : (1+(1:ℝ)/8)*(u*l) ≤ u*(5*l))

/-- Uniform actual planar entrance decay for the tunable outer collar and all
microcell seams. Neither the exponent nor the constants depend on the radius. -/
theorem uniform_tunableInitialDiscard_planar_flux (B : GeneratorBounds t) :
    ∃ A₀ A₁ γ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 0 < γ ∧
      ∀ {l c r w u : ℝ} (hl : 0 < l), l ≤ 1 → 0 < c → c ≤ 1/4 →
        0 < r → r ≤ c/16 → c+l < w → w < 1 → 0 < u → u < 1 →
        ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
          (m : ℕ),
          planarEntranceMeasure (isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m)
            (initialDiscard (initialArray B hl (tunableCollarWitness c r) σ flip m) l c w u) ≤
            ENNReal.ofReal (A₀*w^γ + A₁*u^γ) := by
  obtain ⟨K,hK,hModel⟩ := exists_initialArray_tunableCollarWitness_phase B
  let K' := 80*K^2
  let M := (K'+3)*(32*K')
  have hK' : 1 ≤ K' := by dsimp [K']; nlinarith
  obtain ⟨A,γ,hA,hγ,hTube⟩ := uniform_phase_recorded_seam_decay (n := 1)
    hK' (le_refl M) (le_refl (0:ℝ)) (by positivity) (H := 1/10) (by norm_num)
    0 (R₀ := 15) (by norm_num)
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound 3 (δ := 1) (R := 10)
    (by norm_num) (by norm_num)
  let Q₀ := Fintype.card InitialWall
  let A₀ := A*(Q₀:ℝ)
  let A₁ := A*((Q+1)*Q₀:ℕ)
  have hQ₀ : (0:ℝ) < Q₀ := by norm_num [Q₀, Fintype.card_prod]
  refine ⟨A₀,A₁,γ,by positivity,by positivity,hγ,?_⟩
  intro l c r w u hl hl₁ hc hc₁ hr hrc hw hw₁ hu hu₁ σ flip m
  let F := initialArray B hl (tunableCollarWitness c r) σ flip m
  let hF := isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m
  let μ := planarEntranceMeasure hF
  have hShape : OutwardPhaseModels 2 K' M 0 F := hModel hl hc hc₁ hr hrc σ flip m
  have hFloor : ∀ z ∈ F, -(1/10) ≤ planarHeight z := by
    intro z hz
    have hb : max (l/10) (c/256) ≤ 1/10 := max_le (by linarith) (by linarith)
    exact (neg_le_neg hb).trans (tunableInitialArray_floor B hl hc.le hr.le hrc σ flip m z hz)
  have hOuter := hTube hF hShape hFloor (fun e : InitialWall => pyramidWallDirection e.1)
    (fun e => pyramidWallDirection_codim e.1) (fun e => pyramidWallOrigin 0 1 e.1 e.2)
    (fun _ => 0) 5 (by norm_num) (fun _ => ball_subset_ball (by norm_num)) Q₀
    (fun _ => (Set.ncard_le_ncard (subset_univ _)).trans_eq (by simp [Q₀])) w (by linarith) hw₁
  let ct := initialCenter (l := l) (c := c)
  have hCount x : ({i : InitialCell l c | x ∈ ball (ct i) (2*(5*l))} : Set (InitialCell l c)).ncard ≤ Q+1 := by
    have hs (i j : InitialCell l c) (hij : i ≠ j) : 1*l ≤ dist (ct i) (ct j) := by
      rw [one_mul]
      exact initialCenter_separated hl i j hij
    have hh := hQ ct hl hs x
    rw [show 2*(5*l) = 10*l by ring]
    exact hh.trans (Nat.le_succ Q)
  have hSeam := hTube hF hShape hFloor
    (fun j : InitialCell l c × InitialWall => pyramidWallDirection j.2.1)
    (fun j => pyramidWallDirection_codim j.2.1)
    (fun j => pyramidWallOrigin (ct j.1) l j.2.1 j.2.2) (fun j => ct j.1)
    (5*l) (by positivity) (fun j => initialCenter_enclosing hl hl₁ hc.le j.1)
    ((Q+1)*Q₀) (recording_overlap_with_edge_types ct (2*(5*l)) (Q+1) hCount) u hu hu₁
  have hCover := tunableInitialDiscard_tube_cover B hl hc hc₁ hr hrc hw hu σ flip m
  refine (measure_mono (μ := μ) hCover).trans ((measure_union_le _ _).trans ?_)
  apply (add_le_add hOuter hSeam).trans_eq
  have hwPos : 0 < w := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Choose collar width and relative seam width once.  Every pitch in the
full interval and every independently chosen admissible witness radius has
discarded planar entrance flux below the prescribed budget. -/
theorem exists_tunableInitialDiscard_planar_flux_lt (B : GeneratorBounds t)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ w u : ℝ, 0 < w ∧ w < 1/2 ∧ 0 < u ∧ u ≤ 1/2 ∧
      ∀ {l r : ℝ} (hl : 0 < l), l < w/2 → 0 < r → r ≤ (w/2)/16 →
        ∀ (σ : InitialCell l (w/2) → Equiv.Perm (Fin 2))
          (flip : InitialCell l (w/2) → Fin 2 → Bool) (m : ℕ),
          planarEntranceMeasure
              (isOpen_initialArray B hl (tunableCollarWitness_uniform (w/2) r).isOpen σ flip m)
              (initialDiscard (initialArray B hl (tunableCollarWitness (w/2) r) σ flip m)
                l (w/2) w u) < ε := by
  obtain ⟨A₀,A₁,γ,_,_,hγ,hFlux⟩ := uniform_tunableInitialDiscard_planar_flux B
  obtain ⟨w,u,hw,hw₁,hu,hu₁,hBudget,_⟩ :=
    exists_frozen_lattice_widths_for_budget (A₀ := A₀) (A₁ := A₁) hγ hγ (by norm_num : (0:ℝ) < 1) hε
  refine ⟨w,u,hw,by simpa using hw₁,hu,hu₁,?_⟩
  intro l r hl hlw hr hrc σ flip m
  have hw' : w < 1/2 := by simpa using hw₁
  exact (hFlux hl (by linarith) (by linarith) (by linarith) hr hrc
    (by linarith) (by linarith) hu (by linarith) σ flip m).trans_lt
      (by simpa only [div_one] using hBudget)

end
end ABG5.HighSeedReference
