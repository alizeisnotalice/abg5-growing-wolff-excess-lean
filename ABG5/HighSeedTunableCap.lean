module

public import ABG5.HighSeedTunableCollarWitness
public import ABG5.HighSeedAffine
public import ABG5.PhaseUniformization

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

private theorem root_base_compl_nonempty : (sweepUnitBase 2)ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 fun _ : Fin 2 => (1:ℝ), ?_⟩
  intro h
  have h0 := h (0 : Fin 2)
  change |(1:ℝ)| < 1/2 at h0
  norm_num at h0

/-- In this unit cube the relative distance aperture has exactly the
strict affine facet inequalities of the physical double pyramid. -/
theorem initialResetDoublePyramid_eq_rootDoublePyramid {b : ℝ} (hb : 0 < b) :
    resetDoublePyramid (sweepUnitBase 2) b = rootDoublePyramid (0 : Ambient 3) 1 b := by
  ext z
  constructor
  · intro hz j
    have hp : dropLast z ∈ sweepUnitBase 2 := by
      by_contra hn
      have hZero : resetWall (sweepUnitBase 2) z = 0 := infDist_zero_of_mem hn
      have h : |z (Fin.last 2)| < b*resetWall (sweepUnitBase 2) z := hz
      rw [hZero,mul_zero] at h
      exact (abs_nonneg _).not_gt h
    have hp' : dropLast z ∈ sweepMicrocell (g26LatticeOrigin 2) 1 (fun _ => 0) :=
      sweepUnitBase_eq_microcell 2 ▸ hp
    have hg := sweepMicrocell_depth_le_gap (g26LatticeOrigin 2) one_pos (fun _ => 0)
      (fun i => (hp' i).le) j
    have hGap : resetWall (sweepUnitBase 2) z ≤ pyramidWallGap 0 1 j z := by
      rw [resetWall,sweepUnitBase_eq_microcell]
      simpa [pyramidWallGap,sweepLatticeCenter,g26LatticeOrigin,dropLast] using hg
    have h : |z (Fin.last 2)| < b*resetWall (sweepUnitBase 2) z := hz
    simpa only [pyramidHeight, PiLp.zero_apply, sub_zero] using
      h.trans_le (mul_le_mul_of_nonneg_left hGap hb.le)
  · intro hz
    let p := dropLast z
    have hOpen : IsOpen (sweepUnitBase 2) := by
      rw [sweepUnitBase_eq_microcell]
      exact isOpen_sweepMicrocell _ _ _
    obtain ⟨q,hq,hDist⟩ := hOpen.isClosed_compl.exists_infDist_eq_dist root_base_compl_nonempty p
    obtain ⟨j,hj⟩ : ∃ j : Fin 2, (1:ℝ)/2 ≤ |q j| := by
      by_contra! h
      exact hq h
    have hCoord : |q j-p j| ≤ dist p q := by
      rw [dist_comm]
      exact (Real.dist_eq _ _).symm ▸ PiLp.dist_apply_le q p j
    have hGap : pyramidWallGap 0 1 j z ≤ resetWall (sweepUnitBase 2) z := by
      simp only [resetWall,pyramidWallGap,PiLp.zero_apply,sub_zero]
      change (1:ℝ)/2 - |p j| ≤ infDist p (sweepUnitBase 2)ᶜ
      rw [hDist]
      linarith [abs_sub_abs_le_abs_sub (q j) (p j)]
    change |z (Fin.last 2)| < b*resetWall (sweepUnitBase 2) z
    have ht := (hz j).trans_le (mul_le_mul_of_nonneg_left hGap hb.le)
    simpa only [pyramidHeight, PiLp.zero_apply, sub_zero] using ht

theorem finiteAffine_initialResetDoublePyramid {b : ℝ} (hb : 0 < b) :
    FiniteAffineSet (resetDoublePyramid (sweepUnitBase 2) b) := by
  rw [initialResetDoublePyramid_eq_rootDoublePyramid hb]
  let H : Ambient 3 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 2)
  let X (j : Fin 2) : Ambient 3 →L[ℝ] ℝ := EuclideanSpace.proj j.castSucc
  let C (j : Fin 2) : Set (Ambient 3) :=
    ({z | (H+b • X j) z < b/2} ∩ {z | (H-b • X j) z < b/2}) ∩
    ({z | (-H+b • X j) z < b/2} ∩ {z | (-H-b • X j) z < b/2})
  have hC (j : Fin 2) : FiniteAffineSet (C j) :=
    ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _)).inter
      ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _))
  have hEq : rootDoublePyramid (0 : Ambient 3) 1 b = ⋂ j ∈ (univ : Set (Fin 2)), C j := by
    ext z
    simp only [rootDoublePyramid, mem_ofPred_eq, mem_iInter, mem_univ, forall_const]
    apply forall_congr'
    intro j
    simp only [C,pyramidHeight,pyramidWallGap,PiLp.zero_apply,sub_zero,one_div,mem_inter_iff,mem_ofPred_eq,
      add_apply,sub_apply,neg_apply,
      smul_apply,smul_eq_mul]
    change |H z| < b*(2⁻¹ - |X j z|) ↔
      ((H z + b*X j z < b/2) ∧ (H z-b*X j z < b/2)) ∧
        ((-H z+b*X j z < b/2) ∧ (-H z-b*X j z < b/2))
    have hB (a : ℝ) : b*(2⁻¹ - |a|) = b/2-b*|a| := by ring
    rw [hB]
    constructor
    · intro h
      have hp := le_abs_self (H z)
      have hn := neg_le_abs (H z)
      have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (X j z)) hb.le
      have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (X j z)) hb.le
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      rcases le_or_gt 0 (H z) with hp | hp <;> rcases le_or_gt 0 (X j z) with hx | hx
      · rw [abs_of_nonneg hp,abs_of_nonneg hx]; linarith
      · rw [abs_of_nonneg hp,abs_of_neg hx]; linarith
      · rw [abs_of_neg hp,abs_of_nonneg hx]; linarith
      · rw [abs_of_neg hp,abs_of_neg hx]; linarith
  rw [hEq]
  exact FiniteAffineSet.finite_inter finite_univ C (fun j _ => hC j)

theorem affine_tunableCollarWitness (c r : ℝ) : FiniteAffineSet (tunableCollarWitness c r) := by
  rw [tunableCollarWitness_eq_image]
  have h := (NormalWitness.affine_fluid (d := 2) (by norm_num : (0:ℝ) < 1/16) r).similarity_image
    (planeEmbed (collarCenter c)) (r := 1) zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  change FiniteAffineSet ((fun x ↦ planeEmbed (collarCenter c)+(1:ℝ) • x) '' _) at h
  change FiniteAffineSet ((fun x ↦ planeEmbed (collarCenter c)+x) '' _)
  simpa only [one_smul] using h

theorem affine_initialArray_tunableCollarWitness {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    FiniteAffineSet (initialArray B hl (tunableCollarWitness c r) σ flip m) := by
  let A (i : InitialCell l c) := initialCut B hl i (σ i) (flip i) m
  have ha (i : InitialCell l c) : FiniteAffineSet (A i) :=
    (affine_motion_widthCutoff B m).similarity_image _ hl _
  have hu := FiniteAffineSet.finite_union (Set.finite_univ : (univ : Set (InitialCell l c)).Finite)
    A (fun i _ ↦ ha i)
  simpa [initialArray,sameDimFrozenArray,A] using (affine_tunableCollarWitness c r).union hu

/-- The clipped physical insertion. Above the plane the clipping
only discards points supplied by the unchanged upper half-space. -/
def initialTunableCap (D : Set (Ambient 3)) (b : ℝ) : Set (Ambient 3) :=
  D ∩ resetDoublePyramid (sweepUnitBase 2) b

theorem initialTunableCap_union_upper {D : Set (Ambient 3)} {η b : ℝ}
    (hUp : upperHalfSpace 2 ⊆ D) (hThin : D \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η)
    (hηb : η ≤ b) :
    upperHalfSpace 2 ∪ initialTunableCap D b = D := by
  refine (union_subset hUp inter_subset_left).antisymm ?_
  intro z hz
  by_cases hu : z ∈ upperHalfSpace 2
  · exact Or.inl hu
  · refine Or.inr ⟨hz,?_⟩
    exact (hThin ⟨hz,hu⟩).trans_le (mul_le_mul_of_nonneg_right hηb infDist_nonneg)

theorem isOpen_initialTunableCap {D : Set (Ambient 3)} (hD : IsOpen D) (b : ℝ) :
    IsOpen (initialTunableCap D b) := hD.inter (isOpen_resetDoublePyramid _ _)

theorem affine_initialTunableCap {D : Set (Ambient 3)} (hD : FiniteAffineSet D) {b : ℝ} (hb : 0 < b) :
    FiniteAffineSet (initialTunableCap D b) := hD.inter (finiteAffine_initialResetDoublePyramid hb)

theorem initialTunableCap_subset_closedThin {D : Set (Ambient 3)} {b : ℝ} (hb : 0 < b) :
    initialTunableCap D b ⊆ closedThinPyramid 0 1 b :=
  inter_subset_right.trans (unitResetDoublePyramid_subset_closedThin hb)

theorem initialTunableCap_lower_subset_closedThin {D : Set (Ambient 3)} {η b : ℝ}
    (hη : 0 < η) (hThin : D \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η) :
    initialTunableCap D b \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η :=
  fun _ hz => unitResetDoublePyramid_subset_closedThin hη (hThin ⟨hz.1.1,hz.2⟩)

theorem isCompact_closure_initialTunableCap (D : Set (Ambient 3)) {b : ℝ} (hb : 0 < b) :
    IsCompact (closure (initialTunableCap D b)) := by
  have hBound := (initialTunableCap_subset_closedThin (D := D) hb).trans
    (closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1) hb.le)
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_ball.subset hBound).closure


/-- The full cap has a uniform elementary radius bound. -/
theorem initialTunableCap_norm_le {D : Set (Ambient 3)} {b : ℝ} (hb : 0 < b)
    {z : Ambient 3} (hz : z ∈ initialTunableCap D b) :
    ‖z‖ ≤ 4*(1+b) := by
  have h := closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
    hb.le (initialTunableCap_subset_closedThin hb hz)
  have h' : dist z 0 < 4*(1+b) := by simpa [show (2:ℝ)+2=4 by norm_num] using h
  simpa only [dist_zero_right] using h'.le

/-- Uniform global phase models for the literal clipped cap. The
uniformity constant is selected before the collar, pitch or cutoff.
The old high-generator pieces, pole and normal windows refer to the
unchanged upper-adjoined fluid. -/
theorem exists_initialTunableCap_geometry {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    ∃ K ≥ (8:ℝ), ∃ U ≥ (3:ℝ), ∀ {c η : ℝ}, 0 < c → c ≤ 1/4 → 0 < η →
      ∃ r, 0 < r ∧ r ≤ c/16 ∧ ∀ {l : ℝ} (hl : 0 < l), l/10 < η*c →
        ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
          (m : ℕ) {b : ℝ}, η ≤ b →
          let F := initialArray B hl (tunableCollarWitness c r) σ flip m
          let cap := initialTunableCap F b
          upperHalfSpace 2 ∪ cap = F ∧ IsOpen cap ∧ IsCompact (closure cap) ∧
            FiniteAffineSet cap ∧ FiniteAffineSet F ∧
            cap ⊆ closedThinPyramid 0 1 b ∧
            cap \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η ∧
            UniformPhaseModel (upperHalfSpace 2 ∪ cap) U ∧
            OutwardPhaseModels 2 (80*K^2) ((80*K^2+3)*(32*(80*K^2))) 0 F := by
  obtain ⟨K,hK,hFamily⟩ := exists_initialArray_tunableCollarWitness_geometry B
  let K₀ := 80*K^2
  let M := (K₀+3)*(32*K₀)
  have hK₀ : 1 ≤ K₀ := by
    dsimp [K₀]
    nlinarith [mul_nonneg (show 0 ≤ K-8 by linarith) (show 0 ≤ K+8 by linarith)]
  obtain ⟨V,hV,hUniform⟩ := uniformPhaseModel_of_local_models (E := Ambient 3)
    (K := K₀) (M := M) hK₀ le_rfl (le_refl (0:ℝ)) (by positivity)
  let U := max 3 V
  refine ⟨K,hK,U,le_max_left _ _,?_⟩
  intro c η hc hc₁ hη
  obtain ⟨r,hr,hrc,hArray⟩ := hFamily hc hc₁ hη
  refine ⟨r,hr,hrc,fun hl hPitch σ flip m b hηb => ?_⟩
  intro F cap
  have hb := hη.trans_le hηb
  obtain ⟨hModels,hThin,_,_⟩ := hArray hl hPitch σ flip m
  have hOpen : IsOpen F := isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m
  have hAffine := affine_initialArray_tunableCollarWitness (r := r) B hl σ flip m
  have hEq : upperHalfSpace 2 ∪ cap = F := initialTunableCap_union_upper hModels.upper hThin hηb
  have hExt : (closure F)ᶜ.Nonempty := by
    obtain ⟨floor,hFloor⟩ := hModels.lower
    refine ⟨horizontalLayer (floor-1) 0,?_⟩
    intro h
    have hClosed : IsClosed {z : Ambient 3 | floor ≤ planarHeight z} :=
      isClosed_le continuous_const continuous_planarHeight
    have hSub : F ⊆ {z : Ambient 3 | floor ≤ planarHeight z} := fun z hz => hFloor z hz
    have hLo := closure_minimal hSub hClosed h
    change floor ≤ planarHeight (horizontalLayer (floor-1) 0) at hLo
    rw [show planarHeight (horizontalLayer (floor-1) (0 : Ambient 2)) = floor-1 from horizontalLayer_height _ _]
      at hLo
    linarith
  have hPhase : UniformPhaseModel F U :=
    (hUniform hOpen hModels.connected.nonempty hExt hModels.localModels).mono_constant
      (zero_lt_one.trans_le hV) (le_max_right _ _)
  exact ⟨hEq,isOpen_initialTunableCap hOpen b,isCompact_closure_initialTunableCap F hb,
    affine_initialTunableCap hAffine hb,hAffine,initialTunableCap_subset_closedThin hb,
    initialTunableCap_lower_subset_closedThin hη hThin,hEq.symm ▸ hPhase,hModels⟩

end
end ABG5.HighSeedReference
