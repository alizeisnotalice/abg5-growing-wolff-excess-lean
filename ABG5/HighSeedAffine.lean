module

public import ABG5.HighSeedCollarWitness
public import ABG5.FiniteAffineSet

/-! Exact finite affine tests for the actual rounded high seed and its first macrocell. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.RoundedGenerator ABG4.PhysicalStage ABG4.PhysicalMixedLayout ABG4.SixFaces
open Harmonic Set Metric

noncomputable section

private theorem affine_triangleCell (i : TriangleIndex) : FiniteAffineSet (triangleCell i) := by
  let u := cellCoordinate 0 i.1
  let v := cellCoordinate 1 i.2.1
  let C (r : ℝ) : Ambient 2 →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Ambient 2) r
  have hU := (FiniteAffineSet.affineMapLe (C 0) u).inter (FiniteAffineSet.affineMapLe u (C 1))
  have hV := (FiniteAffineSet.affineMapLe (C 0) v).inter (FiniteAffineSet.affineMapLe v (C 1))
  rcases i with ⟨i,j,b⟩
  cases b
  · exact hU.inter (hV.inter (FiniteAffineSet.affineMapLe u v))
  · exact hU.inter (hV.inter (FiniteAffineSet.affineMapLe v u))

private theorem affine_horizontalPyramid : FiniteAffineSet horizontalPyramid := by
  let T := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)
  let X (i : Fin 2) := (1/5:ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc
  let P (i : Fin 2) : Set (Ambient 3) :=
    ({z | ((T+X i : Ambient 3 →L[ℝ] ℝ) z) < 1/10} ∩
      {z | ((T-X i : Ambient 3 →L[ℝ] ℝ) z) < 1/10}) ∩
    ({z | ((-T+X i : Ambient 3 →L[ℝ] ℝ) z) < 1/10} ∩
      {z | ((-T-X i : Ambient 3 →L[ℝ] ℝ) z) < 1/10})
  have hP (i : Fin 2) : FiniteAffineSet (P i) :=
    ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _)).inter
      ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _))
  convert FiniteAffineSet.finite_inter (Set.finite_univ : (univ : Set (Fin 2)).Finite) P
    (fun i _ ↦ hP i) using 1
  ext z
  change (∀ i : Fin 2, |z (Fin.last 2)| < (1/5)*(1/2-|z i.castSucc|)) ↔ _
  simp only [mem_iInter,mem_univ,true_implies]
  apply forall_congr'
  intro i
  let x := z i.castSucc
  let t := z (Fin.last 2)
  change |t| < (1/5)*(1/2-|x|) ↔
    (t+(1/5)*x < 1/10 ∧ t-(1/5)*x < 1/10) ∧ (-t+(1/5)*x < 1/10 ∧ -t-(1/5)*x < 1/10)
  rw [abs_lt]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    constructor <;> intro h
    · refine ⟨⟨?_,?_⟩,?_ ,?_⟩ <;> linarith [h.1,h.2]
    · exact ⟨by linarith [h.2.1],by linarith [h.1.1]⟩
  · rw [abs_of_nonpos hx]
    constructor <;> intro h
    · refine ⟨⟨?_,?_⟩,?_ ,?_⟩ <;> linarith [h.1,h.2]
    · exact ⟨by linarith [h.2.2],by linarith [h.1.2]⟩

/-- The actual finished profile uses the affine height of each native
triangle. The ring and the exterior have height zero. -/
theorem affine_positiveGraphCap {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    FiniteAffineSet (graphCap (positiveProfile B)) := by
  let P := positiveProfile B
  let H := roundedNodeHeight t
  let V (i : TriangleIndex) : Set (Ambient 3) :=
    (dropLast ⁻¹' triangleCell i) ∩ {z | triangleHeight H i (dropLast z) < z (Fin.last 2)}
  have hV (i : TriangleIndex) : FiniteAffineSet (V i) :=
    ((affine_triangleCell i).linear_preimage (finiteAffineDrop 2)).inter
      (FiniteAffineSet.affineEpigraph (triangleHeight H i))
  have hEq : graphCap P = horizontalPyramid ∩ (upperHalfSpace 2 ∪ ⋃ i ∈ (univ : Set TriangleIndex), V i) := by
    ext z
    change (z ∈ horizontalPyramid ∧ P.height (dropLast z) < z (Fin.last 2)) ↔ _
    apply and_congr_right
    intro _
    constructor
    · intro h
      obtain ⟨j,hj⟩ := P.exists_cell (dropLast z)
      let i := profileIndex.symm j
      have hHeight : P.height (dropLast z) = profileAffineHeight H i (dropLast z) := P.height_eq hj
      have hCell : dropLast z ∈ profileCell i := hj
      rw [hHeight] at h
      rcases i with (i | i) | i
      · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_univ _,hCell,h⟩⟩)
      · exact Or.inl h
      · exact Or.inl h
    · rintro (h | h)
      · exact (P.height_nonpos _).trans_lt h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        obtain ⟨_,hx,hy⟩ := mem_iUnion.mp hi
        have hHeight := roundedProfile_height_triangle t B.nonpos B.support hx
        exact hHeight.symm ▸ hy
  rw [hEq]
  exact affine_horizontalPyramid.inter ((FiniteAffineSet.upper 2).union
    (FiniteAffineSet.finite_union finite_univ V (fun i _ ↦ hV i)))

theorem affine_motion_widthCutoff {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (m : ℕ) :
    FiniteAffineSet ((motion B).widthCutoff () m) :=
  (motion B).affine_widthCutoff (FiniteAffineSet.upper 2) (affine_positiveGraphCap B) () m

theorem affine_collarWitness (c : ℝ) : FiniteAffineSet (collarWitness c) := by
  let E := IsometryEquiv.addLeft (planeEmbed (collarCenter c))
  have hEq : collarWitness c = E '' NormalWitness.fluid (1/16) (c/16) := by
    ext z
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [E.injective.mem_set_image]
    change planeEmbed (collarCenter c)+x ∈ collarWitness c ↔ _
    rw [add_comm (planeEmbed (collarCenter c)) x]
    exact collarWitness_translate_mem_iff c x
  rw [hEq]
  have h := (NormalWitness.affine_fluid (d := 2) (by norm_num : (0:ℝ) < 1/16) (c/16)).similarity_image
    (planeEmbed (collarCenter c)) (r := 1) zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  change FiniteAffineSet ((fun x ↦ planeEmbed (collarCenter c)+(1:ℝ) • x) '' _) at h
  change FiniteAffineSet ((fun x ↦ planeEmbed (collarCenter c)+x) '' _)
  simpa only [one_smul] using h

/-- The actual no-sweep macrocell retains its genuine width-cutoff pieces
and its specified collar witness. No quantitative mass estimate is needed. -/
theorem affine_initialArray {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {l c : ℝ} (hl : 0 < l)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    FiniteAffineSet (initialArray B hl (collarWitness c) σ flip m) := by
  let A (i : InitialCell l c) := initialCut B hl i (σ i) (flip i) m
  have ha (i : InitialCell l c) : FiniteAffineSet (A i) :=
    (affine_motion_widthCutoff B m).similarity_image _ hl _
  have hu := FiniteAffineSet.finite_union (Set.finite_univ : (univ : Set (InitialCell l c)).Finite)
    A (fun i _ ↦ ha i)
  simpa [initialArray,sameDimFrozenArray,A] using (affine_collarWitness c).union hu

/-- A uniform cutoff phase constant is chosen before the pitch, collar,
orientations and old cutoff depth. Every one of those actual phases also
has a finite affine description. -/
theorem exists_initialArray_affine_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    ∃ K ≥ (8:ℝ), ∀ {l c : ℝ} (hl : 0 < l), 0 < c → c ≤ 1/4 →
      ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool),
      ∀ m, let D := initialArray B hl (collarWitness c) σ flip m
        FiniteAffineSet D ∧ OutwardPhaseModels 2 (80*K^2) ((80*K^2+3)*(32*(80*K^2))) 0 D := by
  obtain ⟨K,hK,hGeom⟩ := exists_initialArray_collarWitness_phase B
  exact ⟨K,hK,fun hl hc hc' σ flip m ↦ ⟨affine_initialArray B hl σ flip m,hGeom hl hc hc' σ flip m⟩⟩

/-- The specified 3D witness has fixed depth-to-wall ratio. Its collar
width alone cannot make the aperture arbitrarily thin. -/
theorem collarWitness_required_aperture {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hFit : collarWitness c \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) b) :
    1/128 ≤ b := by
  by_contra! hSmall
  have hDepth : b*(c/2) < c/256 := by nlinarith [mul_lt_mul_of_pos_right hSmall hc]
  let d := (b*(c/2)+c/256)/2
  have hd : 0 < d := by dsimp [d]; positivity
  let z := horizontalLayer (-d) (collarCenter c)
  have hZ : z ∈ collarWitness c \ upperHalfSpace 2 := by
    constructor
    · change NormalWitness.negativeTent (1/16) (c/16) (dropLast z-collarCenter c).ofLp < planarHeight z
      change _ < z (Fin.last 2)
      rw [show dropLast z = collarCenter c from dropLast_horizontalLayer _ _,
        show z (Fin.last 2) = -d from horizontalLayer_height _ _,sub_self]
      simp only [NormalWitness.negativeTent,WithLp.ofLp_zero,norm_zero,sub_zero,
        max_eq_left (show 0 ≤ c/16 by positivity)]
      dsimp [d]
      linarith
    · change ¬ 0 < z (Fin.last 2)
      rw [show z (Fin.last 2) = -d from horizontalLayer_height _ _]
      exact (neg_nonpos.mpr hd.le).not_gt
  have hW : resetWall (sweepUnitBase 2) z ≤ c/2 := by
    let y := EuclideanSpace.single (0 : Fin 2) (1/2 : ℝ)
    have hy : y ∈ (sweepUnitBase 2)ᶜ := by
      intro h
      have h' := h (0 : Fin 2)
      norm_num [y,EuclideanSpace.single] at h'
    change infDist (dropLast z) (sweepUnitBase 2)ᶜ ≤ c/2
    rw [show dropLast z = collarCenter c from dropLast_horizontalLayer _ _]
    refine (infDist_le_dist_of_mem hy).trans_eq ?_
    rw [dist_comm,dist_eq_norm]
    have hSub : y-collarCenter c = EuclideanSpace.single (0 : Fin 2) (c/2) := by
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i <;> simp [y,collarCenter,EuclideanSpace.single,PiLp.sub_apply]
    rw [hSub,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (show |z (Fin.last 2)| < b*resetWall (sweepUnitBase 2) z from hFit hZ).trans_le
    (mul_le_mul_of_nonneg_left hW hb)
  rw [show z (Fin.last 2) = -d from horizontalLayer_height _ _,abs_neg,abs_of_pos hd] at h
  dsimp [d] at h
  linarith

end

end ABG5.HighSeedReference
