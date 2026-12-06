module

public import ABG5.OctadicProductCutoff
public import ABG5.NormalWitness

/-! Finite Boolean descriptions using continuous affine tests. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

/-- A finite Boolean formula in affine strict half-spaces. The complement
constructor represents weak inequalities at a ramp junction. -/
inductive FiniteAffineSet {d : ℕ} : Set (Ambient d) → Prop
  | empty : FiniteAffineSet ∅
  | sublevel (L : Ambient d →L[ℝ] ℝ) (t : ℝ) : FiniteAffineSet {x | L x < t}
  | compl {S} : FiniteAffineSet S → FiniteAffineSet Sᶜ
  | union {S T} : FiniteAffineSet S → FiniteAffineSet T → FiniteAffineSet (S ∪ T)
  | inter {S T} : FiniteAffineSet S → FiniteAffineSet T → FiniteAffineSet (S ∩ T)

namespace FiniteAffineSet

variable {d e : ℕ}

theorem all : FiniteAffineSet (Set.univ : Set (Ambient d)) := by
  simpa only [compl_empty] using (empty (d := d)).compl

theorem affine_preimage {S : Set (Ambient d)} (h : FiniteAffineSet S)
    (A : Ambient e →L[ℝ] Ambient d) (b : Ambient d) :
    FiniteAffineSet ((fun x ↦ A x+b) ⁻¹' S) := by
  induction h with
  | empty => exact empty
  | sublevel L t =>
      convert sublevel (L.comp A) (t-L b) using 1
      ext x
      change L (A x+b) < t ↔ L (A x) < t-L b
      rw [map_add,lt_sub_iff_add_lt]
  | compl _ ih => exact ih.compl
  | union _ _ ih ih' => exact ih.union ih'
  | inter _ _ ih ih' => exact ih.inter ih'

theorem linear_preimage {S : Set (Ambient d)} (h : FiniteAffineSet S)
    (A : Ambient e →L[ℝ] Ambient d) : FiniteAffineSet (A ⁻¹' S) := by
  simpa only [add_zero] using h.affine_preimage A 0

theorem superlevel (L : Ambient d →L[ℝ] ℝ) (t : ℝ) : FiniteAffineSet {x | t < L x} := by
  convert sublevel (-L) (-t) using 1
  ext x
  exact (neg_lt_neg_iff).symm

theorem weakSublevel (L : Ambient d →L[ℝ] ℝ) (t : ℝ) : FiniteAffineSet {x | L x ≤ t} := by
  convert (superlevel L t).compl using 1
  ext x
  change (L x ≤ t) ↔ ¬ t < L x
  exact not_lt.symm

theorem affineMapLt (f g : Ambient d →ᵃ[ℝ] ℝ) : FiniteAffineSet {x | f x < g x} := by
  let L := (f.linear-g.linear).toContinuousLinearMap
  convert sublevel L (g 0-f 0) using 1
  ext x
  have hf : f x = f.linear x+f 0 := by simpa only [vadd_eq_add,add_zero] using f.map_vadd 0 x
  have hg : g x = g.linear x+g 0 := by simpa only [vadd_eq_add,add_zero] using g.map_vadd 0 x
  change f x < g x ↔ f.linear x-g.linear x < g 0-f 0
  rw [hf,hg]
  constructor <;> intro h <;> linarith

theorem affineMapLe (f g : Ambient d →ᵃ[ℝ] ℝ) : FiniteAffineSet {x | f x ≤ g x} := by
  convert (affineMapLt g f).compl using 1
  ext x
  change f x ≤ g x ↔ ¬ g x < f x
  exact not_lt.symm

theorem similarity_image {S : Set (Ambient d)} (h : FiniteAffineSet S) (c : Ambient d)
    {r : ℝ} (hr : 0 < r) (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    FiniteAffineSet (exitSimilarity c hr Q '' S) := by
  let A : Ambient d →L[ℝ] Ambient d := r⁻¹ • Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : exitSimilarity c hr Q '' S = (fun x ↦ A x + -(A c)) ⁻¹' S := by
    ext x
    obtain ⟨z,rfl⟩ := (exitSimilarity c hr Q).surjective x
    rw [(exitSimilarity c hr Q).injective.mem_set_image]
    have hz : A (exitSimilarity c hr Q z)+ -(A c) = z := by
      rw [exitSimilarity_apply,map_add,map_smul,add_assoc,add_comm (r • A (Q z)),← add_assoc,add_neg_cancel,zero_add]
      change r • (r⁻¹ • Q.symm (Q z)) = z
      rw [Q.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    change z ∈ S ↔ A (exitSimilarity c hr Q z)+ -(A c) ∈ S
    rw [hz]
  rw [hEq]
  exact h.affine_preimage A (-(A c))

theorem finite_union {ι : Type*} {I : Set ι} (hI : I.Finite)
    (S : ι → Set (Ambient d)) (hS : ∀ i ∈ I, FiniteAffineSet (S i)) :
    FiniteAffineSet (⋃ i ∈ I, S i) := by
  classical
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa using (empty (d := d))
  | @insert i I hi hI ih =>
      rw [biUnion_insert]
      exact (hS i (mem_insert _ _)).union (ih fun j hj ↦ hS j (mem_insert_of_mem _ hj))

theorem finite_inter {ι : Type*} {I : Set ι} (hI : I.Finite)
    (S : ι → Set (Ambient d)) (hS : ∀ i ∈ I, FiniteAffineSet (S i)) :
    FiniteAffineSet (⋂ i ∈ I, S i) := by
  rw [← compl_compl (⋂ i ∈ I, S i),compl_iInter]
  simp only [compl_iInter]
  exact (finite_union hI (fun i ↦ (S i)ᶜ) (fun i hi ↦ (hS i hi).compl)).compl

theorem upper (d : ℕ) : FiniteAffineSet (upperHalfSpace d) :=
  superlevel (EuclideanSpace.proj (Fin.last d)) 0

end FiniteAffineSet

namespace ResetMotion

variable {d : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion d X I)

theorem affine_piece (hProto : FiniteAffineSet G.prototype) (t : X) (w : List I) :
    FiniteAffineSet (G.piece t w) := by
  by_cases h : 0 < G.physicalWidth t w
  · have hEq : G.piece t w = exitSimilarity (G.wordMap t w 0) h (G.wordTurn w) '' G.prototype := by
      ext x
      rw [G.mem_piece_iff,mem_image]
      simp only [h,true_and]
      simp only [exitSimilarity_apply, G.wordMap_eq t w (G.amplitude t • _),
        map_smul,smul_smul,physicalWidth]
    rw [hEq]
    exact hProto.similarity_image _ h _
  · have hEq : G.piece t w = ∅ := by
      ext x
      simp [G.mem_piece_iff,h]
    rw [hEq]
    exact .empty

/-- At fixed amplitude the actual width truncation retains only finitely
many reset pieces, each the literal affine image of the prototype. -/
theorem affine_widthCutoff (hBase : FiniteAffineSet G.base) (hProto : FiniteAffineSet G.prototype)
    (t : X) (m : ℕ) : FiniteAffineSet (G.widthCutoff t m) := by
  exact hBase.union (FiniteAffineSet.finite_union (G.finite_widthCutoff_words t m)
    (G.piece t) (fun w _ ↦ G.affine_piece hProto t w))

end ResetMotion

def finiteAffineDrop (d : ℕ) : Ambient (d+1) →L[ℝ] Ambient d :=
  ({ toFun := dropLast
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Ambient (d+1) →ₗ[ℝ] Ambient d).toContinuousLinearMap

theorem FiniteAffineSet.affineEpigraph {d : ℕ} (f : Ambient d →ᵃ[ℝ] ℝ) :
    FiniteAffineSet {z : Ambient (d+1) | f (dropLast z) < z (Fin.last d)} := by
  let T : Ambient (d+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last d)
  exact affineMapLt (f.comp (finiteAffineDrop d).toLinearMap.toAffineMap) T.toLinearMap.toAffineMap

/-- Each positive-slope supremum-norm tent is a finite union involving
only vertical and slanted affine inequalities. -/
theorem NormalWitness.affine_fluid {d : ℕ} {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    FiniteAffineSet (NormalWitness.fluid (d := d) a ρ) := by
  let T := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)
  let side (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i.castSucc
  let S (i : Fin d) : Set (Ambient (d+1)) :=
    {x | ((side i-a⁻¹ • T : Ambient (d+1) →L[ℝ] ℝ) x) < ρ} ∩
    {x | ((-side i-a⁻¹ • T : Ambient (d+1) →L[ℝ] ℝ) x) < ρ}
  have hPos := FiniteAffineSet.superlevel (a⁻¹ • T) (-ρ)
  have hS (i : Fin d) : FiniteAffineSet (S i) :=
    (FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _)
  have hAff := (FiniteAffineSet.upper d).union (hPos.inter
    (FiniteAffineSet.finite_inter (Set.finite_univ : (univ : Set (Fin d)).Finite) S (fun i _ ↦ hS i)))
  convert hAff using 1
  ext x
  simp only [mem_union,mem_inter_iff,mem_iInter,mem_univ,true_implies]
  let y := x (Fin.last d)
  let N := ‖NormalWitness.baseCoords x‖
  have hNorm : N < ρ+y/a ↔ 0 < ρ+y/a ∧ ∀ i : Fin d, x ∈ S i := by
    have hNorm' (h : 0 < ρ+y/a) : (N < ρ+y/a) ↔ ∀ i : Fin d, x ∈ S i := by
      rw [pi_norm_lt_iff h]
      apply forall_congr'
      intro i
      change ‖x i.castSucc‖ < ρ+y/a ↔ x ∈ S i
      rw [Real.norm_eq_abs,abs_lt]
      change -(ρ+y/a) < x i.castSucc ∧ x i.castSucc < ρ+y/a ↔
        x i.castSucc - a⁻¹*y < ρ ∧ -x i.castSucc-a⁻¹*y < ρ
      rw [inv_mul_eq_div]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    exact ⟨fun h ↦ ⟨(norm_nonneg _).trans_lt h,(hNorm' ((norm_nonneg _).trans_lt h)).mp h⟩,
      fun h ↦ (hNorm' h.1).mpr h.2⟩
  change -a*max (ρ-N) 0 < y ↔ 0 < y ∨ (-ρ < a⁻¹*y ∧ _)
  have he : -ρ < a⁻¹*y ↔ 0 < ρ+y/a := by
    rw [inv_mul_eq_div]
    constructor <;> intro h <;> linarith
  rw [he,← hNorm]
  by_cases hy : 0 < y
  · simp only [hy,true_or,iff_true]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_max_right _ _)).trans_lt hy
  · simp only [hy,false_or]
    have h : -a*max (ρ-N) 0 < y ↔ -y/a < max (ρ-N) 0 := by
      rw [div_lt_iff₀ ha]
      constructor <;> intro h <;> linarith [mul_comm a (max (ρ-N) 0)]
    rw [h,lt_max_iff]
    have hy' : 0 ≤ -y/a := div_nonneg (neg_nonneg.mpr (le_of_not_gt hy)) ha.le
    rw [or_iff_left hy'.not_gt,neg_div]
    constructor <;> intro h <;> linarith

end

end ABG5
