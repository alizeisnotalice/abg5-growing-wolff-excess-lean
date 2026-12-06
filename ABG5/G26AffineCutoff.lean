module

public import ABG5.G26FrozenTerminalGeometry
public import ABG5.FiniteAffineSet

/-! Finite affine descriptions of the physical cutoff and witnessed sweep. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

/-- Positive affine sweep rate along one transverse piece. -/
private def affineSweep (d : ℕ) (p q : ℝ) (x : Ambient (d+1)) : ℝ :=
  p*x (Fin.last d)+q

private theorem affineSweep_pos (d : ℕ) (p q : ℝ) :
    FiniteAffineSet {x : Ambient (d+1) | 0 < affineSweep d p q x} := by
  convert FiniteAffineSet.superlevel (p • EuclideanSpace.proj (Fin.last d)) (-q) using 1
  ext x
  change 0 < p*x (Fin.last d)+q ↔ -q < p*x (Fin.last d)
  constructor <;> intro h <;> linarith

private theorem affineSweep_le (d : ℕ) (p q p' q' : ℝ) :
    FiniteAffineSet {x : Ambient (d+1) | affineSweep d p q x ≤ affineSweep d p' q' x} := by
  convert FiniteAffineSet.weakSublevel ((p-p') • EuclideanSpace.proj (Fin.last d)) (q'-q) using 1
  ext x
  change p*x (Fin.last d)+q ≤ p'*x (Fin.last d)+q' ↔ (p-p')*x (Fin.last d) ≤ q'-q
  constructor <;> intro h <;> linarith [mul_sub (x (Fin.last d)) p p']

/-- On an affine cap branch, clearing the positive physical dilation
preserves every affine test in an arbitrary finite Boolean formula. -/
private theorem finiteAffineSet_affineSweep {d : ℕ} {D : Set (Ambient d)} (hD : FiniteAffineSet D)
    (c : Ambient d) (p q : ℝ) :
    FiniteAffineSet {x : Ambient (d+1) | 0 < affineSweep d p q x ∧
      (affineSweep d p q x)⁻¹ • (dropLast x-c) ∈ D} := by
  let R : Set (Ambient (d+1)) := {x | 0 < affineSweep d p q x}
  have hR := affineSweep_pos d p q
  induction hD with
  | empty => simpa only [mem_empty_iff_false,and_false,ofPred_false] using (FiniteAffineSet.empty (d := d+1))
  | sublevel L t =>
      let A := L.comp (finiteAffineDrop d) - (t*p) • EuclideanSpace.proj (Fin.last d)
      have hA := hR.inter (FiniteAffineSet.sublevel A (L c+t*q))
      convert hA using 1
      ext x
      change (0 < affineSweep d p q x ∧ L ((affineSweep d p q x)⁻¹ • (dropLast x-c)) < t) ↔
        (0 < affineSweep d p q x ∧ L (dropLast x) - t*p*x (Fin.last d) < L c+t*q)
      apply and_congr_right
      intro h
      rw [map_smul,map_sub,smul_eq_mul,inv_mul_eq_div,div_lt_iff₀ h]
      change L (dropLast x) - L c < t*(p*x (Fin.last d)+q) ↔ _
      constructor <;> intro hh <;> linarith [mul_add t (p*x (Fin.last d)) q]
  | compl _ ih =>
      convert hR.inter ih.compl using 1
      ext x
      change (_ ∧ ¬ _) ↔ (_ ∧ ¬ (_ ∧ _))
      tauto
  | union _ _ ih ih' =>
      convert ih.union ih' using 1
      ext x
      change (_ ∧ (_ ∨ _)) ↔ ((_ ∧ _) ∨ (_ ∧ _))
      tauto
  | inter _ _ ih ih' =>
      convert ih.inter ih' using 1
      ext x
      change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
      tauto

private theorem finiteAffineSet_capSite {d : ℕ} {D : Set (Ambient d)} (hD : FiniteAffineSet D)
    (c : Ambient d) (lo hi w : ℝ) (hw : 0 < w) :
    FiniteAffineSet {x : Ambient (d+1) | 0 < capAmplitude lo hi w (x (Fin.last d)) ∧
      (capAmplitude lo hi w (x (Fin.last d)))⁻¹ • (dropLast x-c) ∈ D} := by
  let p (x : Ambient (d+1)) := affineSweep d w⁻¹ (-(lo/w)) x
  let q (x : Ambient (d+1)) := affineSweep d (-w⁻¹) (hi/w) x
  let r (x : Ambient (d+1)) := affineSweep d 0 1 x
  have hCap (x : Ambient (d+1)) : capAmplitude lo hi w (x (Fin.last d)) = max (min (min (p x) (q x)) (r x)) 0 := by
    have hp : p x = (x (Fin.last d)-lo)/w := by dsimp [p,affineSweep]; ring
    have hq : q x = (hi-x (Fin.last d))/w := by dsimp [q,affineSweep]; ring
    have hr : r x = 1 := by simp [r,affineSweep]
    rw [hp,hq,hr,capAmplitude,min_div_div_right hw.le]
  have hp := ((affineSweep_le d w⁻¹ (-(lo/w)) (-w⁻¹) (hi/w)).inter
    (affineSweep_le d w⁻¹ (-(lo/w)) 0 1)).inter (finiteAffineSet_affineSweep hD c w⁻¹ (-(lo/w)))
  have hq := ((affineSweep_le d (-w⁻¹) (hi/w) w⁻¹ (-(lo/w))).inter
    (affineSweep_le d (-w⁻¹) (hi/w) 0 1)).inter (finiteAffineSet_affineSweep hD c (-w⁻¹) (hi/w))
  have hr := ((affineSweep_le d 0 1 w⁻¹ (-(lo/w))).inter
    (affineSweep_le d 0 1 (-w⁻¹) (hi/w))).inter (finiteAffineSet_affineSweep hD c 0 1)
  convert (hp.union hq).union hr using 1
  ext x
  simp only [hCap,mem_ofPred_eq,mem_inter_iff,mem_union]
  let P (t : ℝ) := 0 < t ∧ t⁻¹ • (dropLast x-c) ∈ D
  change P (max (min (min (p x) (q x)) (r x)) 0) ↔
    ((p x ≤ q x ∧ p x ≤ r x) ∧ P (p x) ∨ (q x ≤ p x ∧ q x ≤ r x) ∧ P (q x)) ∨
      (r x ≤ p x ∧ r x ≤ q x) ∧ P (r x)
  have hpMax (t : ℝ) : P (max t 0) ↔ P t := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
    · rw [max_eq_right (le_of_not_ge ht)]
      simp [P,not_lt_of_ge (le_of_not_ge ht)]
  rw [hpMax]
  constructor
  · intro hh
    rcases le_total (p x) (q x) with hpq | hqp
    · rw [min_eq_left hpq] at hh
      rcases le_total (p x) (r x) with hpr | hrp
      · rw [min_eq_left hpr] at hh
        exact Or.inl (Or.inl ⟨⟨hpq,hpr⟩,hh⟩)
      · rw [min_eq_right hrp] at hh
        exact Or.inr ⟨⟨hrp,hrp.trans hpq⟩,hh⟩
    · rw [min_eq_right hqp] at hh
      rcases le_total (q x) (r x) with hqr | hrq
      · rw [min_eq_left hqr] at hh
        exact Or.inl (Or.inr ⟨⟨hqp,hqr⟩,hh⟩)
      · rw [min_eq_right hrq] at hh
        exact Or.inr ⟨⟨hrq.trans hqp,hrq⟩,hh⟩
  · rintro ((⟨⟨hpq,hpr⟩,h⟩ | ⟨⟨hqp,hqr⟩,h⟩) | ⟨⟨hrp,hrq⟩,h⟩)
    · rwa [min_eq_left hpq,min_eq_left hpr]
    · rwa [min_eq_right hqp,min_eq_left hqr]
    · rwa [min_eq_right (le_min hrp hrq)]

/-- A bounded predecessor piece may have an auxiliary Euclidean cutoff.
Only its upper-half-space-adjoined phase enters the affine description. -/
theorem FrozenCapArray.affine_domain {n : ℕ} {ι : Type*} [Finite ι] {a C : ℝ}
    (F : FrozenCapArray n ι a C)
    (hOld : ∀ i, FiniteAffineSet (upperHalfSpace n ∪ F.prototypes i)) : FiniteAffineSet F.domain := by
  let p (x : Ambient (n+1+1)) := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
  let A (i : ι) : Set (Ambient (n+1+1)) := {x | 0 < p x ∧
    (p x)⁻¹ • (dropLast x-F.centers i) ∈ upperHalfSpace n ∪ F.prototypes i}
  have hEq : F.domain = (finiteAffineDrop (n+1) ⁻¹' upperHalfSpace n) ∪ ⋃ i ∈ (univ : Set ι), A i := by
    ext x
    constructor
    · rintro (h | ⟨hP,i,v,hV,hEq⟩)
      · exact Or.inl h
      · refine Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_univ _, hP, Or.inr ?_⟩⟩)
        rw [hEq,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hP.ne',one_smul]
        exact hV
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        obtain ⟨_,hP,hV⟩ := mem_iUnion.mp hi
        let v := (p x)⁻¹ • (dropLast x-F.centers i)
        have he : dropLast x = F.centers i+p x • v := by
          dsimp [v]
          rw [smul_smul,mul_inv_cancel₀ hP.ne',one_smul,add_sub_cancel]
        rcases hV with hV | hV
        · apply Or.inl
          have hv : 0 < v (Fin.last n) := hV
          change 0 < (dropLast x) (Fin.last n)
          rw [he,PiLp.add_apply,F.center_height,zero_add,PiLp.smul_apply,smul_eq_mul]
          exact mul_pos hP hv
        · exact Or.inr ⟨hP,i,v,hV,he⟩
  rw [hEq]
  exact ((FiniteAffineSet.upper n).linear_preimage (finiteAffineDrop (n+1))).union
    (FiniteAffineSet.finite_union finite_univ A
      (fun i _ ↦ finiteAffineSet_capSite (hOld i) _ _ _ _ F.width_pos))

private def affineSwap (n : ℕ) : Ambient (n+1+1) →L[ℝ] Ambient (n+1+1) :=
  ({ toFun := capVerticalSwap n
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Ambient (n+1+1) →ₗ[ℝ] Ambient (n+1+1)).toContinuousLinearMap

/-- The literal G26 successor, with its witness and old finite cutoff,
is a finite affine Boolean region at each fixed parameter choice. -/
theorem g26FrozenMicrocell_affine_witnessed
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (hBase : FiniteAffineSet G.base) (hProto : FiniteAffineSet G.prototype) :
    FiniteAffineSet ((g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip).withG26Witness l c) := by
  let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
  have hN (i : g26CellIndices n l c) : FiniteAffineSet (upperHalfSpace n ∪ F.prototypes i) := by
    change FiniteAffineSet (upperHalfSpace n ∪ sweepPhysicalPrototype G u m b hl (σ i) (flip i))
    have h := sweepPhysicalPrototype_exact_cutoff G u m hb hn P 0
      (PiLp.zero_apply ..) hl (σ i) (flip i)
    simp only [zero_add, image_id'] at h
    rw [h]
    exact (G.affine_widthCutoff hBase hProto u m).similarity_image 0 hl _
  have hSweep := (F.affine_domain hN).linear_preimage (affineSwap n)
  have hWitness := (NormalWitness.affine_fluid (d := n+1) (by norm_num : (0:ℝ) < 1/2) (l/16)).similarity_image
    (resetFrameBasePoint (g26WitnessCenter n c)) (r := 1) zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  change FiniteAffineSet ((fun z ↦ resetFrameBasePoint (g26WitnessCenter n c)+(1:ℝ) • z) '' _) at hWitness
  change FiniteAffineSet (capVerticalSwap n ⁻¹' F.domain ∪ _)
  refine hSweep.union ?_
  simpa only [one_smul] using hWitness

end

end ABG5
