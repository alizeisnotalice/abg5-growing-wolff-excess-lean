module

public import ABG5.G26AffineCutoff

/-! Finite affine description of the actual bounded G26 cap. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

/-- The centered wall distance is attained by moving just one coordinate
to the nearest unit-cube face. -/
theorem sweepUnitBase_wall_le {d : ℕ} {v : Ambient d} (hv : v ∈ sweepUnitBase d) (i : Fin d) :
    infDist v (sweepUnitBase d)ᶜ ≤ 1/2-|v i| := by
  let side := if 0 ≤ v i then (1/2:ℝ) else -1/2
  let y := v + EuclideanSpace.single i (side-v i)
  have hy : y i = side := by simp [y,EuclideanSpace.single,PiLp.add_apply]
  have hs : |side| = 1/2 := by
    unfold side
    split <;> norm_num
  have hyOut : y ∈ (sweepUnitBase d)ᶜ := by
    intro hyIn
    have h := hyIn i
    rw [hy,hs] at h
    exact lt_irrefl _ h
  refine (infDist_le_dist_of_mem hyOut).trans_eq ?_
  rw [dist_comm,dist_eq_norm,show y-v = EuclideanSpace.single i (side-v i) by
    simp [y,add_comm v],EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]
  have h := hv i
  change |v i| < 1/2 at h
  by_cases h₀ : 0 ≤ v i
  · rw [show side = 1/2 from ite_eq_left h₀,abs_of_nonneg h₀,abs_of_pos (by linarith [le_abs_self (v i)])]
  · have h₀' : v i ≤ 0 := (lt_of_not_ge h₀).le
    rw [show side = -1/2 from ite_eq_right h₀,abs_of_nonpos h₀',
      abs_of_neg (by linarith [neg_abs_le (v i)])]
    ring

/-- The pyramid fit test becomes the coordinatewise wall inequalities,
with no infimum or absolute-value branching left implicit. -/
theorem sweepUnitPyramid_mem_iff {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B)
    (z : Ambient (d+1)) : z ∈ resetDoublePyramid (sweepUnitBase d) B ↔
      ∀ i : Fin d, |z (Fin.last d)| < B*(1/2-|z i.castSucc|) := by
  constructor
  · intro hz i
    have hv : dropLast z ∈ sweepUnitBase d := by
      by_contra h
      have hzero : resetWall (sweepUnitBase d) z = 0 := infDist_zero_of_mem h
      have hz' : |z (Fin.last d)| < B*resetWall (sweepUnitBase d) z := hz
      rw [hzero,mul_zero] at hz'
      exact hz'.not_ge (abs_nonneg _)
    exact (show |z (Fin.last d)| < B*resetWall (sweepUnitBase d) z from hz).trans_le
      (mul_le_mul_of_nonneg_left (sweepUnitBase_wall_le hv i) hB.le)
  · intro h
    let gap (i : Fin d) := 1/2-|z i.castSucc|
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    obtain ⟨i,_,hi⟩ := Set.exists_min_image (univ : Set (Fin d)) gap finite_univ univ_nonempty
    have hNE : ((sweepUnitBase d)ᶜ).Nonempty := by
      refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1:ℝ)), fun h ↦ ?_⟩
      have he : |(1:ℝ)| < 1/2 := h i
      norm_num at he
    have hGap : gap i ≤ resetWall (sweepUnitBase d) z := by
      apply (le_infDist hNE).mpr
      intro y hy
      have hy' : ∃ j : Fin d, 1/2 ≤ |y j| := by
        by_contra! hh
        exact hy hh
      obtain ⟨j,hj⟩ := hy'
      have hdX : |y j-(dropLast z) j| ≤ dist (dropLast z) y := by
        rw [dist_comm (dropLast z) y,← Real.dist_eq]
        exact PiLp.dist_apply_le y (dropLast z) j
      calc
        gap i ≤ gap j := hi _ (mem_univ _)
        _ ≤ |y j|-|(dropLast z) j| := by
          change 1/2-|z j.castSucc| ≤ |y j|-|z j.castSucc|
          linarith
        _ ≤ |y j-(dropLast z) j| := abs_sub_abs_le_abs_sub _ _
        _ ≤ _ := hdX
    exact (h i).trans_le (mul_le_mul_of_nonneg_left hGap hB.le)

theorem finiteAffineSet_unitPyramid {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B) :
    FiniteAffineSet (resetDoublePyramid (sweepUnitBase d) B) := by
  let T := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)
  let X (i : Fin d) := B • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc
  let Q (i : Fin d) : Set (Ambient (d+1)) :=
    ({z | ((T+X i : Ambient (d+1) →L[ℝ] ℝ) z) < B/2} ∩
      {z | ((T-X i : Ambient (d+1) →L[ℝ] ℝ) z) < B/2}) ∩
    ({z | ((-T+X i : Ambient (d+1) →L[ℝ] ℝ) z) < B/2} ∩
      {z | ((-T-X i : Ambient (d+1) →L[ℝ] ℝ) z) < B/2})
  have hQ (i : Fin d) : FiniteAffineSet (Q i) :=
    ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _)).inter
      ((FiniteAffineSet.sublevel _ _).inter (FiniteAffineSet.sublevel _ _))
  convert FiniteAffineSet.finite_inter (Set.finite_univ : (univ : Set (Fin d)).Finite) Q (fun i _ ↦ hQ i) using 1
  ext z
  rw [sweepUnitPyramid_mem_iff hd hB z]
  simp only [mem_iInter,mem_univ,true_implies]
  apply forall_congr'
  intro i
  let x := z i.castSucc
  let t := z (Fin.last d)
  change |t| < B*(1/2-|x|) ↔
    (t+B*x < B/2 ∧ t-B*x < B/2) ∧ (-t+B*x < B/2 ∧ -t-B*x < B/2)
  rw [abs_lt]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    constructor <;> intro h
    · refine ⟨⟨?_,?_⟩,?_ ,?_⟩ <;> nlinarith [h.1,h.2,mul_nonneg hB.le hx]
    · exact ⟨by linarith [h.2.1],by linarith [h.1.1]⟩
  · rw [abs_of_nonpos hx]
    constructor <;> intro h
    · refine ⟨⟨?_,?_⟩,?_ ,?_⟩ <;> nlinarith [h.1,h.2,mul_nonpos_of_nonneg_of_nonpos hB.le hx]
    · exact ⟨by linarith [h.2.2],by linarith [h.1.2]⟩

/-- The actual bounded cap used as the next recursive prototype stays in
the finite affine class. -/
theorem FiniteAffineSet.g26CenteredCap {d : ℕ} {D : Set (Ambient (d+1))} {B : ℝ}
    (hD : FiniteAffineSet D) (hd : 0 < d) (hB : 0 < B) : FiniteAffineSet (g26CenteredCap D B) :=
  hD.inter (finiteAffineSet_unitPyramid hd hB)

theorem FiniteAffineSet.g26WorldCap {d : ℕ} {D : Set (Ambient (d+1))} {B : ℝ}
    (hD : FiniteAffineSet D) (hd : 0 < d) (hB : 0 < B) : FiniteAffineSet (g26WorldCap D B) := by
  have h := (hD.g26CenteredCap hd hB).similarity_image (attenuationUnitCenter d)
    (r := 1) zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  change FiniteAffineSet ((fun z ↦ attenuationUnitCenter d+(1:ℝ) • z) '' _) at h
  change FiniteAffineSet ((fun z ↦ attenuationUnitCenter d+z) '' ABG5.g26CenteredCap D B)
  simpa only [one_smul] using h

/-- The same actual cap has the uniform phase and finite affine descriptions.
Both descriptions use one fixed ramp threshold over all old width cutoffs. -/
theorem exists_g26_affine_frozenPrototype
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n)
    (hBase : FiniteAffineSet G.base) (hProto : FiniteAffineSet G.prototype) :
    ∃ (W₀ U : ℝ) (hW₀ : 0 < W₀), 3 ≤ U ∧
      ∀ (m : ℕ) {l c W B : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4)
        (hW : W₀ ≤ W) (_hB : 0 < B) (_hFit : l*((n+2:ℝ)*(b+1)) < B*c)
        (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l c → Fin n → Bool),
        let D := (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c
          (hW₀.trans_le hW) σ flip).withG26Witness l c
        let cap := g26CenteredCap D B
        IsOpen cap ∧ upperHalfSpace (n+1) ∪ cap = D ∧
          UniformPhaseModel (upperHalfSpace (n+1) ∪ cap) U ∧
          FiniteAffineSet cap ∧ FiniteAffineSet (upperHalfSpace (n+1) ∪ g26WorldCap D B) := by
  obtain ⟨W₀,U,hW₀,hU,hGeom⟩ := exists_g26_frozenPrototype G u P hK hb hb₁ hn
  refine ⟨W₀,U,hW₀,hU,?_⟩
  intro m l c W B hl hlc hc hW hB hFit σ flip D cap
  obtain ⟨hOpen,hExact,hUniform⟩ := hGeom m hl hlc hc hW hB hFit σ flip
  have hD : FiniteAffineSet D := g26FrozenMicrocell_affine_witnessed G u P (by linarith) hb hb₁ hn
    m hl c (hW₀.trans_le hW) σ flip hBase hProto
  exact ⟨hOpen,hExact,hUniform,hD.g26CenteredCap (Nat.succ_pos _) hB,
    (FiniteAffineSet.upper _).union (hD.g26WorldCap (Nat.succ_pos _) hB)⟩

end

end ABG5
