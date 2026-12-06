module

public import ABG5.OctadicFrozenRetained
public import ABG5.FrozenSweepPhaseModels
public import ABG5.HomotheticSites
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Literal microcells and transported predecessors in the fixed G26 sweep. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

noncomputable section

/-- Extend a tangential permutation by fixing the physical vertical axis. -/
def sweepExtendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun k ↦ (σ k).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun k ↦ (σ.symm k).castSucc)
  left_inv k := Fin.lastCases (by simp) (fun _ ↦ by simp) k
  right_inv k := Fin.lastCases (by simp) (fun _ ↦ by simp) k

@[simp] theorem sweepExtendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sweepExtendPerm σ (Fin.last n) = Fin.last n := by simp [sweepExtendPerm]

@[simp] theorem sweepExtendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    sweepExtendPerm σ k.castSucc = (σ k).castSucc := by simp [sweepExtendPerm]

def sweepSignedLinear {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    Ambient d ≃ₗᵢ[ℝ] Ambient d :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun k ↦
      if flip k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ))

private theorem sweepSignedLinear_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (x : Ambient d) (k : Fin d) :
    sweepSignedLinear σ flip x k = if flip k then -x (σ k) else x (σ k) := by
  by_cases h : flip k <;>
    simp [sweepSignedLinear, LinearIsometryEquiv.piLpCongrLeft_apply,
      LinearIsometryEquiv.piLpCongrRight_apply, Equiv.piCongrLeft', h]

/-- Orthogonal placement with signed tangential axes and upward normal. -/
def sweepSignedOrientation {n : ℕ} (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1) :=
  sweepSignedLinear (sweepExtendPerm σ) (Fin.lastCases false flip)

@[simp] theorem sweepSignedOrientation_height {n : ℕ} (σ : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (x : Ambient (n+1)) :
    sweepSignedOrientation σ flip x (Fin.last n) = x (Fin.last n) := by
  simp [sweepSignedOrientation, sweepSignedLinear_apply]

theorem sweepSignedOrientation_base {n : ℕ} (σ : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (x : Ambient (n+1)) :
    dropLast (sweepSignedOrientation σ flip x) = sweepSignedLinear σ flip (dropLast x) := by
  apply WithLp.ofLp_injective 2
  funext k
  change sweepSignedOrientation σ flip x k.castSucc = sweepSignedLinear σ flip (dropLast x) k
  simp [sweepSignedOrientation, sweepSignedLinear_apply, dropLast]

/-- Positive similarity transports the uniform phase certificate on both
open phases, with the same path and corkscrew constants. -/
theorem UniformPhaseModel.exitSimilarity_image {d : ℕ}
    {U : Set (Ambient d)} {K : ℝ} (hU : UniformPhaseModel U K)
    (c : Ambient d) {l : ℝ} (hl : 0 < l) (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    UniformPhaseModel (exitSimilarity c hl O '' U) K := by
  refine hU.similarity_image (e := exitSimilarity c hl O) hl (fun x y ↦ ?_)
  simp only [exitSimilarity_apply, dist_add_left, dist_smul₀, O.dist_map, Real.norm_of_nonneg hl.le]

/-- Unscaled open square aperture of the old reference. -/
def sweepUnitBase (n : ℕ) : Set (Ambient n) := {x | ∀ j : Fin n, |x j| < 1/2}

/-- Center of a physical predecessor copy, on the basal plane. -/
def sweepPredecessorCenter {n : ℕ} (base : Ambient n) (l : ℝ) (j : Grid n) : Ambient (n+1) :=
  horizontalLayer 0 (sweepLatticeCenter base l j)

private theorem sweepPlaced_base_apply {n : ℕ} (base : Ambient n) {l : ℝ} (hl : 0 < l)
    (j : Grid n) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (x : Ambient (n+1)) :
    dropLast (exitSimilarity (sweepPredecessorCenter base l j) hl (sweepSignedOrientation σ flip) x) =
      exitSimilarity (sweepLatticeCenter base l j) hl (sweepSignedLinear σ flip) (dropLast x) := by
  apply WithLp.ofLp_injective 2
  funext k
  have hh := congrArg (fun z : Ambient n ↦ z k) (sweepSignedOrientation_base σ flip x)
  change sweepSignedOrientation σ flip x k.castSucc = _ at hh
  simp [sweepPredecessorCenter, exitSimilarity_apply, dropLast, horizontalLayer, hh]

/-- The open reference cube maps exactly to the installed lattice
footprint, including the reverse implication used for carrier transport. -/
theorem sweepPlaced_mem_microcell_iff {n : ℕ} (base : Ambient n) {l : ℝ} (hl : 0 < l)
    (j : Grid n) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (x : Ambient (n+1)) :
    dropLast (exitSimilarity (sweepPredecessorCenter base l j) hl (sweepSignedOrientation σ flip) x)
      ∈ sweepMicrocell base l j ↔ dropLast x ∈ sweepUnitBase n := by
  rw [sweepPlaced_base_apply]
  simp only [sweepMicrocell, sweepUnitBase, mem_ofPred_eq, exitSimilarity_apply]
  have hc (k : Fin n) :
      |(sweepLatticeCenter base l j+l • sweepSignedLinear σ flip (dropLast x)) k -
        sweepLatticeCenter base l j k| = l*|dropLast x (σ k)| := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_of_pos hl, sweepSignedLinear_apply]
    split_ifs <;> simp
  constructor
  · intro h k
    have hh := h (σ.symm k)
    rw [hc, σ.apply_symm_apply, show l/2 = l*(1/2) by ring] at hh
    exact (mul_lt_mul_iff_of_pos_left hl).mp hh
  · intro h k
    rw [hc, show l/2 = l*(1/2) by ring]
    exact mul_lt_mul_of_pos_left (h (σ k)) hl

/-- Vertical orientation is upward, so the old half-space and positive
pole transport exactly, including reflected tangential coordinates. -/
theorem sweepPlaced_height {n : ℕ} (base : Ambient n) {l : ℝ} (hl : 0 < l)
    (j : Grid n) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (x : Ambient (n+1)) :
    planarHeight (exitSimilarity (sweepPredecessorCenter base l j) hl (sweepSignedOrientation σ flip) x) =
      l*planarHeight x := by
  have hc : sweepPredecessorCenter base l j (Fin.last n) = 0 := horizontalLayer_height ..
  simp only [planarHeight, exitSimilarity_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hc, sweepSignedOrientation_height, zero_add]


/-- The normalized symmetric macroblock starts at the common lattice
corner with every tangential coordinate equal to minus one half. -/
def g26LatticeOrigin (n : ℕ) : Ambient n := WithLp.toLp 2 fun _ ↦ -(1/2)

def g26FirstCell (l c : ℝ) : ℤ := ⌈c/l⌉

def g26LastCell (l c : ℝ) : ℤ := ⌊(1-c)/l⌋-1

/-- Complete fixed-pitch microcubes in a symmetrically collared unit box. -/
def g26CellIndices (n : ℕ) (l c : ℝ) : Finset (Grid n) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (g26FirstCell l c) (g26LastCell l c)

theorem mem_g26CellIndices {n : ℕ} {l c : ℝ} {i : Grid n} :
    i ∈ g26CellIndices n l c ↔
      ∀ k, g26FirstCell l c ≤ i k ∧ i k ≤ g26LastCell l c := by
  simp [g26CellIndices, Fintype.mem_piFinset]

theorem g26Lattice_fit_outer_width {n : ℕ} {l c w : ℝ}
    (hl : 0 < l) (hw : c+l < w) (k : Fin n) :
    g26LatticeOrigin n k+(g26FirstCell l c:ℝ)*l ≤ -(1/2)+w ∧
    1/2-w < g26LatticeOrigin n k+((g26LastCell l c:ℝ)+1)*l := by
  have h := whole_sweep_lattice_intervals_cover_collar
    (lo := -(1/2:ℝ)+c) (hi := 1/2-c) (q := -(1/2:ℝ)) (w := w-c) hl (by linarith)
  dsimp only at h
  rw [show -(1/2:ℝ)+c- -(1/2) = c by ring,
    show 1/2-c- -(1/2:ℝ) = 1-c by ring] at h
  change -(1/2:ℝ)+(g26FirstCell l c:ℝ)*l ≤ -(1/2)+w ∧
    1/2-w < -(1/2)+(↑(g26LastCell l c)+1)*l
  constructor
  · exact h.1.trans_eq (by ring)
  · exact (show (1/2:ℝ)-w = 1/2-c-(w-c) by ring).le.trans_lt h.2

theorem g26LatticeCenter_middle {n : ℕ} {l c : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (i : g26CellIndices n l c) (k : Fin n) :
    |sweepLatticeCenter (g26LatticeOrigin n) l i k| ≤ 1/2 := by
  have ⟨h₀,h₁⟩ := (mem_g26CellIndices.mp i.property) k
  have hA : c/l ≤ (i.val k:ℝ) := (Int.le_ceil (c/l)).trans (by exact_mod_cast h₀)
  have hB : (i.val k:ℝ)+1 ≤ (1-c)/l := by
    have h' : i.val k+1 ≤ ⌊(1-c)/l⌋ := by unfold g26LastCell at h₁; omega
    have hh : (i.val k:ℝ)+1 ≤ (⌊(1-c)/l⌋ : ℝ) := by exact_mod_cast h'
    exact hh.trans (Int.floor_le _)
  have hA' := (div_le_iff₀ hl).mp hA
  have hB' := (le_div_iff₀ hl).mp hB
  change |-(1/2:ℝ)+((i.val k:ℝ)+1/2)*l| ≤ 1/2
  rw [abs_le]
  constructor <;> nlinarith

private theorem sweep_norm_le_dimension_mul {d : ℕ} {x : Ambient d} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ k : Fin d, |x k| ≤ M) : ‖x‖ ≤ d*M := by
  by_cases hd : d = 0
  · subst d
    have hx' : x = 0 := Subsingleton.elim _ _
    simp [hx']
  have hnd : (1:ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
  have hnorm : ‖x‖^2 ≤ (d:ℝ)*M^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _k : Fin d, M^2 := Finset.sum_le_sum fun k _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx k) _
      _ = _ := by simp
  have hMul := mul_le_mul_of_nonneg_right hnd (by positivity : 0 ≤ (d:ℝ)*M^2)
  nlinarith [norm_nonneg x, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hM, hMul]

/-- The recording balls of the actual symmetric lattice fit in one fixed
enclosing ball, independently of the cutoff depth and pitch. -/
theorem g26RecordingBall_enclosure {n : ℕ} {l c : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hc : 0 ≤ c)
    (i : g26CellIndices n l c)
    (j : Finset.Icc ⌊((-(1/2:ℝ)+c)-(-(1/2)+c))/l⌋
      ⌊((1/2-c)- (-(1/2)+c))/l⌋) :
    ball (sweepRecordingCenter (g26LatticeOrigin n) (-(1/2)+c) l i j)
      (2*((n+3:ℝ)*l)) ⊆ ball 0 (3*(n+3:ℝ)) := by
  let y := sweepRecordingCenter (g26LatticeOrigin n) (-(1/2)+c) l i j
  have hj := Finset.mem_Icc.mp j.property
  have hj₀ : (0:ℤ) ≤ j := by simpa only [sub_self, zero_div, Int.floor_zero] using hj.1
  have hj₁ : (j.val:ℝ) ≤ ((1/2-c)- (-(1/2)+c))/l :=
    (by exact_mod_cast hj.2 : (j.val:ℝ) ≤
      (⌊((1/2-c)- (-(1/2)+c))/l⌋ : ℝ)).trans (Int.floor_le _)
  have hJ := (le_div_iff₀ hl).mp hj₁
  have hJ₀ : 0 ≤ (j.val:ℝ) := by exact_mod_cast hj₀
  have hY (k : Fin ((n+1)+1)) : |y k| ≤ 1 := by
    refine Fin.lastCases ?_ (fun a ↦ Fin.lastCases ?_ (fun b ↦ ?_) a) k
    · simp [y]
    · simp only [y,sweepRecordingCenter_trans]
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hJ₀ hl.le]
    · simp only [y,sweepRecordingCenter_base]
      exact (g26LatticeCenter_middle hl hc i b).trans (by norm_num)
  have hYnorm := sweep_norm_le_dimension_mul (by norm_num : (0:ℝ) ≤ 1) hY
  intro x hx
  rw [mem_ball, dist_zero_right]
  have ht := dist_triangle x y 0
  rw [dist_zero_right, dist_zero_right] at ht
  have hh := mul_le_mul_of_nonneg_left hl₁ (by positivity : (0:ℝ) ≤ 2*(n+3))
  push_cast at hYnorm
  nlinarith only [mem_ball.mp hx, ht, hYnorm, hh]


theorem isOpen_sweepMicrocell {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) :
    IsOpen (sweepMicrocell base l i) := by
  rw [show sweepMicrocell base l i = ⋂ k : Fin n,
    {x | |x k-sweepLatticeCenter base l i k| < l/2} by ext x; simp [sweepMicrocell]]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt
    (((PiLp.continuous_apply 2 _ k).sub continuous_const).abs) continuous_const

theorem convex_sweepMicrocell {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) :
    Convex ℝ (sweepMicrocell base l i) := by
  intro x hx y hy a b ha hb hab k
  let c := sweepLatticeCenter base l i k
  have h₀ : |x k-c| < l/2 := hx k
  have h₁ : |y k-c| < l/2 := hy k
  change |a*x k+b*y k-c| < l/2
  have hRe : a*x k+b*y k-c = a*(x k-c)+b*(y k-c) := by
    calc
      _ = a*x k+b*y k-(a+b)*c := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hRe]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  by_cases h : 0 < a
  · have H := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₀ h)
      (mul_le_mul_of_nonneg_left h₁.le hb)
    rwa [← add_mul, hab, one_mul] at H
  · have hb' : 0 < b := by linarith
    have H := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₀.le ha)
      (mul_lt_mul_of_pos_left h₁ hb')
    rwa [← add_mul, hab, one_mul] at H

theorem sweepUnitBase_eq_microcell (n : ℕ) :
    sweepUnitBase n = sweepMicrocell (g26LatticeOrigin n) 1 (fun _ ↦ 0) := by
  ext y
  simp [sweepUnitBase, sweepMicrocell, sweepLatticeCenter, g26LatticeOrigin]

private theorem sweepUnitBase_depth_le_gap {n : ℕ} {x : Ambient (n+1)}
    (hx : dropLast x ∈ sweepUnitBase n) (i : Fin n) :
    infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ pyramidWallGap 0 1 i x := by
  have h (j : Fin n) : |(dropLast x) j - sweepLatticeCenter (g26LatticeOrigin n) 1 (fun _ ↦ 0) j|
      ≤ (1:ℝ)/2 := by
    have hh : dropLast x ∈ sweepMicrocell (g26LatticeOrigin n) 1 (fun _ ↦ 0) := by
      rwa [← sweepUnitBase_eq_microcell]
    exact (hh j).le
  rw [sweepUnitBase_eq_microcell]
  have h' := sweepMicrocell_depth_le_gap (g26LatticeOrigin n) (zero_lt_one' ℝ) (fun _ ↦ 0) h i
  simpa [pyramidWallGap, sweepLatticeCenter, g26LatticeOrigin, dropLast] using h'

private theorem exitSimilarity_infDist_image {d : ℕ} (a : Ambient d) {l : ℝ} (hl : 0 < l)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (S : Set (Ambient d)) (x : Ambient d) :
    infDist (exitSimilarity a hl O x) (exitSimilarity a hl O '' S) = l*infDist x S := by
  have himage : exitSimilarity a hl O '' S =
      (fun y ↦ a+y) '' (l • (O '' S)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨l • O x, ⟨O x,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [himage, exitSimilarity_apply]
  change infDist ((IsometryEquiv.addLeft a) (l • O x)) ((IsometryEquiv.addLeft a) '' (l • O '' S)) = _
  rw [infDist_image (IsometryEquiv.addLeft a).isometry, infDist_smul₀,
    infDist_image O.isometry, Real.norm_of_nonneg hl.le]

/-- Signed similarity also transports the *numerical* distance from the
wall, so the old wall aperture has exactly the same relative constant. -/
theorem sweepPlaced_depth_distance {n : ℕ} (base : Ambient n) {l : ℝ} (hl : 0 < l)
    (j : Grid n) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (x : Ambient (n+1)) :
    infDist (dropLast (exitSimilarity (sweepPredecessorCenter base l j) hl
      (sweepSignedOrientation σ flip) x)) (sweepMicrocell base l j)ᶜ =
      l*infDist (dropLast x) (sweepUnitBase n)ᶜ := by
  let f := exitSimilarity (sweepLatticeCenter base l j) hl (sweepSignedLinear σ flip)
  have himage : f '' sweepUnitBase n = sweepMicrocell base l j := by
    ext y
    obtain ⟨v,rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image]
    have h := sweepPlaced_mem_microcell_iff base hl j σ flip (horizontalLayer 0 v)
    rw [sweepPlaced_base_apply] at h
    have hh : dropLast (horizontalLayer 0 v) = v := dropLast_horizontalLayer 0 v
    rw [hh] at h
    exact h.symm
  rw [sweepPlaced_base_apply, ← himage, ← f.image_compl]
  exact exitSimilarity_infDist_image _ hl _ _ _

/-- Only the nonpositive part of the open fluid needs a bounded swept
prototype. An open domain satisfying the depth bound cannot meet the
closed lower half-space above the complement of its footprint. -/
theorem sweep_nonpositive_mem_unitBase {n : ℕ} {U : Set (Ambient (n+1))}
    (hU : IsOpen U) {b : ℝ}
    (hDepth : ∀ x ∈ U, -b*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x)
    {x : Ambient (n+1)} (hx : x ∈ U) (hH : planarHeight x ≤ 0) :
    dropLast x ∈ sweepUnitBase n := by
  by_contra hc
  have h0 : planarHeight x = 0 := by
    have h := hDepth x hx
    rw [infDist_zero_of_mem hc, mul_zero] at h
    linarith
  let v := fun t : ℝ ↦ horizontalLayer t (dropLast x)
  have hId : v (planarHeight x) = x := (splitLinear n).left_inv x
  have hOpen : IsOpen (v ⁻¹' U) :=
    hU.preimage (continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const))
  have hx' : (0:ℝ) ∈ v ⁻¹' U := by
    change v 0 ∈ U
    rw [← h0, hId]
    exact hx
  have hSub : v ⁻¹' U ⊆ Ici (0:ℝ) := by
    intro t ht
    have hv := hDepth (v t) ht
    have hDrop : dropLast (v t) = dropLast x := dropLast_horizontalLayer t (dropLast x)
    rw [hDrop, infDist_zero_of_mem hc, mul_zero] at hv
    simpa only [v, planarHeight, horizontalLayer_height, mem_Ici] using hv
  have := interior_maximal hSub hOpen hx'
  rw [interior_Ici] at this
  exact lt_irrefl _ this

/-- The depth envelope bounds the actual nonpositive frontier over the
interior of the old unit aperture. It therefore lies in the open root
with any larger aperture. -/
theorem sweep_frontier_over_unitBase_in_root {n : ℕ} {U : Set (Ambient (n+1))}
    (hU : IsOpen U) (hOut : upperHalfSpace n ⊆ U) {b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' < b)
    (hDepth : ∀ x ∈ U, -b'*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x) :
    (dropLast ⁻¹' sweepUnitBase n) ∩ frontier U ⊆ rootDoublePyramid 0 1 b := by
  intro x hx
  have hcont : Continuous fun x : Ambient (n+1) ↦ infDist (dropLast x) (sweepUnitBase n)ᶜ :=
    (continuous_infDist_pt ..).comp (continuous_dropLast n)
  have hd : U ⊆ {z | -b'*infDist (dropLast z) (sweepUnitBase n)ᶜ ≤ planarHeight z} :=
    fun _ hz ↦ hDepth _ hz
  have hh := closure_minimal hd (isClosed_le (continuous_const.mul hcont) continuous_planarHeight)
    (frontier_subset_closure hx.2)
  change -b'*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x at hh
  have hUp : planarHeight x ≤ 0 := le_of_not_gt (fun h ↦ hx.2.2 (by rw [hU.interior_eq]; exact hOut h))
  intro i
  have hPos : 0 < pyramidWallGap 0 1 i x := by
    have H := hx.1 i
    change |x i.castSucc| < 1/2 at H
    simpa [pyramidWallGap] using sub_pos.mpr H
  have hDist := sweepUnitBase_depth_le_gap hx.1 i
  have hAbs : pyramidHeight 0 x = -planarHeight x := by
    simp only [pyramidHeight, PiLp.zero_apply, sub_zero]
    exact abs_of_nonpos hUp
  rw [hAbs]
  exact (show -planarHeight x ≤ b'*infDist (dropLast x) (sweepUnitBase n)ᶜ by linarith).trans_lt
    ((mul_le_mul_of_nonneg_left hDist hb').trans_lt (mul_lt_mul_of_pos_right hbb hPos))

/-- The physically placed active root carries the complete predecessor
frontier above the installed open microcell. -/
theorem sweepPlaced_frontier_carrier {n : ℕ} {U A : Set (Ambient (n+1))}
    (hA : (dropLast ⁻¹' sweepUnitBase n) ∩ frontier U ⊆ A)
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (j : Grid n)
    (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) (R : ℝ) :
    let f := exitSimilarity (sweepPredecessorCenter base l j) hl (sweepSignedOrientation σ flip)
    sweepOldRegion base l j R ∩ frontier (f '' U) ⊆ f '' A := by
  dsimp only
  let f := exitSimilarity (sweepPredecessorCenter base l j) hl (sweepSignedOrientation σ flip)
  intro y hy
  obtain ⟨x,rfl⟩ := f.surjective y
  have hx : x ∈ frontier U := by
    have hh := hy.2
    change f x ∈ frontier (f '' U) at hh
    rw [← f.image_frontier] at hh
    exact f.injective.mem_set_image.mp hh
  have hBase : dropLast (f x) ∈ sweepMicrocell base l j := hy.1.1
  exact mem_image_of_mem f (hA ⟨(sweepPlaced_mem_microcell_iff base hl j σ flip x).mp hBase,hx⟩)


/-- The old root geometry needed by the frozen sweep. The cutoff geometry
is a certificate for each actual support-width cutoff. -/
structure SweepPredecessorGeometry {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (K b : ℝ) : Prop where
  upper_base : upperHalfSpace n ⊆ G.base
  depth : ∀ x ∈ G.fluid u, -b*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x
  uniform_cutoff : ∀ m, UniformPhaseModel (G.widthCutoff u m) K

/-- An open truncation of each old fluid used only as the bounded
prototype. Its addition to the upper half-space recovers the exact
physical width cutoff. -/
def sweepBoundedCutoff {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (m : ℕ) (b : ℝ) : Set (Ambient (n+1)) :=
  G.widthCutoff u m ∩ (dropLast ⁻¹' sweepUnitBase n) ∩ ball 0 ((n+2:ℝ)*(b+1))

theorem isOpen_sweepBoundedCutoff {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (m : ℕ) (b : ℝ) :
    IsOpen (sweepBoundedCutoff G u m b) := by
  have hQ : IsOpen (sweepUnitBase n) := sweepUnitBase_eq_microcell n ▸
    isOpen_sweepMicrocell (g26LatticeOrigin n) 1 (fun _ ↦ 0)
  exact ((G.isOpen_widthCutoff u m).inter (hQ.preimage (continuous_dropLast n))).inter isOpen_ball

/-- The lower part of the old cutoff is in the displayed bounded
prototype, so adjoining the upper half-space changes no point. -/
theorem upper_union_sweepBoundedCutoff {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (m : ℕ) {K b : ℝ} (hb : 0 ≤ b)
    (hn : 0 < n) (P : SweepPredecessorGeometry G u K b) :
    upperHalfSpace n ∪ sweepBoundedCutoff G u m b = G.widthCutoff u m := by
  refine subset_antisymm (union_subset (P.upper_base.trans subset_union_left) (fun _ hx ↦ hx.1.1)) ?_
  intro x hx
  by_cases hxp : x ∈ upperHalfSpace n
  · exact Or.inl hxp
  have hf := G.widthCutoff_subset_fluid u m hx
  have hH : planarHeight x ≤ 0 := le_of_not_gt hxp
  have hbase := sweep_nonpositive_mem_unitBase (G.open_fluid u) P.depth hf hH
  have hAbs : |planarHeight x| ≤ b/2 := by
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
    have hw := sweepUnitBase_depth_le_gap hbase i
    have hg : pyramidWallGap 0 1 i x ≤ 1/2 := by
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, one_div]
      linarith [abs_nonneg (x i.castSucc)]
    rw [abs_of_nonpos hH]
    have h := P.depth x hf
    have h' := mul_le_mul_of_nonneg_left (hw.trans hg) hb
    linarith
  have hcoord (i : Fin (n+1)) : |x i| ≤ b+1 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact hAbs.trans (by linarith)
    · have h : |x j.castSucc| < 1/2 := hbase j
      exact h.le.trans (by linarith)
  have hnorm := sweep_norm_le_dimension_mul (by linarith : 0 ≤ b+1) hcoord
  have hh : ((n+1:ℕ):ℝ)*(b+1) < (n+2:ℝ)*(b+1) := by
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  exact Or.inr ⟨⟨hx,hbase⟩,mem_ball.mpr (by rw [dist_zero_right]; exact hnorm.trans_lt hh)⟩

/-- The prototype at index `j` has already been signed and scaled,
but its translation is supplied separately by the macroblock's site. -/
def sweepPhysicalPrototype {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J)
    (u : X) (m : ℕ) (b : ℝ) {l : ℝ} (hl : 0 < l) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Set (Ambient (n+1)) :=
  exitSimilarity 0 hl (sweepSignedOrientation σ flip) '' sweepBoundedCutoff G u m b

private theorem sweep_horizon_similarity_preimage {n : ℕ} (c : Ambient (n+1))
    (hc : c (Fin.last n) = 0) {l : ℝ} (hl : 0 < l)
    (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    (exitSimilarity c hl (sweepSignedOrientation σ flip)) ⁻¹' upperHalfSpace n = upperHalfSpace n := by
  ext x
  change (0 < (c+l • sweepSignedOrientation σ flip x) (Fin.last n)) ↔ 0 < x (Fin.last n)
  rw [PiLp.add_apply, PiLp.smul_apply, hc, zero_add, smul_eq_mul, sweepSignedOrientation_height,
    mul_pos_iff_of_pos_left hl]

theorem sweep_horizon_similarity_image {n : ℕ} (c : Ambient (n+1))
    (hc : c (Fin.last n) = 0) {l : ℝ} (hl : 0 < l)
    (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    (exitSimilarity c hl (sweepSignedOrientation σ flip)) '' upperHalfSpace n = upperHalfSpace n := by
  let f := exitSimilarity c hl (sweepSignedOrientation σ flip)
  have hh : f ⁻¹' upperHalfSpace n = upperHalfSpace n := sweep_horizon_similarity_preimage c hc hl σ flip
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  change f x ∈ f '' upperHalfSpace n ↔ f x ∈ upperHalfSpace n
  rw [f.injective.mem_set_image]
  change x ∈ upperHalfSpace n ↔ x ∈ f ⁻¹' upperHalfSpace n
  rw [hh]

/-- The bounded physical prototype translated to its flat site gives
the actual mounted width cutoff after adjoining the upper half-space. -/
theorem sweepPhysicalPrototype_exact_cutoff {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (m : ℕ) {K b : ℝ} (hb : 0 ≤ b)
    (hn : 0 < n) (P : SweepPredecessorGeometry G u K b)
    (c : Ambient (n+1)) (hc : c (Fin.last n) = 0)
    {l : ℝ} (hl : 0 < l) (σ : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    upperHalfSpace n ∪ (fun v ↦ c+v) '' sweepPhysicalPrototype G u m b hl σ flip =
      exitSimilarity c hl (sweepSignedOrientation σ flip) '' G.widthCutoff u m := by
  rw [← upper_union_sweepBoundedCutoff G u m hb hn P, image_union,
    sweep_horizon_similarity_image c hc hl σ flip, sweepPhysicalPrototype, image_image]
  congr 2
  funext x
  simp only [exitSimilarity_apply, zero_add]


/-- The physical pitch at an octadic macrolattice level. -/
abbrev g26OctadicPitch (q : ℕ) : ℝ := resetOctadicSide q

theorem g26Center_height {n : ℕ} (l c : ℝ) (i : g26CellIndices n l c) :
    sweepPredecessorCenter (g26LatticeOrigin n) l i (Fin.last n) = 0 :=
  horizontalLayer_height ..

/-- Assemble the literal sweep of the complete symmetric microcells.
The cutoff prototype at every cell is obtained from the same actual
old width cutoff by its signed orientation and scale. -/
def g26FrozenMicrocellArray {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) :
    FrozenCapArray n (g26CellIndices n l c) (1/K) (((n+2:ℝ)*(b+1))/W) := by
  let base := g26LatticeOrigin n
  let I := g26CellIndices n l c
  let T := (n+2:ℝ)*(b+1)
  let a (i : I) := sweepPredecessorCenter base l i
  let V (i : I) := sweepPhysicalPrototype G u m b hl (σ i) (flip i)
  let Q (i : I) := sweepMicrocell base l i
  have hT : 0 < T := by dsimp [T]; positivity
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hTran (i : I) : upperHalfSpace n ∪ (fun y ↦ a i+y) '' V i =
      exitSimilarity (a i) hl (sweepSignedOrientation (σ i) (flip i)) '' G.widthCutoff u m :=
    sweepPhysicalPrototype_exact_cutoff G u m hb hn P (a i) (g26Center_height l c i) hl (σ i) (flip i)
  refine FrozenCapArray.ofPredecessors ((div_le_one hK₀).mpr hK)
    a V Q (-(1/2)+c) (1/2-c) (W*l) (l*T) (mul_pos hW hl) (mul_nonneg hl.le hT.le)
    ?_ (g26Center_height l c) ?_ ?_ (fun i ↦ convex_sweepMicrocell base l i) ?_ ?_ ?_ ?_ ?_
  · change l*T/(W*l) ≤ T/W
    have hh : l*T/(W*l) = T/W := by field_simp
    exact hh.le
  · intro i
    exact (exitSimilarity 0 hl (sweepSignedOrientation (σ i) (flip i))).isOpenMap _
      (isOpen_sweepBoundedCutoff G u m b)
  · rintro i _ ⟨x,hx,rfl⟩
    have hh : ‖x‖ < T := by simpa only [mem_ball, dist_zero_right] using hx.2
    simp only [exitSimilarity_apply, zero_add, norm_smul, Real.norm_of_nonneg hl.le,
      LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hh.le hl.le
  · intro i
    have he : dropLast (a i) = sweepLatticeCenter base l i := dropLast_horizontalLayer 0 _
    rw [he]
    intro k
    rw [sub_self, abs_zero]
    exact half_pos hl
  · intro i j hij
    refine Set.disjoint_left.mpr fun y hy hy' ↦ hij (Subtype.val_injective ?_)
    exact eq_of_mem_open_and_closed_sweepMicrocells base hl (fun k ↦ (hy k).le) hy'
  · rintro i _ ⟨x,hx,rfl⟩
    have h : a i+exitSimilarity 0 hl (sweepSignedOrientation (σ i) (flip i)) x =
        exitSimilarity (a i) hl (sweepSignedOrientation (σ i) (flip i)) x := by
      simp only [exitSimilarity_apply, zero_add]
    rw [h]
    exact (sweepPlaced_mem_microcell_iff base hl i (σ i) (flip i) x).mpr hx.1.2
  · rintro i _ ⟨x,hx,rfl⟩
    have h : a i+exitSimilarity 0 hl (sweepSignedOrientation (σ i) (flip i)) x =
        exitSimilarity (a i) hl (sweepSignedOrientation (σ i) (flip i)) x := by
      simp only [exitSimilarity_apply, zero_add]
    rw [h]
    change -(infDist (dropLast (exitSimilarity (sweepPredecessorCenter base l i) hl
      (sweepSignedOrientation (σ i) (flip i)) x)) (sweepMicrocell base l i)ᶜ / 8) ≤
        planarHeight (exitSimilarity (sweepPredecessorCenter base l i) hl
          (sweepSignedOrientation (σ i) (flip i)) x)
    rw [sweepPlaced_depth_distance, sweepPlaced_height]
    have h₀ := P.depth x (G.widthCutoff_subset_fluid u m hx.1.1)
    have hi := infDist_nonneg (x := dropLast x) (s := (sweepUnitBase n)ᶜ)
    have h₁ : -(infDist (dropLast x) (sweepUnitBase n)ᶜ/8) ≤ planarHeight x := by
      exact (show -(infDist (dropLast x) (sweepUnitBase n)ᶜ/8) ≤
        -b*infDist (dropLast x) (sweepUnitBase n)ᶜ from by nlinarith).trans h₀
    convert mul_le_mul_of_nonneg_left h₁ hl.le using 1
    ring
  · intro i z hz _ r hr
    have hUniform := (P.uniform_cutoff m).exitSimilarity_image (a i) hl
      (sweepSignedOrientation (σ i) (flip i))
    rw [← hTran i] at hUniform
    obtain ⟨x,y,hx,hy⟩ := hUniform.corkscrews z hz r hr
    have ha : 0 < (1/K)*r := mul_pos (one_div_pos.mpr hK₀) hr
    exact ⟨y,(mem_ball.mp (hy (mem_ball_self ha)).2).le,
      hy.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))⟩


theorem sweepPredecessor_floor {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hb : 0 ≤ b) (hn : 0 < n) {x : Ambient (n+1)} (hx : x ∈ G.fluid u) :
    -(b/2) ≤ planarHeight x := by
  by_cases hp : 0 ≤ planarHeight x
  · linarith
  have hq := sweep_nonpositive_mem_unitBase (G.open_fluid u) P.depth hx (le_of_not_ge hp)
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
  have hh := sweepUnitBase_depth_le_gap hq i
  have hg : pyramidWallGap 0 1 i x ≤ 1/2 := by
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, one_div]
    linarith [abs_nonneg (x i.castSucc)]
  have hd := P.depth x hx
  have := mul_le_mul_of_nonneg_left (hh.trans hg) hb
  linarith

theorem g26FrozenMicrocell_middle_eq {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) (i : g26CellIndices n l c) :
    (g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip).middleProductBase i =
      exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l i) hl
        (sweepSignedOrientation (σ i) (flip i)) '' G.widthCutoff u m :=
  sweepPhysicalPrototype_exact_cutoff G u m hb hn P _ (g26Center_height l c i) hl (σ i) (flip i)

private theorem g26FrozenMicrocell_prototype_uniform {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) (i : g26CellIndices n l c) :
    UniformPhaseModel (upperHalfSpace n ∪
      (g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip).prototypes i) K := by
  have h := sweepPhysicalPrototype_exact_cutoff G u m hb hn P 0 rfl hl (σ i) (flip i)
  rw [show (fun v : Ambient (n+1) ↦ 0+v) = id from funext zero_add, image_id] at h
  change UniformPhaseModel (upperHalfSpace n ∪ sweepPhysicalPrototype G u m b hl (σ i) (flip i)) K
  rw [h]
  exact (P.uniform_cutoff m).exitSimilarity_image _ hl _

/-- The actual symmetric array inherits the same planar comparison
constants for every cutoff and every pitch. Only the fixed factor `W`
in the ramp width enters the phase-model error. -/
theorem g26FrozenMicrocell_outwardPhaseModels {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W M τ : ℝ} (hW : 0 < W)
    (hRamp : (4*((n+2:ℝ)*(b+1))/W)*M ≤ τ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) :
    OutwardPhaseModels (n+1) (8*(80*K^2)^3) M τ (capVerticalSwap n ⁻¹'
      (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c hW σ flip).domain) := by
  let F := g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c hW σ flip
  have hPos : 0 < F.radius := by
    change 0 < l*((n+2:ℝ)*(b+1))
    positivity
  have hEq : 4*F.radius/F.width = 4*((n+2:ℝ)*(b+1))/W := by
    change 4*(l*((n+2:ℝ)*(b+1)))/(W*l) = _
    field_simp
  exact F.outwardPhaseModels_of_uniform_prototypes hPos
    (fun _ i ↦ isOpen_sweepMicrocell (g26LatticeOrigin n) l i)
    hK (by rwa [hEq]) (g26FrozenMicrocell_prototype_uniform G u P (by linarith)
      hb hb₁ hn m hl c hW σ flip)

/-- Provide every similarity and carrier field of the retained-window
constructor from the one old predecessor geometry and its chosen root. -/
def g26FrozenMicrocell_sitePlacement {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n)
    (p : Ambient (n+1)) (hp : p ∈ upperHalfSpace n)
    (A : Set (Ambient (n+1))) {bA : ℝ} (hAb : b < bA)
    (hCarrier : frontier (G.fluid u) ∩ rootDoublePyramid 0 1 bA ⊆ A)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) (R M : ℝ) {τ H : ℝ}
    (hτ : 0 ≤ τ) (hH : l*(b/2) ≤ H) :
    OctadicFrozenSitePlacement G u p A
      (fun m ↦ g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c hW σ flip)
      (g26LatticeOrigin n) l Subtype.val R (8*(80*K^2)^3) M τ H (1/K) := by
  let base := g26LatticeOrigin n
  let I := g26CellIndices n l c
  let a (i : I) := sweepPredecessorCenter base l i
  let O (i : I) := sweepSignedOrientation (σ i) (flip i)
  let f (i : I) := exitSimilarity (a i) hl (O i)
  have h₀ : 1 ≤ K := by linarith
  have hUpper (m : ℕ) (i : I) : upperHalfSpace n ⊆ f i '' G.widthCutoff u m := by
    rw [← sweep_horizon_similarity_image (a i) (g26Center_height l c i) hl (σ i) (flip i)]
    exact image_mono (P.upper_base.trans subset_union_left)
  have hLow (i : I) (z : Ambient (n+1)) (hz : z ∈ f i '' G.fluid u) : -H ≤ planarHeight z := by
    obtain ⟨v,hv,rfl⟩ := hz
    have hd := sweepPredecessor_floor P hb hn hv
    change -H ≤ planarHeight (exitSimilarity (sweepPredecessorCenter base l i) hl
      (sweepSignedOrientation (σ i) (flip i)) v)
    rw [sweepPlaced_height]
    have h := mul_le_mul_of_nonneg_left hd hl.le
    linarith
  have hUniform (m : ℕ) (i : I) : UniformPhaseModel (f i '' G.widthCutoff u m) K :=
    (P.uniform_cutoff m).exitSimilarity_image (a i) hl (O i)
  refine {
    center := a
    scale := fun _ ↦ l
    scale_pos := fun _ ↦ hl
    turn := O
    pole := fun i ↦ ?_
    cutoff_eq := fun m i ↦ g26FrozenMicrocell_middle_eq G u P h₀ hb hb₁ hn m hl c hW σ flip i
    upper := hUpper
    lower := hLow
    corkscrews := fun m i ↦ (hUniform m i).corkscrews
    isolated_models := fun m i ↦ ?_
    projection_root := fun i ↦ ?_
  }
  · change 0 < planarHeight (exitSimilarity (sweepPredecessorCenter base l i) hl
      (sweepSignedOrientation (σ i) (flip i)) p)
    rw [sweepPlaced_height]
    exact mul_pos hl (show 0 < planarHeight p from hp)
  · have hprod := outwardPhaseModels_planarProductDomain (M := M) h₀ hτ (hUniform m i)
      (hUpper m i) (fun z hz ↦ hLow i z (image_mono (G.widthCutoff_subset_fluid u m) hz))
    have hKp : 1 ≤ 8*K^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg K)]
    have hK' : 8*K^3 ≤ 8*(80*K^2)^3 := by
      have hh : K ≤ 80*K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (show 0 ≤ K by linarith)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hh _) (by norm_num)
    refine ⟨hprod.connected,hprod.upper,hprod.lower,?_⟩
    intro z hz r hr
    obtain ⟨V,hV,h⟩ := hprod.localModels z hz r hr
    exact ⟨V,hV.mono_constant (zero_lt_one.trans_le hKp) hK',h⟩
  · exact sweepPlaced_frontier_carrier
      (fun _ hx ↦ hCarrier ⟨hx.2,
        sweep_frontier_over_unitBase_in_root (G.open_fluid u)
          (P.upper_base.trans (subset_union_left.trans (G.widthCutoff_subset_fluid u 0)))
          hb hAb P.depth hx⟩)
      base hl i (σ i) (flip i) R


/-- A complete physical lattice cell is contained in the smaller
basal cube left after removing the symmetric outer collar. -/
theorem g26Microcell_inside_collared {n : ℕ} {l c : ℝ} (hl : 0 < l)
    (i : g26CellIndices n l c) {x : Ambient n}
    (hx : x ∈ sweepMicrocell (g26LatticeOrigin n) l i) (k : Fin n) :
    |x k| ≤ 1/2-c := by
  have ⟨h₀,h₁⟩ := (mem_g26CellIndices.mp i.property) k
  have hA : c/l ≤ (i.val k:ℝ) := (Int.le_ceil (c/l)).trans (by exact_mod_cast h₀)
  have hB : (i.val k:ℝ)+1 ≤ (1-c)/l := by
    have h' : i.val k+1 ≤ ⌊(1-c)/l⌋ := by unfold g26LastCell at h₁; omega
    have hh : (i.val k:ℝ)+1 ≤ (⌊(1-c)/l⌋ : ℝ) := by exact_mod_cast h'
    exact hh.trans (Int.floor_le _)
  have hA' := (div_le_iff₀ hl).mp hA
  have hB' := (le_div_iff₀ hl).mp hB
  have h := hx k
  change |x k - (-(1/2:ℝ)+((i.val k:ℝ)+1/2)*l)| < l/2 at h
  rw [abs_lt] at h
  rw [abs_le]
  constructor <;> nlinarith [h.1,h.2]

private theorem g26_capSwap_basal {n : ℕ} (x : Ambient ((n+1)+1)) (j : Fin n) :
    capVerticalSwap n x j.castSucc.castSucc = x j.castSucc.castSucc := by
  have h₁ : j.castSucc.castSucc ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  have h₂ : j.castSucc.castSucc ≠ (Fin.last n).castSucc :=
    (Fin.castSucc_injective _).ne (Fin.castSucc_ne_last _)
  change x.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _) = _
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem g26_capSwap_transverse {n : ℕ} (x : Ambient ((n+1)+1)) :
    capVerticalSwap n x (Fin.last (n+1)) = x (Fin.last n).castSucc := by
  change x.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (Fin.last (n+1))) = _
  rw [Equiv.swap_apply_left]

private theorem g26_capSwap_height {n : ℕ} (x : Ambient ((n+1)+1)) :
    capVerticalSwap n x (Fin.last n).castSucc = planarHeight x := by
  change x.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (Fin.last n).castSucc) = _
  rw [Equiv.swap_apply_right]
  rfl

/-- The frozen matrix has a uniform planar floor given by the physical
prototype radius. -/
theorem g26FrozenMicrocell_floor {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    ∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -(l*((n+2:ℝ)*(b+1))) ≤ planarHeight z := by
  intro F z hz
  have h := F.lower_coordinate (capVerticalSwap n z) hz
  change -(l*((n+2:ℝ)*(b+1))) ≤ capVerticalSwap n z (Fin.last n).castSucc at h
  rwa [g26_capSwap_height] at h

/-- The shallow frozen root is automatic for the installed array once
the actual prototype radius is at most the chosen aperture times the
outer collar width. -/
theorem g26FrozenMicrocell_root_thin {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) {c : ℝ} (_hc : 0 ≤ c) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
    (flip : g26CellIndices n l c → Fin n → Bool)
    {bRoot b' : ℝ} (hb' : 0 ≤ b') (hRoot : 0 < bRoot)
    (hThin : l*((n+2:ℝ)*(b+1)) ≤ b'*c) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) 0 1 bRoot ⊆ closedThinPyramid 0 1 b' := by
  intro F
  let D := capVerticalSwap n ⁻¹' F.domain
  let Collar : Set (Ambient ((n+1)+1)) :=
    {z | ∀ i : Fin (n+1), |z i.castSucc| ≤ 1/2-c}
  have hClosed : IsClosed Collar := by
    rw [show Collar = ⋂ i : Fin (n+1), {z | |z i.castSucc| ≤ 1/2-c} by ext z; simp [Collar]]
    exact isClosed_iInter fun i ↦ isClosed_le ((PiLp.continuous_apply 2 _ i.castSucc).abs) continuous_const
  have hIn : D ⊆ {z | 0 ≤ planarHeight z} ∪ Collar := by
    intro x h
    by_cases hp : 0 ≤ planarHeight x
    · exact Or.inl hp
    let z := capVerticalSwap n x
    have hz : z ∈ F.domain := h
    have hp' : ¬ 0 < z (Fin.last n).castSucc := by
      change ¬ 0 < capVerticalSwap n x (Fin.last n).castSucc
      rw [g26_capSwap_height]
      exact fun hh ↦ hp hh.le
    rcases hz with hh | ⟨ha,i,v,hv,he⟩
    · exact (hp' hh).elim
    · apply Or.inr
      have hs : dropLast z ∈ physicalCapSite F.centers F.prototypes
          (capAmplitude F.lo F.hi F.width) (z (Fin.last (n+1))) i := ⟨ha,v,hv,he⟩
      have hbase := F.supported _ i _ hs
      change dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin n) l i at hbase
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hP : 0 < min (z (Fin.last (n+1))-F.lo) (F.hi-z (Fin.last (n+1))) / F.width := by
          unfold capAmplitude at ha
          exact (lt_min_iff.mp ((lt_max_iff.mp ha).resolve_right (lt_irrefl _))).1
        have hMin := (div_pos_iff_of_pos_right F.width_pos).mp hP
        have hMin' := lt_min_iff.mp hMin
        have hEq : z (Fin.last (n+1)) = x (Fin.last n).castSucc := g26_capSwap_transverse x
        change 0 < z (Fin.last (n+1)) - (-(1/2)+c) ∧ 0 < (1/2-c)- z (Fin.last (n+1)) at hMin'
        rw [hEq] at hMin'
        rw [abs_le]
        constructor <;> linarith [hMin'.1,hMin'.2]
      · have hh := g26Microcell_inside_collared hl i hbase j
        change |capVerticalSwap n x j.castSucc.castSucc| ≤ 1/2-c at hh
        rwa [g26_capSwap_basal] at hh
  have hFloor : closure D ⊆ {z | -(l*((n+2:ℝ)*(b+1))) ≤ planarHeight z} :=
    closure_minimal (fun _ hz ↦ g26FrozenMicrocell_floor G u P hK hb hb₁ hn m hl c hW σ flip _ hz)
      (isClosed_le continuous_const continuous_planarHeight)
  intro x hx
  have hZ := frontier_subset_closure hx.1
  have hL : -(l*((n+2:ℝ)*(b+1))) ≤ planarHeight x := hFloor hZ
  have hNonPos : planarHeight x ≤ 0 := by
    apply le_of_not_gt
    intro hxpos
    have hxD : x ∈ D := by
      change capVerticalSwap n x ∈ F.domain
      exact Or.inl (show 0 < capVerticalSwap n x (Fin.last n).castSucc from by
        rwa [g26_capSwap_height])
    exact hx.1.2 (by rw [((F.isOpen_domain).preimage (continuous_capVerticalSwap n)).interior_eq]; exact hxD)
  intro i
  have hg : 0 ≤ pyramidWallGap 0 1 i x := by
    have hh := hx.2 i
    exact (mul_pos_iff_of_pos_left hRoot).mp (lt_of_le_of_lt (abs_nonneg _) hh) |>.le
  refine ⟨hg, ?_⟩
  have hH : pyramidHeight 0 x = -planarHeight x := by
    simp only [pyramidHeight, PiLp.zero_apply, sub_zero]
    exact abs_of_nonpos hNonPos
  rw [hH]
  by_cases hp : planarHeight x = 0
  · rw [hp, neg_zero]
    exact mul_nonneg hb' hg
  · have hC := closure_minimal hIn ((isClosed_le continuous_const continuous_planarHeight).union hClosed) hZ
    have hCollar : x ∈ Collar := hC.resolve_left (fun hh ↦ hp (le_antisymm hNonPos hh))
    have hG : c ≤ pyramidWallGap 0 1 i x := by
      have hh := hCollar i
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, one_div]
      linarith
    exact (show -planarHeight x ≤ l*((n+2:ℝ)*(b+1)) from by linarith).trans
      (hThin.trans (mul_le_mul_of_nonneg_left hG hb'))


/-- The fixed vertical fiber above each actual cell center lies in a
single enclosing observation ball. -/
theorem g26CenterFiber_enclosure {n : ℕ} {l c H b' : ℝ}
    (hl : 0 < l) (hc : 0 ≤ c) (hH : 0 ≤ H) (hb' : 0 ≤ b')
    (i : g26CellIndices n l c) (t : ℝ) (ht : t ∈ Icc (-H-1) 1) :
    horizontalLayer t (horizontalLayer ((-(1/2)+c+(1/2-c))/2)
      (sweepLatticeCenter (g26LatticeOrigin n) l i)) ∈ closedBall 0 ((n+3:ℝ)*(H+b'+2)) := by
  let x := horizontalLayer t (horizontalLayer ((-(1/2)+c+(1/2-c))/2)
    (sweepLatticeCenter (g26LatticeOrigin n) l i))
  have h (k : Fin ((n+1)+1)) : |x k| ≤ H+1 := by
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun a ↦ ?_) j) k
    · simp only [x,horizontalLayer_height]
      rw [abs_le]
      exact ⟨by linarith [ht.1], ht.2.trans (by linarith)⟩
    · have h₀ : (-(1/2)+c+(1/2-c))/2 = (0:ℝ) := by ring
      change |(horizontalLayer t (horizontalLayer _ _)) (Fin.last n).castSucc| ≤ _
      simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last, h₀, abs_zero]
      linarith
    · have hh := g26LatticeCenter_middle hl hc i a
      exact (by
        change |(horizontalLayer t (horizontalLayer _ _)) a.castSucc.castSucc| ≤ _
        simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc]
        exact hh.trans (by linarith))
  have hnorm := sweep_norm_le_dimension_mul (by linarith : 0 ≤ H+1) h
  rw [mem_closedBall, dist_zero_right]
  apply hnorm.trans
  push_cast
  have := mul_le_mul_of_nonneg_left (show H+1 ≤ H+b'+2 by linarith)
    (show (0:ℝ) ≤ n+2 by positivity)
  nlinarith [mul_nonneg (show 0 ≤ (H+b'+2) by linarith) (show (0:ℝ) ≤ 1 by norm_num)]

/-- The literal collared G26 lattice and exact mounted predecessor
cutoffs instantiate the measured frozen-window datum. Both the
observation and recording radii are bounded independently of the pitch.
The output concerns the microcell sweep; the independent graph witness
in the transverse collar is not part of this array. -/
theorem uniform_g26_microcell_window_data {n : ℕ} {K b W M τ bRoot b' : ℝ}
    (hn : 0 < n) (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8)
    (hW : 1 ≤ W) (hτ : 0 ≤ τ) (hRoot : 0 < bRoot) (hb' : 0 ≤ b')
    (hM : ((8*(80*K^2)^3)+3)*(32*(8*(80*K^2)^3)) ≤ M)
    (hτK : τ ≤ 1/(16*(8*(80*K^2)^3)^2))
    (hRamp : (4*((n+2:ℝ)*(b+1))/W)*M ≤ τ) :
    let T := (n+2:ℝ)*(b+1)
    ∃ A₀ γ₀ A₁ γ₁ : ℝ, 0 ≤ A₀ ∧ 0 < γ₀ ∧ 0 ≤ A₁ ∧ 0 < γ₁ ∧
      ∀ {X J : Type} [TopologicalSpace X]
        (G : ResetMotion (n+1) X J) (u₀ : X) (P : SweepPredecessorGeometry G u₀ K b)
        (p : Ambient (n+1)) (_hp : p ∈ upperHalfSpace n)
        (A : Set (Ambient (n+1))) {bA : ℝ} (_hAb : b < bA)
        (_hCarrier : frontier (G.fluid u₀) ∩ rootDoublePyramid 0 1 bA ⊆ A)
        {w u l : ℝ} (_hw : 0 < w) (_hw₁ : w < 1/2) (_hu : 0 < u) (_hu₁ : u ≤ 1/2)
        (hl : 0 < l) (_hRampWidth : W*l ≤ w/2) (_hThin : l*T ≤ b'*(w/4))
        (σ : g26CellIndices n l (w/4) → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l (w/4) → Fin n → Bool)
        {Λ : ℝ}, 1 < Λ →
      let F (m : ℕ) := g26FrozenMicrocellArray G u₀ P (by linarith)
        hb hb₁ hn m hl (w/4) (zero_lt_one.trans_le hW) σ flip
      Nonempty (OctadicFrozenWindows.{0,0,0,0} G u₀ p A F
        (capVerticalSwap n ⁻¹' rootDoublePyramid 0 1 bRoot) (8*(80*K^2)^3) M τ T (1/K) Λ
        (ENNReal.ofReal (A₀*w^γ₀+A₁*u^γ₁))) := by
  intro T
  let K' := 8*(80*K^2)^3
  let R := (n+3:ℝ)*(T+b'+2)
  let R₀ := 3*(n+3:ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hK' : 1 ≤ K' := by
    have hk : 1 ≤ 80*K^2 := by nlinarith
    have hh := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hk 3
    dsimp [K']
    norm_num at hh
    linarith
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨A₀,γ₀,A₁,γ₁,hA₀,hγ₀,hA₁,hγ₁,hBuild⟩ :=
    uniform_exists_octadicFrozenWindows_of_installed_lattice (n := n) (b := bRoot) (H := T)
      hK' hM hτ hτK hT.le 0 (show 0 < (1:ℝ) by norm_num) hb' hR₀
  refine ⟨A₀,γ₀,A₁,γ₁,hA₀,hγ₀,hA₁,hγ₁, ?_⟩
  intro X J _ G u₀ P p hp A bA hAb hCarrier w u l hw hw₁ hu hu₁ hl hRampWidth hThin σ flip Λ hΛ F
  have hc : 0 ≤ w/4 := by positivity
  have hW₀ := zero_lt_one.trans_le hW
  have hlw : l ≤ w/2 :=
    (show l ≤ W*l from by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW hl.le).trans hRampWidth
  have hl₁ : l ≤ 1 := by linarith
  have hFloor m z hz : -T ≤ planarHeight z :=
    (show -T ≤ -(l*T) from by nlinarith [mul_le_mul_of_nonneg_right hl₁ hT.le]).trans
      (g26FrozenMicrocell_floor G u₀ P (by linarith) hb hb₁ hn m hl (w/4) hW₀ σ flip z hz)
  have hThin' (m : ℕ) :
      doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) 0 1 bRoot ⊆ closedThinPyramid 0 1 b' :=
    g26FrozenMicrocell_root_thin G u₀ P (by linarith) hb hb₁ hn m hl hc hW₀ σ flip hb' hRoot hThin
  have hBound (m : ℕ) : doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) 0 1 bRoot ⊆
      closedBall 0 R := by
    intro z hz
    have hh := closedThinPyramid_subset_ball (Nat.zero_lt_succ n) (by norm_num) hb' (hThin' m hz)
    apply ball_subset_closedBall (ε := R)
    apply (ball_subset_ball ?_) hh
    dsimp [R]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show 1+b' ≤ T+b'+2 by linarith)
      (show 0 ≤ (n:ℝ)+3 by positivity)]
  have hGap (m : ℕ) :=
    sweep_cap_junctions_in_outer_collar (F m) 0 (ell := 1) (w := w)
      (by simp only [PiLp.zero_apply, zero_sub]; rfl)
      (by simp only [PiLp.zero_apply, zero_add]; rfl)
      (show (F m).width ≤ w/2 from hRampWidth)
  have hWin := hBuild G u₀ p A F
    (fun m ↦ g26FrozenMicrocell_outwardPhaseModels G u₀ P hK hb hb₁ hn m hl (w/4) hW₀ hRamp σ flip)
    hFloor hThin' Subtype.val Subtype.val_injective (g26LatticeOrigin n) hl
    (fun _ _ _ ↦ rfl) (fun _ ↦ g26FirstCell l (w/4)) (fun _ ↦ g26LastCell l (w/4))
    (fun j hj ↦ ⟨⟨j, mem_g26CellIndices.mpr hj⟩,rfl⟩)
    (fun _ i j ↦ g26RecordingBall_enclosure hl hl₁ hc i j)
    hw hw₁ hu hu₁ (show 0 ≤ R by dsimp [R]; positivity) (show 0 < w/4 by positivity)
    hBound (fun k ↦ by simpa only [PiLp.zero_apply, zero_sub, zero_add] using
      g26Lattice_fit_outer_width hl (by linarith : w/4+l < w) k)
    (fun m ↦ (hGap m).1) (fun m ↦ (hGap m).2)
    (fun _ i t ht ↦ g26CenterFiber_enclosure hl hc hT.le hb' i t ht)
    (g26FrozenMicrocell_sitePlacement G u₀ P hK hb hb₁ hn p hp A hAb hCarrier hl (w/4)
      hW₀ σ flip (R+w/4) M hτ (by
        have ht : 0 ≤ (b/2:ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hl₁ ht, show b/2 ≤ T by dsimp [T]; nlinarith]))
    hΛ
  simpa only [div_one] using hWin


/-- An outward matrix whose depth is small compared with the fixed root
aperture has a boundary observation ball of pitch-independent radius
above the basal center. -/
theorem centeredDoublePyramid_anchor_of_floor {d : ℕ}
    {D : Set (Ambient (d+1))} (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    {a b : ℝ} (hb : 0 < b) (hSmall : a ≤ b/8)
    (hFloor : ∀ z ∈ D, -a ≤ planarHeight z) :
    ∃ x ∈ frontier D, ‖x‖ ≤ b/8 ∧
      ball x (b/(8*(1+b))) ⊆ rootDoublePyramid 0 1 b := by
  let c : Ambient d := 0
  let p := horizontalLayer 1 c
  let q := horizontalLayer (-a-1) c
  have hp : p ∈ D := hUpper (show 0 < p (Fin.last d) from by simp [p])
  have hq : q ∉ D := by
    intro h
    have hh := hFloor q h
    have hqH : planarHeight q = -a-1 := horizontalLayer_height ..
    rw [hqH] at hh
    linarith
  obtain ⟨x,hSeg,hFront⟩ := frontier_in_segment hD hp hq
  have hDepth : -a ≤ planarHeight x := closure_minimal
    (show D ⊆ {z | -a ≤ planarHeight z} from fun _ h ↦ hFloor _ h)
    (isClosed_le continuous_const continuous_planarHeight) (frontier_subset_closure hFront)
  have hNonPos : planarHeight x ≤ 0 :=
    le_of_not_gt (fun h ↦ hFront.2 (by rw [hD.interior_eq]; exact hUpper h))
  have hH : |planarHeight x| ≤ a := by rw [abs_of_nonpos hNonPos]; linarith
  have hBase (i : Fin d) : x i.castSucc = 0 := by
    obtain ⟨s,t,_,_,_,rfl⟩ := hSeg
    simp [p,q,c, horizontalLayer, PiLp.smul_apply, PiLp.add_apply]
  have hNorm : ‖x‖ ≤ a := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp only [hBase, Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_add, Real.sqrt_sq (abs_nonneg _)]
    exact hH
  let ρ := b/(8*(1+b))
  have hρ : 0 < ρ := div_pos hb (by positivity)
  have hRho : (1+b)*ρ = b/8 := by dsimp [ρ]; field_simp
  refine ⟨x,hFront,hNorm.trans hSmall,?_⟩
  intro y hy i
  have h₁ := PiLp.dist_apply_le y x i.castSucc
  rw [Real.dist_eq, hBase, sub_zero] at h₁
  have h₂ := PiLp.dist_apply_le y x (Fin.last d)
  rw [Real.dist_eq] at h₂
  change |planarHeight y - planarHeight x| ≤ dist y x at h₂
  have h₃ : |planarHeight y| ≤ |planarHeight y-planarHeight x|+|planarHeight x| := by
    have h := abs_add_le (planarHeight y-planarHeight x) (planarHeight x)
    rwa [sub_add_cancel] at h
  have hyH : pyramidHeight 0 y = |planarHeight y| := by
    simp only [pyramidHeight, planarHeight, PiLp.zero_apply, sub_zero]
  rw [hyH]
  simp only [pyramidWallGap, PiLp.zero_apply, sub_zero]
  have hd : dist y x < ρ := mem_ball.mp hy
  have hb' := mul_le_mul_of_nonneg_left (h₁.trans hd.le) hb.le
  nlinarith only [h₂,hd,h₃,hH,hSmall,hb',hRho,hb]

theorem g26OctadicPitch_inv (q : ℕ) : g26OctadicPitch q = ((8:ℝ)^q)⁻¹ := by
  simp [g26OctadicPitch, resetOctadicSide, inv_pow]

end

end ABG5
