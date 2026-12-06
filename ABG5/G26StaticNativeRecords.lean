module

public import ABG5.G26FrozenPrototype
public import ABG5.G26ActualSweepFrontier
public import ABG5.PolyhedralTerminalAtlas
public import ABG5.PhysicalTerminalTail

/-! The actual level-zero affine records for the fixed geometry of G26. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- A fixed affine cut and the center of its level-zero observation ball. -/
structure G26StaticNativeRecord (d : ℕ) where
  cut : TerminalAffineCut d
  center : Ambient d

def G26StaticNativeRecord.carrier {d : ℕ} (R : G26StaticNativeRecord d) (l C : ℝ) :
    Set (Ambient d) := R.cut.points ∩ ball R.center (C * terminalBlockSide l 0)

def G26StaticNativeRecord.image {d : ℕ} (R : G26StaticNativeRecord d)
    (e : Ambient d ≃ᵢ Ambient d) : G26StaticNativeRecord d :=
  ⟨R.cut.isometricImage e,e R.center⟩

theorem G26StaticNativeRecord.mem_image {d : ℕ} (R : G26StaticNativeRecord d)
    (e : Ambient d ≃ᵢ Ambient d) {l C : ℝ} {z : Ambient d} (hz : z ∈ R.carrier l C) :
    e z ∈ (R.image e).carrier l C := by
  refine ⟨?_,?_⟩
  · change e z ∈ (R.cut.isometricImage e).points
    rw [TerminalAffineCut.points_isometricImage]
    exact mem_image_of_mem e hz.1
  · simpa only [mem_ball, G26StaticNativeRecord.image, e.dist_eq] using hz.2

private theorem staticBlock_zero (l : ℝ) : terminalBlockSide l 0 = l := by
  simp [terminalBlockSide, resetOctadicSide]

/-- The physical root-wall record has exactly the usual basal rim as its cut. -/
def g26StaticRootRecord {d : ℕ} (o : Ambient (d+1)) (q : Fin d × Bool) :
    G26StaticNativeRecord (d+1) :=
  ⟨⟨pyramidWallDirection q.1,pyramidWallOrigin o 1 q.1 q.2,
    pyramidWallDirection_codim q.1⟩,o⟩

theorem g26StaticRootRecord_points {d : ℕ} (o : Ambient (d+1)) (q : Fin d × Bool) :
    (g26StaticRootRecord o q).cut.points = pyramidWallEdge o 1 q.1 q.2 := rfl

/-- Take `o = 0` in the centered phase and `o = attenuationUnitCenter d`
in world coordinates. The constant only depends on the fixed pitch and root. -/
theorem g26StaticRootRecord_mem {d : ℕ} (hd : 0 < d) (o : Ambient (d+1))
    {B l : ℝ} (hB : 0 ≤ B) (hl : 0 < l) (q : Fin d × Bool) {z : Ambient (d+1)}
    (hz : z ∈ closedThinPyramid o 1 B) (hw : z ∈ pyramidWallEdge o 1 q.1 q.2) :
    z ∈ (g26StaticRootRecord o q).carrier l (((d:ℝ)+2)*(1+B)/l) := by
  refine ⟨hw,?_⟩
  change z ∈ ball o ((((d:ℝ)+2)*(1+B)/l)*terminalBlockSide l 0)
  rw [staticBlock_zero, div_mul_cancel₀ _ hl.ne']
  simpa only [mul_one] using closedThinPyramid_subset_ball hd one_pos hB hz

/-- A root wall strip is close to the finite physical wall records with
bounded recording balls, also in world coordinates. -/
theorem g26StaticRootRecord_near {d : ℕ} (hd : 0 < d) (o : Ambient (d+1))
    {B l δ : ℝ} (hB : 0 ≤ B) (hl : 0 < l) (hδ : δ ≤ 1) {x : Ambient (d+1)}
    (hx : x ∈ closedThinPyramid o 1 B) (i : Fin d) (hGap : pyramidWallGap o 1 i x < δ) :
    ∃ s : Bool, ∃ z ∈ (g26StaticRootRecord o (i,s)).carrier l (((d:ℝ)+3)*(1+B)/l),
      dist x z < (1+B)*δ := by
  obtain ⟨s,hs⟩ := thin_pyramid_wall_tube hB hx i hGap
  have hWall : (pyramidWallEdge o 1 i s).Nonempty := by
    refine ⟨pyramidWallOrigin o 1 i s,?_⟩
    simp [pyramidWallEdge]
  obtain ⟨z,hz,hdist⟩ := (infDist_lt_iff hWall).mp hs
  refine ⟨s,z,⟨hz,?_⟩,hdist⟩
  change dist z o < (((d:ℝ)+3)*(1+B)/l)*terminalBlockSide l 0
  rw [staticBlock_zero, div_mul_cancel₀ _ hl.ne']
  have hx' : dist x o < ((d:ℝ)+2)*(1+B) := by
    simpa only [mem_ball,mul_one] using closedThinPyramid_subset_ball hd one_pos hB hx
  rw [dist_comm x z] at hdist
  have hb := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 1+B by linarith)
  linarith only [dist_triangle z x o,hdist,hx',hb]

abbrev G26StaticMicrocellIndex (n : ℕ) (l c : ℝ) :=
  g26CellIndices n l c × Fin n × Bool

/-- The actual physical lateral wall of one old microcell, at height zero.
The transverse direction is free inside this affine cut. -/
def g26StaticMicrocellRecord {n : ℕ} (l c : ℝ) (q : G26StaticMicrocellIndex n l c) :
    G26StaticNativeRecord (n+1+1) :=
  let o := sweepRecordingCenter (g26LatticeOrigin n) 0 l q.1 0
  let j := q.2.1.castSucc
  ⟨⟨pyramidWallDirection j,pyramidWallOrigin o l j q.2.2,pyramidWallDirection_codim j⟩,0⟩

/-- An actual swept frontier point on a closed installed cell's basal
rim has zero height and lies on one of its two literal wall cuts. -/
theorem g26StaticMicrocellRecord_cut {n : ℕ} {a C l c : ℝ}
    (F : FrozenCapArray n (g26CellIndices n l c) a C) (hl : 0 < l)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell (g26LatticeOrigin n) l j)
    {z : Ambient (n+1+1)} (hz : z ∈ frontier (capVerticalSwap n ⁻¹' F.domain))
    (i : g26CellIndices n l c)
    (hBase : ∀ k : Fin n, |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k| ≤ l/2)
    (k : Fin n)
    (hWall : |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k| = l/2) :
    ∃ s : Bool, z ∈ (g26StaticMicrocellRecord l c (i,k,s)).cut.points := by
  let o := sweepRecordingCenter (g26LatticeOrigin n) 0 l i 0
  have hThin := frozen_frontier_depth_at_installed_microcell F (g26LatticeOrigin n) hl
    (fun j ↦ (j:Grid n)) hFoot hz i hBase k
  change |planarHeight z| ≤ pyramidWallGap o l k.castSucc z/8 at hThin
  rw [pyramidWallGap, sweepRecordingCenter_base, hWall, sub_self, zero_div] at hThin
  have hy : z (Fin.last (n+1)) = 0 := abs_eq_zero.mp (le_antisymm hThin (abs_nonneg _))
  by_cases h : 0 ≤ z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k
  · refine ⟨true, ?_⟩
    change z ∈ pyramidWallEdge o l k.castSucc true
    rw [mem_pyramidWallEdge_iff, sweepRecordingCenter_base, sweepRecordingCenter_height]
    rw [abs_of_nonneg h] at hWall
    exact ⟨by simp only [ite_true]; linarith, hy⟩
  · refine ⟨false, ?_⟩
    change z ∈ pyramidWallEdge o l k.castSucc false
    rw [mem_pyramidWallEdge_iff, sweepRecordingCenter_base, sweepRecordingCenter_height]
    rw [abs_of_neg (lt_of_not_ge h)] at hWall
    exact ⟨by simp only [Bool.false_eq_true, ite_false]; linarith, hy⟩

/-- All static microcell records fit the same level-zero ball in the
centered root. Their labels and recording constants are independent of cutoff. -/
theorem g26StaticMicrocellRecord_mem {n : ℕ} {a C B l c : ℝ}
    (F : FrozenCapArray n (g26CellIndices n l c) a C) (hl : 0 < l) (hB : 0 ≤ B)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell (g26LatticeOrigin n) l j)
    {z : Ambient (n+1+1)} (hz : z ∈ frontier (capVerticalSwap n ⁻¹' F.domain))
    (hRoot : z ∈ closedThinPyramid 0 1 B) (i : g26CellIndices n l c)
    (hBase : ∀ k : Fin n, |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k| ≤ l/2)
    (hRim : ¬ dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin n) l i) :
    ∃ q : G26StaticMicrocellIndex n l c,
      z ∈ (g26StaticMicrocellRecord l c q).carrier l (((n+1:ℝ)+2)*(1+B)/l) := by
  change ¬ (∀ k : Fin n, |z k.castSucc.castSucc-
    sweepLatticeCenter (g26LatticeOrigin n) l i k| < l/2) at hRim
  push Not at hRim
  obtain ⟨k,hk⟩ := hRim
  obtain ⟨s,hs⟩ := g26StaticMicrocellRecord_cut F hl hFoot hz i hBase k (le_antisymm (hBase k) hk)
  refine ⟨(i,k,s),hs,?_⟩
  change z ∈ ball 0 ((((n+1:ℝ)+2)*(1+B)/l)*terminalBlockSide l 0)
  rw [staticBlock_zero, div_mul_cancel₀ _ hl.ne']
  simpa only [Nat.cast_succ,mul_one] using
    closedThinPyramid_subset_ball (Nat.succ_pos n) one_pos hB hRoot

/-- Specialization to the literal G26 array at any cutoff depth. -/
theorem g26StaticMicrocellRecord_actual
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    {B : ℝ} (hB : 0 ≤ B) {z : Ambient (n+1+1)}
    (hz : z ∈ frontier (capVerticalSwap n ⁻¹'
      (g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip).domain))
    (hRoot : z ∈ closedThinPyramid 0 1 B) (i : g26CellIndices n l c)
    (hBase : ∀ k : Fin n, |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k| ≤ l/2)
    (hRim : ¬ dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin n) l i) :
    ∃ q : G26StaticMicrocellIndex n l c,
      z ∈ (g26StaticMicrocellRecord l c q).carrier l (((n+1:ℝ)+2)*(1+B)/l) :=
  g26StaticMicrocellRecord_mem _ hl hB (fun _ _ ↦ rfl) hz hRoot i hBase hRim

/-- The signed physical planes of the witness tent, in witness-local coordinates. -/
def g26StaticWitnessTest (d : ℕ) (a ρ : ℝ) : Option (Fin d × Bool) → TerminalAffineTest (d+1)
  | none => ⟨EuclideanSpace.proj (Fin.last d),0⟩
  | some (i,s) => ⟨EuclideanSpace.proj (Fin.last d) -
      (if s then a else -a) • EuclideanSpace.proj i.castSucc, -(a*ρ)⟩

theorem g26StaticWitness_sign {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    TerminalSignRealization (g26StaticWitnessTest d a ρ) (NormalWitness.fluid a ρ) := by
  have hForm (x : Ambient (d+1)) : x ∈ NormalWitness.fluid a ρ ↔
      0 < (g26StaticWitnessTest d a ρ none).eval x ∨
        ∀ i : Fin d, ∀ s : Bool, 0 < (g26StaticWitnessTest d a ρ (some (i,s))).eval x := by
    let t := x (Fin.last d)
    let N := ‖NormalWitness.baseCoords x‖
    have hNorm : N < ρ+t/a ↔
        ∀ i : Fin d, ∀ s : Bool, 0 < (g26StaticWitnessTest d a ρ (some (i,s))).eval x := by
      have hi (i : Fin d) : |x i.castSucc| < ρ+t/a ↔
          ∀ s : Bool, 0 < (g26StaticWitnessTest d a ρ (some (i,s))).eval x := by
        rw [Bool.forall_bool, abs_lt]
        have h₁ := div_mul_cancel₀ t ha.ne'
        change (-(ρ+t/a) < x i.castSucc ∧ x i.castSucc < ρ+t/a) ↔
          (0 < t- -a*x i.castSucc- -(a*ρ) ∧ 0 < t-a*x i.castSucc- -(a*ρ))
        constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> nlinarith only [h,h',h₁,ha,
          mul_pos ha (sub_pos.mpr h),mul_pos ha (sub_pos.mpr h')]
      constructor
      · intro h i
        apply (hi i).mp
        have hb : |x i.castSucc| ≤ N := by
          simpa only [NormalWitness.baseCoords, Real.norm_eq_abs] using
            norm_le_pi_norm (NormalWitness.baseCoords x) i
        exact hb.trans_lt h
      · intro h
        obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hd
        have hp : 0 < ρ+t/a := (abs_nonneg _).trans_lt ((hi i₀).mpr (h i₀))
        apply (pi_norm_lt_iff hp).mpr
        intro i
        rw [Real.norm_eq_abs]
        change |x i.castSucc| < ρ+t/a
        exact (hi i).mpr (h i)
    rw [← hNorm]
    change -a*max (ρ-N) 0 < t ↔ 0 < t-0 ∨ N < ρ+t/a
    rw [sub_zero]
    by_cases ht : 0 < t
    · simp only [ht,true_or,iff_true]
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_max_right _ _)).trans_lt ht
    · simp only [ht,false_or]
      have h : -a*max (ρ-N) 0 < t ↔ -t/a < max (ρ-N) 0 := by
        rw [div_lt_iff₀ ha]
        constructor <;> intro he <;> linarith [mul_comm a (max (ρ-N) 0)]
      rw [h, lt_max_iff, or_iff_left (div_nonneg (neg_nonneg.mpr (le_of_not_gt ht)) ha.le).not_gt,
        neg_div]
      constructor <;> intro he <;> linarith
  intro x y h
  have hh (j : Option (Fin d × Bool)) :
      0 < (g26StaticWitnessTest d a ρ j).eval x ↔ 0 < (g26StaticWitnessTest d a ρ j).eval y := by
    rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, ← TerminalAffineTest.sign,
      ← TerminalAffineTest.sign, h j]
  rw [hForm x, hForm y]
  exact or_congr (hh none) (forall_congr' fun i ↦ forall_congr' fun s ↦ hh (some (i,s)))

def g26StaticWitnessPose (n : ℕ) (c : ℝ) : Ambient (n+1+1) ≃ᵢ Ambient (n+1+1) :=
  IsometryEquiv.addLeft (resetFrameBasePoint (g26WitnessCenter n c))

abbrev G26StaticWitnessIndex (n : ℕ) (l : ℝ) :=
  TerminalSeamIndex (g26StaticWitnessTest (n+1) (1/2) (l/16))

/-- Only intersections of distinct signed physical planes are recorded. -/
def g26StaticWitnessRecord {n : ℕ} (l c : ℝ) (q : G26StaticWitnessIndex n l) :
    G26StaticNativeRecord (n+1+1) :=
  (⟨terminalSeam _ q,0⟩ : G26StaticNativeRecord (n+1+1)).image (g26StaticWitnessPose n c)

private theorem staticWitness_frontier_value {d : ℕ} {a ρ : ℝ} {z : Ambient (d+1)}
    (h : z ∈ frontier (NormalWitness.fluid a ρ)) :
    NormalWitness.negativeTent a ρ (NormalWitness.baseCoords z) = z (Fin.last d) := by
  have hBase : Continuous (NormalWitness.baseCoords (d := d)) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
  exact frontier_lt_subset_eq ((NormalWitness.negativeTent_continuous a ρ).comp hBase)
    (PiLp.continuous_apply 2 _ (Fin.last d)) h

/-- In the closed physical witness footprint, a signed seam is recorded
inside a pitch-sized ball centered at the actual witness. -/
theorem g26StaticWitnessRecord_mem {n : ℕ} {l c : ℝ} (hl : 0 < l)
    {z : Ambient (n+1+1)} (hFr : z ∈ frontier (NormalWitness.fluid (1/2) (l/16)))
    (hFoot : ‖NormalWitness.baseCoords z‖ ≤ l/16) (q : G26StaticWitnessIndex n l)
    (hq : z ∈ (terminalSeam _ q).points) :
    g26StaticWitnessPose n c z ∈ (g26StaticWitnessRecord l c q).carrier l (n+3) := by
  let ρ := l/16
  have hρ : 0 < ρ := by positivity
  let N := ‖NormalWitness.baseCoords z‖
  have hZ : z (Fin.last (n+1)) = -(1/2)*(ρ-N) := by
    rw [← staticWitness_frontier_value hFr]
    change -(1/2)*max (ρ-N) 0 = _
    rw [max_eq_left (sub_nonneg.mpr hFoot)]
  have hThin : z ∈ closedThinPyramid 0 (2*ρ) (1/2) := by
    intro j
    have hj : |z j.castSucc| ≤ N := by
      simpa only [NormalWitness.baseCoords, Real.norm_eq_abs] using
        norm_le_pi_norm (NormalWitness.baseCoords z) j
    simp only [pyramidWallGap, pyramidHeight,PiLp.zero_apply,sub_zero,hZ]
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hFoot))]
    have hN : N ≤ ρ := hFoot
    change (0 ≤ 2*ρ/2-|z j.castSucc|) ∧ -(-(1/2)*(ρ-N)) ≤ (1/2)*(2*ρ/2-|z j.castSucc|)
    exact ⟨by linarith only [hN,hj],by linarith only [hj]⟩
  have hBall : z ∈ ball (0 : Ambient (n+1+1)) ((n+3:ℝ)*l) := by
    have hh := closedThinPyramid_subset_ball (Nat.succ_pos n) (show 0 < 2*ρ by positivity)
      (show (0:ℝ) ≤ 1/2 by norm_num) hThin
    rw [mem_ball] at hh ⊢
    apply hh.trans_le
    rw [Nat.cast_succ]
    dsimp [ρ]
    nlinarith only [hl, mul_nonneg (show (0:ℝ) ≤ n by positivity) hl.le]
  apply G26StaticNativeRecord.mem_image (⟨terminalSeam _ q,0⟩ : G26StaticNativeRecord (n+1+1))
  refine ⟨hq,?_⟩
  simpa only [staticBlock_zero] using hBall

private theorem g26StaticWitnessPose_coord {n : ℕ} (c : ℝ) (z : Ambient (n+1+1)) :
    (dropLast (g26StaticWitnessPose n c z)) (Fin.last n) =
      (g26WitnessCenter n c) (Fin.last n) + NormalWitness.baseCoords z (Fin.last n) := by
  simp [g26StaticWitnessPose,resetFrameBasePoint,NormalWitness.baseCoords,dropLast,PiLp.add_apply]

private theorem g26StaticWitnessPose_height {n : ℕ} (c : ℝ) (z : Ambient (n+1+1)) :
    (g26StaticWitnessPose n c z) (Fin.last (n+1)) = z (Fin.last (n+1)) := by
  change (resetFrameBasePoint (g26WitnessCenter n c)+z) (Fin.last (n+1)) = _
  simp [resetFrameBasePoint,PiLp.add_apply]

/-- Strictly before the left cap tip the actual witnessed phase agrees
with the translated witness epigraph. -/
theorem g26StaticWitness_actual_mem {n : ℕ} {ι : Type*} {A C l c : ℝ}
    (F : FrozenCapArray n ι A C) (hl : 0 < l) {z : Ambient (n+1+1)}
    (hLeft : (dropLast (g26StaticWitnessPose n c z)) (Fin.last n) < F.lo) :
    g26StaticWitnessPose n c z ∈ F.withG26Witness l c ↔
      z ∈ NormalWitness.fluid (1/2) (l/16) := by
  let e := g26StaticWitnessPose n c
  let D := NormalWitness.fluid (d := n+1) (1/2) (l/16)
  change e z ∈ (capVerticalSwap n ⁻¹' F.domain) ∪ e '' D ↔ z ∈ D
  rw [mem_union,F.phase_flat_left _ hLeft.le,e.injective.mem_set_image]
  apply or_iff_right_of_imp
  intro hu
  change 0 < (g26StaticWitnessPose n c z) (Fin.last (n+1)) at hu
  rw [g26StaticWitnessPose_height] at hu
  exact ((NormalWitness.negativeTent_height_bounds (by norm_num : (0:ℝ) ≤ 1/2)
    (by positivity : 0 ≤ l/16) (NormalWitness.baseCoords z)).2).trans_lt hu

/-- This genuine local equality holds for the actual frontier in the
same strictly separated collar, including the witness footprint rim. -/
theorem g26StaticWitness_actual_frontier {n : ℕ} {ι : Type*} {A C l c : ℝ}
    (F : FrozenCapArray n ι A C) (hl : 0 < l) {z : Ambient (n+1+1)}
    (hLeft : (dropLast (g26StaticWitnessPose n c z)) (Fin.last n) < F.lo) :
    g26StaticWitnessPose n c z ∈ frontier (F.withG26Witness l c) ↔
      z ∈ frontier (NormalWitness.fluid (1/2) (l/16)) := by
  let e := g26StaticWitnessPose n c
  let S := {x | (dropLast (e x)) (Fin.last n) < F.lo}
  let D := NormalWitness.fluid (d := n+1) (1/2) (l/16)
  have hS : IsOpen S := isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last n)).comp
    ((continuous_dropLast (n+1)).comp e.continuous)) continuous_const
  have hEq : (e ⁻¹' F.withG26Witness l c) ∩ S = D ∩ S := by
    ext x
    exact and_congr_left fun hx ↦ g26StaticWitness_actual_mem F hl hx
  have hFr : frontier (e ⁻¹' F.withG26Witness l c) ∩ S = frontier D ∩ S := by
    rw [← frontier_inter_open_inter hS,hEq,frontier_inter_open_inter hS]
  have he : e ⁻¹' frontier (F.withG26Witness l c) = frontier (e ⁻¹' F.withG26Witness l c) :=
    e.toHomeomorph.preimage_frontier _
  change z ∈ e ⁻¹' frontier (F.withG26Witness l c) ↔ z ∈ frontier D
  rw [he]
  exact ⟨fun h ↦ (show z ∈ frontier D ∩ S from hFr ▸ ⟨h,hLeft⟩).1,
    fun h ↦ (show z ∈ frontier (e ⁻¹' F.withG26Witness l c) ∩ S from hFr.symm ▸ ⟨h,hLeft⟩).1⟩

private theorem staticWitness_exterior {d : ℕ} (ρ : ℝ) :
    HasExteriorCorkscrews (NormalWitness.fluid (d := d) (1/2) ρ) := by
  let g (x : Ambient (d+1)) := NormalWitness.negativeTent (1/2) ρ (NormalWitness.baseCoords x)
  have hg (x : Ambient (d+1)) :
      -g x = g26WitnessShear (0 : Ambient d) (1/2) ρ (dropLast x) := by
    simp [g,g26WitnessShear,NormalWitness.negativeTent,dropLast]
    rfl
  have hLip (x y : Ambient (d+1)) : |g x-g y| ≤ (1/2)*dist x y := by
    have h := g26WitnessShear_abs_le (0 : Ambient d) (a := 1/2) (by norm_num) ρ
      (dropLast y) (dropLast x)
    rw [← hg y,← hg x,neg_sub_neg] at h
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dropLast_dist_le x y) (by norm_num))
  refine ⟨1/2,by norm_num,fun z hz ↦ ⟨1,one_pos,fun r hr _ ↦ ?_⟩⟩
  let p := z-r • NormalWitness.verticalUnit d
  have hBase : NormalWitness.baseCoords p = NormalWitness.baseCoords z := by
    funext j
    change (z-r • NormalWitness.verticalUnit d) j.castSucc = z j.castSucc
    simp [PiLp.sub_apply,PiLp.smul_apply,NormalWitness.verticalUnit,EuclideanSpace.single]
  have hH : p (Fin.last d) = z (Fin.last d)-r := by
    simp [p,PiLp.sub_apply,PiLp.smul_apply,NormalWitness.verticalUnit,EuclideanSpace.single]
  refine ⟨p,?_ , fun x hx ↦ ?_⟩
  · have hp : p-z = -(r • NormalWitness.verticalUnit d) := by dsimp [p]; abel
    rw [dist_eq_norm,hp,norm_neg,norm_smul,NormalWitness.norm_verticalUnit,mul_one,
      Real.norm_eq_abs,abs_of_pos hr]
  · have hx' := mem_ball.mp hx
    have hD := PiLp.dist_apply_le x p (Fin.last d)
    rw [Real.dist_eq] at hD
    have hL := hLip p x
    rw [dist_comm] at hL
    have hp : g p = z (Fin.last d) := by
      change NormalWitness.negativeTent (1/2) ρ (NormalWitness.baseCoords p) = _
      rw [hBase,staticWitness_frontier_value hz]
    change ¬ g x < x (Fin.last d)
    have hh := (le_abs_self _).trans hD
    have hgx := (le_abs_self _).trans hL
    linarith only [hh,hgx,hp,hH,hx',hr]

/-- In the actual separated collar each frontier point over the witness
footprint has a signed affine germ or belongs to a recorded true seam. -/
theorem g26StaticWitness_actual_classify {n : ℕ} {ι : Type*} {A C l c : ℝ}
    (F : FrozenCapArray n ι A C) (hl : 0 < l)
    (hSep : g26WitnessCenter n c (Fin.last n) + l/16 < F.lo)
    {z : Ambient (n+1+1)} (hFoot : ‖NormalWitness.baseCoords z‖ ≤ l/16)
    (hz : g26StaticWitnessPose n c z ∈ frontier (F.withG26Witness l c)) :
    (∃ q : G26StaticWitnessIndex n l,
      g26StaticWitnessPose n c z ∈ (g26StaticWitnessRecord l c q).carrier l (n+3)) ∨
    ∃ j : Option (Fin (n+1) × Bool),
      (g26StaticWitnessTest (n+1) (1/2) (l/16) j).linear ≠ 0 ∧
      z ∈ (g26StaticWitnessTest (n+1) (1/2) (l/16) j).wall ∧
      ∃ r : ℝ, 0 < r ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y ∈ ball z r,
        (g26StaticWitnessPose n c y ∈ F.withG26Witness l c ↔
          0 < ε * (g26StaticWitnessTest (n+1) (1/2) (l/16) j).eval y) := by
  let T := g26StaticWitnessTest (n+1) (1/2) (l/16)
  let e := g26StaticWitnessPose n c
  let S := {x | (dropLast (e x)) (Fin.last n) < F.lo}
  let D := NormalWitness.fluid (d := n+1) (1/2) (l/16)
  have hzS : z ∈ S := by
    have hc := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      norm_le_pi_norm (NormalWitness.baseCoords z) (Fin.last n)).trans hFoot)
    change (dropLast (g26StaticWitnessPose n c z)) (Fin.last n) < F.lo
    rw [g26StaticWitnessPose_coord]
    linarith only [hc,hSep]
  have hFr : z ∈ frontier D := (g26StaticWitness_actual_frontier F hl hzS).mp hz
  by_cases h : z ∈ ⋃ q, (terminalSeam T q).points
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact Or.inl ⟨q,g26StaticWitnessRecord_mem hl hFr hFoot q hq⟩
  · have hOpen : IsOpen D := isOpen_lt ((NormalWitness.negativeTent_continuous _ _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)) (PiLp.continuous_apply 2 _ _)
    obtain ⟨j,hj,hWall,r,hr,ε,hε,hGerm⟩ := terminal_local_halfspace
      (g26StaticWitness_sign (Nat.succ_pos n) (by norm_num) (l/16)) hOpen
        (staticWitness_exterior (l/16)) hFr h
    have hS : IsOpen S := isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last n)).comp
      ((continuous_dropLast (n+1)).comp e.continuous)) continuous_const
    obtain ⟨s,hs,hsS⟩ := Metric.isOpen_iff.mp hS z hzS
    refine Or.inr ⟨j,hj,hWall,min r s,lt_min hr hs,ε,hε,fun y hy ↦ ?_⟩
    exact (g26StaticWitness_actual_mem F hl (hsS (ball_subset_ball (min_le_right _ _) hy))).trans
      (hGerm y (ball_subset_ball (min_le_left _ _) hy))

/-- Outside the closed witness footprint, the translated tent adds only
points already in the upper half-space of the sweep. -/
theorem g26StaticWitness_outside_mem {n : ℕ} {ι : Type*} {A C l c : ℝ}
    (F : FrozenCapArray n ι A C) {z : Ambient (n+1+1)}
    (hz : l/16 < ‖NormalWitness.baseCoords ((g26StaticWitnessPose n c).symm z)‖) :
    z ∈ F.withG26Witness l c ↔ z ∈ capVerticalSwap n ⁻¹' F.domain := by
  let e := g26StaticWitnessPose n c
  let D := NormalWitness.fluid (d := n+1) (1/2) (l/16)
  change z ∈ (capVerticalSwap n ⁻¹' F.domain) ∪ e '' D ↔ _
  rw [mem_union]
  apply or_iff_left_of_imp
  intro h
  have he : e (e.symm z) = z := e.apply_symm_apply z
  have hp : e.symm z ∈ D := by rwa [← he,e.injective.mem_set_image] at h
  have ht : 0 < (e.symm z) (Fin.last (n+1)) := by
    change NormalWitness.negativeTent (1/2) (l/16) (NormalWitness.baseCoords (e.symm z)) < _ at hp
    have hgap : l/16 - ‖NormalWitness.baseCoords (e.symm z)‖ ≤ 0 := sub_nonpos.mpr hz.le
    rwa [NormalWitness.negativeTent,max_eq_right hgap,mul_zero] at hp
  apply F.upperHalfSpace_subset_swept
  change 0 < z (Fin.last (n+1))
  rw [← he]
  simpa only [e,g26StaticWitnessPose_height] using ht

/-- Outside the closed witness footprint the actual phase has the same
frontier as the centered sweep on an open neighborhood. -/
theorem g26StaticWitness_outside_frontier {n : ℕ} {ι : Type*} {A C l c : ℝ}
    (F : FrozenCapArray n ι A C) {x : Ambient (n+1+1)}
    (hx : l/16 < ‖NormalWitness.baseCoords ((g26StaticWitnessPose n c).symm x)‖) :
    x ∈ frontier (F.withG26Witness l c) ↔ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain) := by
  let e := g26StaticWitnessPose n c
  let S := {z | l/16 < ‖NormalWitness.baseCoords (e.symm z)‖}
  have hBase : Continuous (NormalWitness.baseCoords (d := n+1)) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
  have hS : IsOpen S := isOpen_lt continuous_const (hBase.comp e.symm.continuous).norm
  have hEq : F.withG26Witness l c ∩ S = (capVerticalSwap n ⁻¹' F.domain) ∩ S := by
    ext z
    exact and_congr_left fun hz ↦ g26StaticWitness_outside_mem F hz
  have hFr : frontier (F.withG26Witness l c) ∩ S = frontier (capVerticalSwap n ⁻¹' F.domain) ∩ S := by
    rw [← frontier_inter_open_inter hS,hEq,frontier_inter_open_inter hS]
  exact ⟨fun h ↦ (show x ∈ frontier (capVerticalSwap n ⁻¹' F.domain) ∩ S from hFr ▸ ⟨h,hx⟩).1,
    fun h ↦ (show x ∈ frontier (F.withG26Witness l c) ∩ S from hFr.symm ▸ ⟨h,hx⟩).1⟩

/-- Old microcell rim recording on the actual witnessed frontier. -/
theorem g26StaticMicrocellRecord_witnessed {n : ℕ} {a C B l c : ℝ}
    (F : FrozenCapArray n (g26CellIndices n l c) a C) (hl : 0 < l) (hB : 0 ≤ B)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell (g26LatticeOrigin n) l j)
    {z : Ambient (n+1+1)} (hz : z ∈ frontier (F.withG26Witness l c))
    (hOutside : l/16 < ‖NormalWitness.baseCoords ((g26StaticWitnessPose n c).symm z)‖)
    (hRoot : z ∈ closedThinPyramid 0 1 B) (i : g26CellIndices n l c)
    (hBase : ∀ k : Fin n, |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i k| ≤ l/2)
    (hRim : ¬ dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin n) l i) :
    ∃ q : G26StaticMicrocellIndex n l c,
      z ∈ (g26StaticMicrocellRecord l c q).carrier l (((n+1:ℝ)+2)*(1+B)/l) :=
  g26StaticMicrocellRecord_mem F hl hB hFoot ((g26StaticWitness_outside_frontier F hOutside).mp hz)
    hRoot i hBase hRim

private theorem staticSwap_base {n : ℕ} (z : Ambient (n+1+1)) (k : Fin n) :
    capVerticalSwap n z k.castSucc.castSucc = z k.castSucc.castSucc := by
  change z (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc k.castSucc.castSucc) = _
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) (fun he ↦
    Fin.castSucc_ne_last k (Fin.castSucc_injective _ he))]

private theorem staticSwap_height {n : ℕ} (z : Ambient (n+1+1)) :
    capVerticalSwap n z (Fin.last n).castSucc = z (Fin.last (n+1)) := by
  change z (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) = _
  rw [Equiv.swap_apply_right]

/-- Away from the two fixed footprints the actual phase is exactly flat
on a neighborhood, including the exterior of the installed lattice. -/
theorem g26StaticOuterFlat_actual {n : ℕ} {a C l c : ℝ}
    (F : FrozenCapArray n (g26CellIndices n l c) a C)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell (g26LatticeOrigin n) l j)
    {x : Ambient (n+1+1)}
    (hOutside : l/16 < ‖NormalWitness.baseCoords ((g26StaticWitnessPose n c).symm x)‖)
    (hCells : ∀ j : g26CellIndices n l c, ¬ ∀ k : Fin n,
      |x k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l j k| ≤ l/2) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r,
      (z ∈ F.withG26Witness l c ↔ 0 < z (Fin.last (n+1))) := by
  let e := g26StaticWitnessPose n c
  let P (j : g26CellIndices n l c) := {z : Ambient (n+1+1) | ∀ k : Fin n,
    |z k.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l j k| ≤ l/2}
  let S := {z | l/16 < ‖NormalWitness.baseCoords (e.symm z)‖} ∩ ⋂ j, (P j)ᶜ
  have hBase : Continuous (NormalWitness.baseCoords (d := n+1)) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
  have hP (j : g26CellIndices n l c) : IsClosed (P j) := by
    simp only [P, ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le
      ((PiLp.continuous_apply 2 _ k.castSucc.castSucc).sub continuous_const).abs continuous_const
  have hS : IsOpen S := (isOpen_lt continuous_const (hBase.comp e.symm.continuous).norm).inter
    (isOpen_iInter_of_finite (fun j ↦ (hP j).isOpen_compl))
  have hx : x ∈ S := ⟨hOutside,mem_iInter.mpr hCells⟩
  obtain ⟨r,hr,hrS⟩ := Metric.isOpen_iff.mp hS x hx
  refine ⟨r,hr,fun z hz ↦ ?_⟩
  have hzS := hrS hz
  rw [g26StaticWitness_outside_mem F hzS.1]
  refine ⟨?_,fun h ↦ F.upperHalfSpace_subset_swept h⟩
  intro h
  have hSwap : capVerticalSwap n z ∈ F.domain := h
  rcases hSwap with hFlat | ⟨hp,j,v,hv,he⟩
  · change 0 < capVerticalSwap n z (Fin.last n).castSucc at hFlat
    rwa [staticSwap_height] at hFlat
  · have hs : dropLast (capVerticalSwap n z) ∈ physicalCapSite F.centers F.prototypes
        (capAmplitude F.lo F.hi F.width) ((capVerticalSwap n z) (Fin.last (n+1))) j :=
      ⟨hp,v,hv,he⟩
    have hQ := F.supported _ _ _ hs
    rw [hFoot] at hQ
    exact (mem_iInter.mp hzS.2 j) (show z ∈ P j from fun k ↦ by
      have hk := hQ k
      change |capVerticalSwap n z k.castSucc.castSucc-
        sweepLatticeCenter (g26LatticeOrigin n) l j k| < l/2 at hk
      rw [staticSwap_base] at hk
      exact hk.le) |>.elim

/-- Carry any centered static record and its actual frontier point to the
literal world cap. No dilation is introduced by the coordinate change. -/
theorem g26StaticRecord_world {d : ℕ} (D : Set (Ambient (d+1))) (B : ℝ)
    (R : G26StaticNativeRecord (d+1)) {l C : ℝ} {z : Ambient (d+1)}
    (hz : z ∈ frontier (upperHalfSpace d ∪ g26CenteredCap D B)) (hR : z ∈ R.carrier l C) :
    let e := IsometryEquiv.addLeft (attenuationUnitCenter d)
    e z ∈ frontier (upperHalfSpace d ∪ g26WorldCap D B) ∧ e z ∈ (R.image e).carrier l C := by
  intro e
  refine ⟨?_, R.mem_image e hR⟩
  rw [← g26WorldCap_phase_eq D B]
  change e.toHomeomorph z ∈ frontier (e.toHomeomorph '' _)
  rw [← e.toHomeomorph.image_frontier]
  exact mem_image_of_mem e.toHomeomorph hz

abbrev G26StaticNativeIndex (n : ℕ) (l c : ℝ) :=
  (Fin (n+1) × Bool) ⊕ G26StaticMicrocellIndex n l c ⊕ G26StaticWitnessIndex n l

/-- Common finite indexing of all static records. The index and its
physical cuts do not include the old cutoff. -/
def g26StaticCenteredRecord (n : ℕ) (l c : ℝ) :
    G26StaticNativeIndex n l c → G26StaticNativeRecord (n+1+1) :=
  Sum.elim (g26StaticRootRecord 0) (Sum.elim (g26StaticMicrocellRecord l c) (g26StaticWitnessRecord l c))

def g26StaticWorldRecord (n : ℕ) (l c : ℝ) (q : G26StaticNativeIndex n l c) :
    G26StaticNativeRecord (n+1+1) :=
  (g26StaticCenteredRecord n l c q).image (IsometryEquiv.addLeft (attenuationUnitCenter (n+1)))

theorem g26StaticNativeIndex_finite (n : ℕ) (l c : ℝ) : Finite (G26StaticNativeIndex n l c) :=
  inferInstance

end

end ABG5

#print axioms ABG5.g26StaticRootRecord_mem
#print axioms ABG5.g26StaticRootRecord_near
#print axioms ABG5.g26StaticMicrocellRecord_actual
#print axioms ABG5.g26StaticMicrocellRecord_witnessed
#print axioms ABG5.g26StaticWitness_actual_classify
#print axioms ABG5.g26StaticOuterFlat_actual
#print axioms ABG5.g26StaticRecord_world
#print axioms ABG5.g26StaticNativeIndex_finite
