module

public import ABG5.ReturnPowerComparison
public import ABG5.CubeLists
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ}

/-- Distance from the base coordinate to the nearer of its two cube walls.
The cube has center `o` and side length `ell`. -/
def pyramidWallGap (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (x : Ambient (n+1)) : ℝ :=
  ell / 2 - |x i.castSucc - o i.castSucc|

/-- Normal height relative to the flat base of a cube. -/
def pyramidHeight (o x : Ambient (n+1)) : ℝ := |x (Fin.last n) - o (Fin.last n)|

/-- The literal open double pyramid over the cube. For a nonempty set of
base coordinates these strict facet inequalities also put the base point in
the open cube. The unit cube has `ell = 1`. -/
def rootDoublePyramid (o : Ambient (n+1)) (ell b : ℝ) : Set (Ambient (n+1)) :=
  {x | ∀ i : Fin n, pyramidHeight o x < b * pyramidWallGap o ell i x}

/-- The closed thinner pyramid, including all its base-edge points. -/
def closedThinPyramid (o : Ambient (n+1)) (ell b' : ℝ) : Set (Ambient (n+1)) :=
  {x | ∀ i : Fin n, 0 ≤ pyramidWallGap o ell i x ∧
    pyramidHeight o x ≤ b' * pyramidWallGap o ell i x}

/-- The physical root is the frontier in the open double pyramid. -/
def doublePyramidRoot (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b : ℝ) :
    Set (Ambient (n+1)) := frontier D ∩ rootDoublePyramid o ell b

/-- The thin part of the frontier with at least `δ` base clearance. -/
def retainedWallPatch (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b' δ : ℝ) :
    Set (Ambient (n+1)) :=
  frontier D ∩ closedThinPyramid o ell b' ∩ {x | ∀ i : Fin n, δ ≤ pyramidWallGap o ell i x}

private theorem continuous_wallGap (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) :
    Continuous (pyramidWallGap o ell i) :=
  continuous_const.sub (((PiLp.continuous_apply 2 _ i.castSucc).sub continuous_const).abs)

private theorem continuous_pyramidHeight (o : Ambient (n+1)) : Continuous (pyramidHeight o) :=
  ((PiLp.continuous_apply 2 _ (Fin.last n)).sub continuous_const).abs

theorem isOpen_rootDoublePyramid (o : Ambient (n+1)) (ell b : ℝ) :
    IsOpen (rootDoublePyramid o ell b) := by
  rw [show rootDoublePyramid o ell b = ⋂ i : Fin n,
    {x | pyramidHeight o x < b * pyramidWallGap o ell i x} by ext x; simp [rootDoublePyramid]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_pyramidHeight o)
    (continuous_const.mul (continuous_wallGap o ell i))

theorem isClosed_closedThinPyramid (o : Ambient (n+1)) (ell b' : ℝ) :
    IsClosed (closedThinPyramid o ell b') := by
  rw [show closedThinPyramid o ell b' = ⋂ i : Fin n,
    {x | 0 ≤ pyramidWallGap o ell i x} ∩ {x | pyramidHeight o x ≤ b' * pyramidWallGap o ell i x} by
      ext x; simp [closedThinPyramid]]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_wallGap o ell i)).inter
    (isClosed_le (continuous_pyramidHeight o) (continuous_const.mul (continuous_wallGap o ell i)))

theorem measurableSet_doublePyramidRoot (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    (ell b : ℝ) : MeasurableSet (doublePyramidRoot D o ell b) :=
  isClosed_frontier.measurableSet.inter (isOpen_rootDoublePyramid o ell b).measurableSet

/-- Local agreement of the actual domains inside the open pyramid gives the
same physical root aperture for both frontiers. -/
theorem doublePyramidRoot_eq_of_agree {D U : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b : ℝ} (h : D ∩ rootDoublePyramid o ell b = U ∩ rootDoublePyramid o ell b) :
    doublePyramidRoot D o ell b = doublePyramidRoot U o ell b := by
  have ho := isOpen_rootDoublePyramid o ell b
  calc
    frontier D ∩ rootDoublePyramid o ell b =
        frontier (D ∩ rootDoublePyramid o ell b) ∩ rootDoublePyramid o ell b :=
      (frontier_inter_open_inter ho).symm
    _ = frontier U ∩ rootDoublePyramid o ell b := by rw [h, frontier_inter_open_inter ho]

/-- A point in the thin aperture with base clearance `δ` has an explicit
ambient ball inside the full pyramid. The factor uses the facet slope and
is uniform in the side length, the center and the dimension. -/
theorem ball_subset_rootDoublePyramid_of_clearance {o x : Ambient (n+1)} {ell b b' δ : ℝ}
    (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, δ ≤ pyramidWallGap o ell i x) :
    ball x ((b-b')/(1+b)*δ) ⊆ rootDoublePyramid o ell b := by
  have hb : 0 < b := hb'.trans_lt hbb
  have h1b : 0 < 1+b := by positivity
  intro y hy i
  have hd : (1+b) * dist y x < (b-b') * δ := by
    have he : (1+b) * ((b-b')/(1+b)*δ) = (b-b') * δ := by
      rw [← mul_assoc, mul_div_cancel₀ _ h1b.ne']
    exact (mul_lt_mul_of_pos_left hy h1b).trans_eq he
  have hdist (j : Fin (n+1)) : |y j - x j| ≤ dist y x := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le y x j
  have hg : pyramidWallGap o ell i x - dist y x ≤ pyramidWallGap o ell i y := by
    have hh := abs_sub_abs_le_abs_sub (y i.castSucc - o i.castSucc) (x i.castSucc - o i.castSucc)
    have he : (y i.castSucc - o i.castSucc) - (x i.castSucc - o i.castSucc) =
        y i.castSucc - x i.castSucc := by ring
    rw [he] at hh
    dsimp [pyramidWallGap]
    linarith [hh, hdist i.castSucc]
  have ht : pyramidHeight o y ≤ pyramidHeight o x + dist y x := by
    have hh := abs_sub_abs_le_abs_sub (y (Fin.last n) - o (Fin.last n)) (x (Fin.last n) - o (Fin.last n))
    have he : (y (Fin.last n) - o (Fin.last n)) - (x (Fin.last n) - o (Fin.last n)) =
        y (Fin.last n) - x (Fin.last n) := by ring
    rw [he] at hh
    dsimp [pyramidHeight]
    linarith [hh, hdist (Fin.last n)]
  have hgap' := mul_le_mul_of_nonneg_left (hgap i) (sub_nonneg.mpr hbb.le)
  have hg' := mul_le_mul_of_nonneg_left hg hb.le
  exact lt_of_le_of_lt ht (by linarith only [hd, hgap', hg', (hthin i).2])

/-- Every retained point is in the open root and satisfies the advertised wall
clearance. Conversely, for a thinner root, all such root points are retained. -/
theorem retainedWallPatch_eq_of_thin {D : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b b' δ : ℝ} (hb' : 0 ≤ b') (hbb : b' < b) (hδ : 0 < δ)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b') :
    retainedWallPatch D o ell b' δ = doublePyramidRoot D o ell b ∩
      {x | ∀ i, δ ≤ pyramidWallGap o ell i x} := by
  have hr : 0 < (b-b')/(1+b)*δ := by positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  ext x
  constructor
  · rintro ⟨⟨hD, ht⟩, hgap⟩
    exact ⟨⟨hD, ball_subset_rootDoublePyramid_of_clearance hb' hbb ht hgap (mem_ball_self hr)⟩, hgap⟩
  · rintro ⟨hx, hg⟩
    exact ⟨⟨hx.1, hthin hx⟩, hg⟩

private theorem ambient_norm_lt_of_coordinate_bound {d : ℕ} {t : ℝ} (ht : 0 < t) {x : Ambient d}
    (h : ∀ i, |x i| ≤ t) : ‖x‖ < (d+1 : ℝ)*t := by
  have hSq : ‖x‖^2 ≤ (d : ℝ)*t^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, t^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = _ := by simp
  have hStrict : (d : ℝ)*t^2 < ((d+1 : ℝ)*t)^2 := by
    have hd : (d : ℝ) < (d+1 : ℝ)^2 := by nlinarith [sq_nonneg (d : ℝ)]
    simpa only [mul_pow] using (mul_lt_mul_of_pos_right hd (sq_pos_of_pos ht))
  nlinarith [norm_nonneg x, mul_pos (show 0 < (d+1 : ℝ) by positivity) ht]

/-- An explicit enclosing ball for the thinner cube aperture. -/
theorem closedThinPyramid_subset_ball (hn : 0 < n) {o : Ambient (n+1)} {ell b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') :
    closedThinPyramid o ell b' ⊆ ball o ((n+2 : ℝ) * ((1+b')*ell)) := by
  intro x hx
  change dist x o < _
  rw [dist_eq_norm]
  have hell' : 0 < (1+b')*ell := by positivity
  have hcoord (j : Fin (n+1)) : |(x-o) j| ≤ (1+b')*ell := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have he := (hx ⟨0, hn⟩).2
      have hg : pyramidWallGap o ell ⟨0, hn⟩ x ≤ ell/2 := sub_le_self _ (abs_nonneg _)
      have ht := he.trans (mul_le_mul_of_nonneg_left hg hb')
      have hmul := mul_nonneg hb' hell.le
      simp only [pyramidHeight, PiLp.sub_apply] at ht ⊢
      nlinarith
    · have hg := (hx i).1
      simp only [pyramidWallGap, PiLp.sub_apply] at hg ⊢
      nlinarith [mul_nonneg hb' hell.le]
  have hcast : ((n+1 : ℕ) : ℝ)+1 = (n : ℝ)+2 := by push_cast; ring
  have hnorm := ambient_norm_lt_of_coordinate_bound hell' hcoord
  rw [hcast] at hnorm
  exact hnorm

/-- The retained set is compact even though the root aperture is open. -/
theorem isCompact_retainedWallPatch (hn : 0 < n) (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    {ell b' : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b') (δ : ℝ) :
    IsCompact (retainedWallPatch D o ell b' δ) := by
  have hclear : IsClosed {x | ∀ i, δ ≤ pyramidWallGap o ell i x} := by
    rw [show {x | ∀ i, δ ≤ pyramidWallGap o ell i x} = ⋂ i, {x | δ ≤ pyramidWallGap o ell i x} by
      ext x; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_wallGap o ell i)
  exact (isCompact_closedBall o ((n+2 : ℝ)*((1+b')*ell))).of_isClosed_subset
    ((isClosed_frontier.inter (isClosed_closedThinPyramid o ell b')).inter hclear)
    (fun _ hx => mem_closedBall.mpr (closedThinPyramid_subset_ball hn hell hb' hx.1.2).le)
/-- Translation and dilation from the unit cube to the physical cube. -/
def pyramidRescale (o : Ambient (n+1)) (ell : ℝ) (x : Ambient (n+1)) : Ambient (n+1) := o + ell • x

theorem pyramidWallGap_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 ≤ ell) (i : Fin n) :
    pyramidWallGap o ell i (pyramidRescale o ell x) = ell * pyramidWallGap 0 1 i x := by
  have he : pyramidRescale o ell x i.castSucc - o i.castSucc = ell * x i.castSucc := by
    simp [pyramidRescale, PiLp.add_apply, PiLp.smul_apply]
  simp only [pyramidWallGap, he, abs_mul, abs_of_nonneg hell, PiLp.zero_apply, sub_zero]
  ring

theorem pyramidHeight_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 ≤ ell) :
    pyramidHeight o (pyramidRescale o ell x) = ell * pyramidHeight 0 x := by
  have he : pyramidRescale o ell x (Fin.last n) - o (Fin.last n) = ell * x (Fin.last n) := by
    simp [pyramidRescale, PiLp.add_apply, PiLp.smul_apply]
  simp only [pyramidHeight, he, abs_mul, abs_of_nonneg hell, PiLp.zero_apply, sub_zero]

/-- Normalizing a physical cube preserves the literal double-pyramid test. -/
theorem mem_rootDoublePyramid_rescale (o x : Ambient (n+1)) {ell : ℝ} (hell : 0 < ell) (b : ℝ) :
    pyramidRescale o ell x ∈ rootDoublePyramid o ell b ↔ x ∈ rootDoublePyramid 0 1 b := by
  change (∀ i, pyramidHeight o (pyramidRescale o ell x) < b*pyramidWallGap o ell i (pyramidRescale o ell x)) ↔ _
  simp only [pyramidHeight_rescale o x hell.le, pyramidWallGap_rescale o x hell.le, mul_left_comm b ell,
    rootDoublePyramid, mem_ofPred_eq]
  exact ⟨fun h i => lt_of_mul_lt_mul_left (h i) hell.le,
    fun h i => mul_lt_mul_of_pos_left (h i) hell⟩

/-- At relative wall clearance `δ`, the physical complement is at least
`ell · δ · (b-b′)/(1+b)` from the point. This is the per-cell margin used
by the address ball trap. -/
theorem relative_distance_le_of_outside_rootDoublePyramid
    {o x y : Ambient (n+1)} {ell b b' δ : ℝ}
    (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, ell*δ ≤ pyramidWallGap o ell i x)
    (hy : y ∉ rootDoublePyramid o ell b) : ((b-b')/(1+b))*(ell*δ) ≤ dist y x := by
  apply le_of_not_gt
  exact fun h => hy (ball_subset_rootDoublePyramid_of_clearance hb' hbb hthin hgap h)

section WallEdges

/-- The linear direction of the affine edge where one base wall meets the
plane of the cube. -/
def pyramidWallDirection (i : Fin n) : Submodule ℝ (Ambient (n+1)) :=
  (EuclideanSpace.proj i.castSucc).ker ⊓ (EuclideanSpace.proj (Fin.last n)).ker

/-- A point on either affine wall edge, with the other coordinates copied
from the center. -/
def pyramidWallOrigin (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) : Ambient (n+1) :=
  o + EuclideanSpace.single i.castSucc (if upper then ell/2 else -(ell/2))

/-- The affine extension of the edge in the base plane. -/
def pyramidWallEdge (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) : Set (Ambient (n+1)) :=
  {y | y-pyramidWallOrigin o ell i upper ∈ pyramidWallDirection i}

private theorem base_coord_ne_last (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at he
  exact (Nat.ne_of_lt i.isLt) he

/-- The two perpendicular coordinate directions give the required
codimension of every affine wall edge. -/
theorem pyramidWallDirection_codim (i : Fin n) :
    2 ≤ Module.finrank ℝ (pyramidWallDirection i)ᗮ := by
  let I : Fin 2 → Fin (n+1) := ![i.castSucc, Fin.last n]
  have hI : Function.Injective I := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [I, base_coord_ne_last i, (base_coord_ne_last i).symm]
  let K := pyramidWallDirection i
  have hv (j : Fin 2) : EuclideanSpace.single (I j) (1 : ℝ) ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro x hx
    have hx' : x i.castSucc = 0 ∧ x (Fin.last n) = 0 := hx
    fin_cases j <;> simp [I, EuclideanSpace.inner_single_right, hx'.1, hx'.2]
  let v (j : Fin 2) : Kᗮ := ⟨EuclideanSpace.single (I j) (1 : ℝ), hv j⟩
  have hE : LinearIndependent ℝ (fun j : Fin (n+1) => EuclideanSpace.single j (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single.linearIndependent
  have hvE : LinearIndependent ℝ ((Kᗮ).subtype ∘ v) := hE.comp I hI
  have hvK := LinearIndependent.of_comp (Kᗮ).subtype hvE
  simpa only [Fintype.card_fin] using hvK.fintype_card_le_finrank

/-- The affine edge is exactly the intersection of a literal vertical wall
plane with the flat base plane. -/
theorem mem_pyramidWallEdge_iff (o : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool)
    (y : Ambient (n+1)) : y ∈ pyramidWallEdge o ell i upper ↔
    y i.castSucc = o i.castSucc + (if upper then ell/2 else -(ell/2)) ∧
    y (Fin.last n) = o (Fin.last n) := by
  change ((y-pyramidWallOrigin o ell i upper) i.castSucc = 0 ∧
    (y-pyramidWallOrigin o ell i upper) (Fin.last n) = 0) ↔ _
  simp [pyramidWallOrigin, PiLp.sub_apply, PiLp.add_apply, EuclideanSpace.single,
    (base_coord_ne_last i).symm, sub_eq_zero]

theorem infDist_pyramidWallEdge_le (o x : Ambient (n+1)) (ell : ℝ) (i : Fin n) (upper : Bool) :
    infDist x (pyramidWallEdge o ell i upper) ≤
      |x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))| + pyramidHeight o x := by
  let a := x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))
  let t := x (Fin.last n) - o (Fin.last n)
  let y := x - (EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last n) t)
  have hy : y ∈ pyramidWallEdge o ell i upper := by
    rw [mem_pyramidWallEdge_iff]
    constructor <;> simp [y, a, t, PiLp.sub_apply, PiLp.add_apply, EuclideanSpace.single,
      base_coord_ne_last i, (base_coord_ne_last i).symm]
  calc
    infDist x (pyramidWallEdge o ell i upper) ≤ dist x y := infDist_le_dist_of_mem hy
    _ = ‖EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last n) t‖ := by
      rw [dist_eq_norm, show x-y = EuclideanSpace.single i.castSucc a +
        EuclideanSpace.single (Fin.last n) t by simp [y]]
    _ ≤ _ := by
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, a, t, pyramidHeight] using
        norm_add_le (EuclideanSpace.single i.castSucc a) (EuclideanSpace.single (Fin.last n) t)

/-- A base strip of width `δ` in the thin aperture is inside one of the
literal affine wall-edge tubes, with width multiplied by `1+b'`. -/
theorem thin_pyramid_wall_tube {o x : Ambient (n+1)} {ell b' δ : ℝ}
    (hb' : 0 ≤ b') (hthin : x ∈ closedThinPyramid o ell b') (i : Fin n)
    (hgap : pyramidWallGap o ell i x < δ) :
    ∃ upper : Bool, x ∈ entryTube (pyramidWallEdge o ell i upper) ((1+b')*δ) := by
  let v := x i.castSucc - o i.castSucc
  let upper := decide (0 ≤ v)
  have hwall : |x i.castSucc - (o i.castSucc + (if upper then ell/2 else -(ell/2)))| =
      pyramidWallGap o ell i x := by
    by_cases hv : 0 ≤ v
    · have he : x i.castSucc - (o i.castSucc + ell/2) = v - ell/2 := by dsimp [v]; ring
      have hbase : v ≤ ell/2 := by
        have hh := (hthin i).1
        change 0 ≤ ell/2 - |v| at hh
        rwa [abs_of_nonneg hv, sub_nonneg] at hh
      simp only [upper, decide_eq_true hv, ite_true, he, abs_of_nonpos (sub_nonpos.mpr hbase)]
      change -(v-ell/2) = ell/2 - |v|
      rw [abs_of_nonneg hv]
      ring
    · have hv' : v ≤ 0 := (lt_of_not_ge hv).le
      have he : x i.castSucc - (o i.castSucc + -(ell/2)) = v + ell/2 := by dsimp [v]; ring
      have hbase : 0 ≤ v + ell/2 := by
        have hh := (hthin i).1
        change 0 ≤ ell/2 - |v| at hh
        rw [abs_of_nonpos hv'] at hh
        linarith
      simp only [upper, decide_eq_false hv, Bool.false_eq_true, ite_false, he, abs_of_nonneg hbase]
      change v + ell/2 = ell/2 - |v|
      rw [abs_of_nonpos hv']
      ring
  refine ⟨upper, ?_⟩
  change infDist x (pyramidWallEdge o ell i upper) < (1+b')*δ
  have hdist := infDist_pyramidWallEdge_le o x ell i upper
  rw [hwall] at hdist
  have hh := (hthin i).2
  have hlt := mul_lt_mul_of_pos_left hgap (show 0 < 1+b' by positivity)
  linarith only [hdist, hh, hlt]

end WallEdges
section CountedCover

/-- A bounded Euclidean patch has a finite cover by balls centered in the
patch, with a uniform polynomial bound on their number. The centers are
chosen one per occupied half-open Euclidean grid cell. -/
theorem exists_counted_ball_cover {d : ℕ} {o : Ambient d} {K : Set (Ambient d)} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hK : K ⊆ closedBall o R) :
    ∃ T : Finset (Ambient d), (∀ y ∈ T, y ∈ K) ∧ K ⊆ ⋃ y ∈ T, ball y r ∧
      (T.card : ℝ) ≤ (2*R/(r/(d+1 : ℝ))+2)^d := by
  classical
  let s := r/(d+1 : ℝ)
  have hs : 0 < s := div_pos hr (by positivity)
  let a : ℤ := ⌊-R/s⌋
  let b : ℤ := ⌊R/s⌋
  let J := Finset.Icc a b
  let F := Fintype.piFinset (fun _ : Fin d => J)
  let code (x : Ambient d) : Grid d := cell s (x-o).ofLp
  let Occ := F.filter (fun z => ∃ x ∈ K, code x = z)
  let center (z : Occ) : Ambient d := (Finset.mem_filter.mp z.property).2.choose
  let T := Occ.attach.image center
  have hcenter (z : Occ) : center z ∈ K ∧ code (center z) = z.val :=
    (Finset.mem_filter.mp z.property).2.choose_spec
  have hF {x : Ambient d} (hx : x ∈ K) : code x ∈ F := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hn : ‖x-o‖ ≤ R := by rw [← dist_eq_norm]; exact hK hx
    have hb : |(x-o) i| ≤ R :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-o) i : |(x-o) i| ≤ ‖x-o‖).trans hn
    have h2 := abs_le.mp hb
    exact Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h2.1 hs.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h2.2 hs.le)⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hcenter z).1
  · intro x hx
    let z : Occ := ⟨code x, Finset.mem_filter.mpr ⟨hF hx, x, hx, rfl⟩⟩
    have hdist := cube_diameter hs (x-o) (center z-o) (hcenter z).2.symm
    rw [dist_sub_right] at hdist
    have hScale : (d+1 : ℝ)*s = r := by dsimp [s]; rw [mul_div_cancel₀ _ (by positivity)]
    rw [hScale] at hdist
    exact mem_iUnion₂.mpr ⟨center z, Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩, hdist⟩
  · have hcard : (J.card : ℝ) ≤ 2*R/s+2 := by
      have hab : a ≤ b := Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hs.le)
      have hn : 0 ≤ b+1-a := by omega
      have hcast : (J.card : ℝ) = (b : ℝ)+1-(a : ℝ) := by
        change ((Finset.Icc a b).card : ℝ) = _
        rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_sub, Int.cast_add, Int.cast_one]
      rw [hcast]
      have hapos : -R/s < (a : ℝ)+1 := Int.lt_floor_add_one _
      have hbneg : (b : ℝ) ≤ R/s := Int.floor_le _
      have hmul : 2*R/s = R/s-(-R/s) := by ring
      linarith only [hapos, hbneg, hmul]
    have hattach : Occ.attach.card ≤ F.card := by
      rw [Finset.card_attach]
      exact Finset.card_filter_le _ _
    have hTF : T.card ≤ F.card := Finset.card_image_le.trans hattach
    calc
      _ ≤ (F.card : ℝ) := by exact_mod_cast hTF
      _ = (J.card : ℝ)^d := by simp [F]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _

/-- Radius of each local window. Its fixed `Λ`-enlargement fits in the
literal open pyramid for all centers of wall clearance at least `δ`. -/
def rootWallWindowRadius (b b' Λ δ : ℝ) : ℝ := ((b-b')/(1+b))*δ/(Λ+1)

/-- A counted cover of the actual retained frontier by the inner balls of
local return windows. Their fixed enlargements lie in the common open patch. -/
theorem exists_counted_retained_wall_cover (hn : 0 < n) (D : Set (Ambient (n+1)))
    (o : Ambient (n+1)) {ell b b' Λ δ : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b')
    (hbb : b' < b) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    let K := retainedWallPatch D o ell b' δ
    let r := rootWallWindowRadius b b' Λ δ
    let R := (n+2 : ℝ)*((1+b')*ell)
    ∃ T : Finset (Ambient (n+1)), (∀ y ∈ T, y ∈ K) ∧ K ⊆ ⋃ y ∈ T, ball y (r/2) ∧
      (∀ y ∈ T, ball y (Λ*r) ⊆ rootDoublePyramid o ell b) ∧
      (T.card : ℝ) ≤ (2*R/((r/2)/((n+1 : ℕ)+1 : ℝ))+2)^(n+1) := by
  intro K r R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r, rootWallWindowRadius]; positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  have hK : K ⊆ closedBall o R := fun _ hx =>
    mem_closedBall.mpr (closedThinPyramid_subset_ball hn hell hb' hx.1.2).le
  obtain ⟨T, hT, hcov, hc⟩ := exists_counted_ball_cover hR.le (half_pos hr) hK
  refine ⟨T, hT, hcov, ?_, hc⟩
  intro y hy
  refine (ball_subset_ball ?_).trans
    (ball_subset_rootDoublePyramid_of_clearance hb' hbb (hT y hy).1.2 (hT y hy).2)
  have hq : 0 < ((b-b')/(1+b))*δ := by positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  dsimp [r, rootWallWindowRadius]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < Λ+1)]
  nlinarith

end CountedCover
section WallMass

/-- Points whose base coordinate is within `δ` of one of the cube walls. -/
def pyramidWallStrip (o : Ambient (n+1)) (ell δ : ℝ) : Set (Ambient (n+1)) :=
  {x | ∃ i, pyramidWallGap o ell i x < δ}

/-- Outside-root points are included in the bad set, since they have zero
mass in the normalized root law. -/
def doublePyramidBadWall (D : Set (Ambient (n+1))) (o : Ambient (n+1)) (ell b δ : ℝ) :
    Set (Ambient (n+1)) := (doublePyramidRoot D o ell b)ᶜ ∪ pyramidWallStrip o ell δ

theorem measurableSet_pyramidWallStrip (o : Ambient (n+1)) (ell δ : ℝ) :
    MeasurableSet (pyramidWallStrip o ell δ) := by
  rw [show pyramidWallStrip o ell δ = ⋃ i, {x | pyramidWallGap o ell i x < δ} by
    ext x; simp [pyramidWallStrip]]
  exact MeasurableSet.iUnion fun i => measurableSet_lt (continuous_wallGap o ell i).measurable measurable_const

theorem measurableSet_doublePyramidBadWall (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    (ell b δ : ℝ) : MeasurableSet (doublePyramidBadWall D o ell b δ) :=
  (measurableSet_doublePyramidRoot D o ell b).compl.union (measurableSet_pyramidWallStrip o ell δ)

theorem compl_badWall_eq_retainedWallPatch {D : Set (Ambient (n+1))} {o : Ambient (n+1)}
    {ell b b' δ : ℝ} (hb' : 0 ≤ b') (hbb : b' < b) (hδ : 0 < δ)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b') :
    (doublePyramidBadWall D o ell b δ)ᶜ = retainedWallPatch D o ell b' δ := by
  rw [retainedWallPatch_eq_of_thin hb' hbb hδ hthin]
  ext x
  simp [doublePyramidBadWall, pyramidWallStrip]

/-- A central frontier ball gives a lower bound on the root mass, and the
literal thin aperture gives an enclosing-ball upper bound. -/
theorem doublePyramidRoot_mass_bracket {D : Set (Ambient (n+1))} {μ : Measure (Ambient (n+1))}
    (hn : 0 < n) (hsupp : μ (frontier D)ᶜ = 0) {o x : Ambient (n+1)} {ell b b' δ : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b')
    (hx : x ∈ closedThinPyramid o ell b') (hgap : ∀ i, δ ≤ pyramidWallGap o ell i x) :
    μ (ball x ((b-b')/(1+b)*δ)) ≤ μ (doublePyramidRoot D o ell b) ∧
      μ (doublePyramidRoot D o ell b) ≤ μ (ball o ((n+2 : ℝ)*((1+b')*ell))) := by
  let U := ball x ((b-b')/(1+b)*δ)
  have hae : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr hsupp
  have he : U =ᵐ[μ] U ∩ frontier D := hae.mono fun y hy => ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
  refine ⟨?_, measure_mono (hthin.trans (closedThinPyramid_subset_ball hn hell hb'))⟩
  calc
    μ U = μ (U ∩ frontier D) := measure_congr he
    _ ≤ μ (doublePyramidRoot D o ell b) := measure_mono fun y hy =>
      ⟨hy.2, ball_subset_rootDoublePyramid_of_clearance hb' hbb hx hgap hy.1⟩

private theorem normalizeOn_real_eq_div {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F E : Set X) (hE : MeasurableSet E) :
    (normalizeOn μ F).real E = μ.real (E ∩ F) / μ.real F := by
  rw [normalizeOn, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    measureReal_restrict_apply hE, inv_mul_eq_div]
  rfl

/-- The wall strip of a normalized root law is power-small. The constants
`C,γ` from the affine edge estimate are uniform in the center and side of
the cube. The enclosing-ball / root-mass ratio is explicit. -/
theorem normalized_doublePyramid_wall_strip_decay {D : Set (Ambient (n+1))}
    {μ : Measure (Ambient (n+1))} (hn : 0 < n)
    (hfin : ∀ x r, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B)
    (hcork : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y,
      ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4))
    (hdoub : ∀ p ∈ frontier D, ∀ r > 0, μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (o : Ambient (n+1)) {ell b b' : ℝ},
      0 < ell → 0 ≤ b' → doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b' →
      0 < μ (doublePyramidRoot D o ell b) → ∀ {δ : ℝ}, 0 < δ →
      (1+b') * δ < (n+2 : ℝ)*((1+b')*ell) →
      let R := (n+2 : ℝ)*((1+b')*ell)
      (normalizeOn μ (doublePyramidRoot D o ell b)).real (doublePyramidBadWall D o ell b δ) ≤
        (2*(n : ℝ)) * C * (((1+b') / R) ^ γ) *
          (μ.real (ball o (2*R)) / μ.real (doublePyramidRoot D o ell b)) * δ ^ γ := by
  obtain ⟨C, γ, hC, hγ, htube⟩ := affine_edge_tube_decay hfin hsupp ha ha₁ hB hcork hdoub
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro o ell b b' hell hb' hthin hpos δ hδ hδR R
  let F := doublePyramidRoot D o ell b
  let Bad := doublePyramidBadWall D o ell b δ
  let d := (1+b')*δ
  let u := d/R
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : 0 < u := div_pos (mul_pos (by positivity) hδ) hR
  have hU1 : u < 1 := (div_lt_one hR).mpr hδR
  have huR : u*R = d := div_mul_cancel₀ d hR.ne'
  have hF : F ⊆ ball o R := hthin.trans (closedThinPyramid_subset_ball hn hell hb')
  have hFfin : μ F ≠ ∞ := measure_ne_top_of_subset hF (hfin o R)
  have hRootPos : 0 < μ.real F := ENNReal.toReal_pos hpos.ne' hFfin
  let U (j : Fin n × Bool) := entryTube (pyramidWallEdge o ell j.1 j.2) d ∩ ball o R
  have hsub : Bad ∩ F ⊆ ⋃ j, U j := by
    intro x hx
    have hxWall : x ∈ pyramidWallStrip o ell δ := hx.1.resolve_left (not_not.mpr hx.2)
    obtain ⟨i, hi⟩ := hxWall
    obtain ⟨s, hs⟩ := thin_pyramid_wall_tube hb' (hthin hx.2) i hi
    exact mem_iUnion.mpr ⟨(i,s), hs, hF hx.2⟩
  have hBall : (⋃ j, U j) ⊆ ball o R := iUnion_subset fun _ => inter_subset_right
  have hPiece (j : Fin n × Bool) : μ.real (U j) ≤ C * u^γ * μ.real (ball o (2*R)) := by
    simpa only [U, pyramidWallEdge, huR] using htube _ (pyramidWallDirection_codim j.1)
      (pyramidWallOrigin o ell j.1 j.2) o R hR u hU hU1
  have hcount : μ.real (Bad ∩ F) ≤ (2*(n : ℝ)) * (C * u^γ * μ.real (ball o (2*R))) := by
    calc
      _ ≤ μ.real (⋃ j, U j) := measureReal_mono hsub (measure_ne_top_of_subset hBall (hfin o R))
      _ ≤ ∑ j : Fin n × Bool, μ.real (U j) := measureReal_iUnion_fintype_le U
      _ ≤ ∑ _j : Fin n × Bool, C * u^γ * μ.real (ball o (2*R)) := Finset.sum_le_sum fun j _ => hPiece j
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, mul_comm (n : ℝ) 2]
  rw [normalizeOn_real_eq_div μ F Bad (measurableSet_doublePyramidBadWall D o ell b δ)]
  refine (div_le_div_of_nonneg_right hcount hRootPos.le).trans_eq ?_
  have hufact : u = ((1+b') / R) * δ := by dsimp [u, d]; ring
  rw [hufact, Real.mul_rpow (by positivity) hδ.le]
  ring

end WallMass
section BallMass

/-- Iterating actual doubling from radius `r` to radius `R` costs at most
`B * (R/r)^(log₂ B)`. This is valid for locally finite flux. -/
theorem real_ball_mass_le_of_doubling {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (x : E) (hfin : ∀ s, μ (ball x s) ≠ ∞) {B r R : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) (hrR : r ≤ R)
    (hdoub : ∀ s > 0, μ (ball x (2*s)) ≤ ENNReal.ofReal B * μ (ball x s)) :
    μ.real (ball x R) ≤ B * (R/r)^(Real.logb 2 B) * μ.real (ball x r) := by
  let q := Real.logb 2 (R/r)
  let k := ⌈q⌉₊
  have hBR : 0 < B := zero_lt_one.trans_le hB
  have hRatio : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hrR)
  have hRatio₀ : 0 < R/r := zero_lt_one.trans_le hRatio
  have hq : 0 ≤ q := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hRatio
  have hPow : R/r ≤ (2 : ℝ)^k := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil q)
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hRatio₀, Real.rpow_natCast] at h
  have hkR : R ≤ (2 : ℝ)^k * r := (div_le_iff₀ hr).mp hPow
  have hIteration (j : ℕ) : μ (ball x ((2 : ℝ)^j*r)) ≤ (ENNReal.ofReal B)^j * μ (ball x r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc (2 : ℝ)]
      exact (hdoub ((2 : ℝ)^j*r) (by positivity)).trans (by
        rw [mul_assoc]
        gcongr)
  have hReal : μ.real (ball x ((2 : ℝ)^k*r)) ≤ B^k * μ.real (ball x r) := by
    have htop : (ENNReal.ofReal B)^k * μ (ball x r) ≠ ∞ :=
      ENNReal.mul_ne_top (by finiteness) (hfin r)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hBR.le] using
      ENNReal.toReal_mono htop (hIteration k)
  have hCoeff : B^k ≤ B * (R/r)^(Real.logb 2 B) := by
    have h := Real.rpow_le_rpow_of_exponent_le hB (Nat.ceil_lt_add_one hq).le
    rw [Real.rpow_natCast, Real.rpow_add hBR, Real.rpow_one] at h
    have hSwap : B^q = (R/r)^(Real.logb 2 B) := by
      change B ^ Real.logb 2 (R/r) = _
      rw [Real.rpow_def_of_pos hBR, Real.rpow_def_of_pos hRatio₀]
      congr 1
      simp only [Real.logb]
      ring
    rwa [hSwap, mul_comm _ B] at h
  exact ((measureReal_mono (ball_subset_ball hkR) (hfin _) ).trans hReal).trans
    (mul_le_mul_of_nonneg_right hCoeff ENNReal.toReal_nonneg)

/-- The reciprocal doubling coefficient lower-bounds the normalized mass of
an inner comparison ball contained in the aperture. -/
theorem normalized_doublePyramid_inner_ball_mass_lower
    {D : Set (Ambient (n+1))} {μ : Measure (Ambient (n+1))}
    (hfin : ∀ x r, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {o x : Ambient (n+1)} {ell b B R r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) (hrR : r ≤ 2*R)
    (hx : x ∈ doublePyramidRoot D o ell b)
    (hroot : doublePyramidRoot D o ell b ⊆ ball o R)
    (hpos : 0 < μ (doublePyramidRoot D o ell b))
    (hball : ball x r ⊆ rootDoublePyramid o ell b)
    (hdoub : ∀ s > 0, μ (ball x (2*s)) ≤ ENNReal.ofReal B * μ (ball x s)) :
    (B * ((2*R)/r)^(Real.logb 2 B))⁻¹ ≤
      (normalizeOn μ (doublePyramidRoot D o ell b)).real (ball x r) := by
  let F := doublePyramidRoot D o ell b
  let A := B * ((2*R)/r)^(Real.logb 2 B)
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le hB)
    (Real.rpow_pos_of_pos (div_pos (hr.trans_le hrR) hr) _)
  have hF : 0 < μ.real F := ENNReal.toReal_pos hpos.ne' (measure_ne_top_of_subset hroot (hfin o R))
  have hconull : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr hsupp
  have hsame : ball x r ∩ F =ᵐ[μ] ball x r := hconull.mono fun y hy =>
    ⟨fun hz => hz.1, fun hz => ⟨hz, hy, hball hz⟩⟩
  have hcover : F ⊆ ball x (2*R) := by
    intro y hy
    change dist y x < 2*R
    have hyR : dist y o < R := hroot hy
    have hxR : dist x o < R := hroot hx
    linarith [dist_triangle_right y x o]
  have hbound : μ.real F ≤ A * μ.real (ball x r) :=
    (measureReal_mono hcover (hfin x _)).trans (real_ball_mass_le_of_doubling μ x (hfin x) hB hr hrR hdoub)
  have he : μ.real (ball x r ∩ F) = μ.real (ball x r) :=
    congrArg ENNReal.toReal (measure_congr hsame)
  rw [normalizeOn_real_eq_div μ F _ measurableSet_ball, he]
  change A⁻¹ ≤ μ.real (ball x r) / μ.real F
  rw [le_div_iff₀ hF, inv_mul_eq_div, div_le_iff₀ hA]
  simpa only [mul_comm A] using hbound

/-- At radius `k * s` the normalized target has an explicit power lower
bound in `s`, with constants given by the enclosing radius and doubling. -/
theorem normalized_doublePyramid_relative_ball_mass_lower
    {D : Set (Ambient (n+1))} {μ : Measure (Ambient (n+1))}
    (hfin : ∀ x r, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {o x : Ambient (n+1)} {ell b B R k s : ℝ} (hB : 1 ≤ B) (hk : 0 < k) (hs : 0 < s)
    (hrR : k*s ≤ 2*R) (hx : x ∈ doublePyramidRoot D o ell b)
    (hroot : doublePyramidRoot D o ell b ⊆ ball o R)
    (hpos : 0 < μ (doublePyramidRoot D o ell b))
    (hball : ball x (k*s) ⊆ rootDoublePyramid o ell b)
    (hdoub : ∀ r > 0, μ (ball x (2*r)) ≤ ENNReal.ofReal B * μ (ball x r)) :
    (B⁻¹ * (k/(2*R))^(Real.logb 2 B)) * s^(Real.logb 2 B) ≤
      (normalizeOn μ (doublePyramidRoot D o ell b)).real (ball x (k*s)) := by
  have hR : 0 < 2*R := (mul_pos hk hs).trans_le hrR
  refine le_trans (le_of_eq ?_)
    (normalized_doublePyramid_inner_ball_mass_lower hfin hsupp hB (mul_pos hk hs) hrR hx hroot hpos hball hdoub)
  have he : k*s/(2*R) = k/(2*R)*s := by ring
  rw [mul_inv_rev, ← Real.inv_rpow (div_nonneg hR.le (mul_nonneg hk.le hs.le)), inv_div, he,
    Real.mul_rpow (div_nonneg hk.le hR.le) hs.le]
  ring

/-- Comparing to a fixed-size central ball bounds the mass ratio in the
normalized wall-strip theorem. When both radii scale with the cube side,
only their relative size enters the constant. -/
theorem doublePyramid_enclosing_ball_ratio_le_of_central_ball
    {D : Set (Ambient (n+1))} {μ : Measure (Ambient (n+1))}
    (hfin : ∀ x r, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {o x : Ambient (n+1)} {ell b B R r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) (hrR : r ≤ 3*R)
    (hx : x ∈ ball o R) (hroot : doublePyramidRoot D o ell b ⊆ ball o R)
    (hpos : 0 < μ (doublePyramidRoot D o ell b)) (hball : ball x r ⊆ rootDoublePyramid o ell b)
    (hdoub : ∀ s > 0, μ (ball x (2*s)) ≤ ENNReal.ofReal B * μ (ball x s)) :
    μ.real (ball o (2*R)) / μ.real (doublePyramidRoot D o ell b) ≤
      B * ((3*R)/r)^(Real.logb 2 B) := by
  let F := doublePyramidRoot D o ell b
  let A := B * ((3*R)/r)^(Real.logb 2 B)
  have hFfin : μ F ≠ ∞ := measure_ne_top_of_subset hroot (hfin o R)
  have hF : 0 < μ.real F := ENNReal.toReal_pos hpos.ne' hFfin
  have hconull : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr hsupp
  have hsame : ball x r ∩ F =ᵐ[μ] ball x r := hconull.mono fun y hy =>
    ⟨fun hz => hz.1, fun hz => ⟨hz, hy, hball hz⟩⟩
  have hsmall : μ.real (ball x r) ≤ μ.real F := by
    have he : μ.real (ball x r ∩ F) = μ.real (ball x r) := congrArg ENNReal.toReal (measure_congr hsame)
    rw [← he]
    exact measureReal_mono inter_subset_right hFfin
  have hsub : ball o (2*R) ⊆ ball x (3*R) := by
    intro y hy
    change dist y o < 2*R at hy
    change dist x o < R at hx
    change dist y x < 3*R
    linarith [dist_triangle_right y x o]
  refine (div_le_iff₀ hF).mpr ((measureReal_mono hsub (hfin x _)).trans ?_)
  exact (real_ball_mass_le_of_doubling μ x (hfin x) hB hr hrR hdoub).trans
    (mul_le_mul_of_nonneg_left hsmall (mul_nonneg (zero_le_one.trans hB)
      (Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _)))

private theorem normalizeOn_twice_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (F G : Set E) (hG : MeasurableSet G) (hFpos : 0 < μ F) (hFfin : μ F < ∞)
    (hGpos : 0 < μ (G ∩ F)) (hGfin : μ (G ∩ F) < ∞) :
    normalizeOn (normalizeOn μ F) G = normalizeOn μ (G ∩ F) := by
  have hm : normalizeOn μ F G = (μ F)⁻¹ * μ (G ∩ F) := by
    rw [normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply hG]
  have hp : 0 < normalizeOn μ F G := by
    rw [hm]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr hFfin.ne).ne' hGpos.ne'
  have hf : normalizeOn μ F G < ∞ := by
    rw [hm]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hFpos) hGfin
  let := normalizeOn_isProbabilityMeasure (normalizeOn μ F) G hp hf
  let := normalizeOn_isProbabilityMeasure μ (G ∩ F) hGpos hGfin
  refine Measure.ext fun E hE => ?_
  have hdenom : μ.real F ≠ 0 := (ENNReal.toReal_pos hFpos.ne' hFfin.ne).ne'
  rw [← measureReal_eq_measureReal_iff, normalizeOn_real_eq_div (normalizeOn μ F) G E hE,
    normalizeOn_real_eq_div μ F _ (hE.inter hG), normalizeOn_real_eq_div μ F G hG,
    normalizeOn_real_eq_div μ (G∩F) E hE, inter_assoc,
    div_div_div_cancel_right₀ hdenom]

/-- Restriction of the normalized root to an inner ball is exactly the
normalized physical return target `Dᶜ ∩ ball` supported on the same frontier. -/
theorem normalizeOn_root_inner_eq_return_target {D : Set (Ambient (n+1))}
    {μ : Measure (Ambient (n+1))} {o x : Ambient (n+1)} {ell b r : ℝ}
    (hOpen : IsOpen D) (hsupp : μ (frontier D)ᶜ = 0)
    (hball : ball x r ⊆ rootDoublePyramid o ell b)
    (hRootPos : 0 < μ (doublePyramidRoot D o ell b))
    (hRootFin : μ (doublePyramidRoot D o ell b) < ∞)
    (hBallPos : 0 < μ (ball x r)) (hBallFin : μ (ball x r) < ∞) :
    normalizeOn (normalizeOn μ (doublePyramidRoot D o ell b)) (ball x r) =
      normalizeOn μ (Dᶜ ∩ ball x r) := by
  let F := doublePyramidRoot D o ell b
  let G := ball x r
  have hconull : ∀ᵐ y ∂μ, y ∈ frontier D := ae_iff.mpr hsupp
  have hEq : G ∩ F =ᵐ[μ] G := hconull.mono fun y hy =>
    ⟨fun h => h.1, fun h => ⟨h, hy, hball h⟩⟩
  have hEq' : Dᶜ ∩ G =ᵐ[μ] G := hconull.mono fun y hy => by
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [frontier, hOpen.interior_eq] at hy
    exact hy.2
  have heRep : μ (G ∩ F) = μ G := measure_congr hEq
  have hnorm := normalizeOn_twice_eq μ F G measurableSet_ball hRootPos hRootFin
    (heRep.symm ▸ hBallPos) (heRep.symm ▸ hBallFin)
  change normalizeOn (normalizeOn μ F) G = normalizeOn μ (Dᶜ ∩ G)
  rw [hnorm, normalizeOn, normalizeOn, measure_congr (hEq.trans hEq'.symm),
    Measure.restrict_congr_set (hEq.trans hEq'.symm)]

/-- Agreement throughout the pyramid identifies the two physical return
targets for every local comparison ball contained in it. -/
theorem return_target_eq_of_agree_in_pyramid {D U : Set (Ambient (n+1))}
    {o x : Ambient (n+1)} {ell b r : ℝ}
    (h : D ∩ rootDoublePyramid o ell b = U ∩ rootDoublePyramid o ell b)
    (hball : ball x r ⊆ rootDoublePyramid o ell b) : Dᶜ ∩ ball x r = Uᶜ ∩ ball x r := by
  ext y
  by_cases hy : y ∈ ball x r
  · have he : y ∈ D ↔ y ∈ U := by
      have hp := hball hy
      have hset : y ∈ D ∩ rootDoublePyramid o ell b ↔ y ∈ U ∩ rootDoublePyramid o ell b := by rw [h]
      simpa only [mem_inter_iff, hp, and_true] using hset
    simp only [mem_inter_iff, mem_compl_iff, hy, and_true, he]
  · simp [hy]

/-- Unnormalize local comparison with a power-small lower target mass. The
resulting coefficient is `K * c⁻ᶿ · δ^(-aθ)`. -/
theorem local_power_coefficient_of_target_mass
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F E : Set X}
    (hE : MeasurableSet E) (hSub : E ⊆ F) (hμ₀ : 0 < μ F) {c s a K θ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hνLower : c * s^a ≤ ν.real F)
    (h : MeasurePowerBound (normalizeOn μ F) (normalizeOn ν F) K θ) :
    μ.real E ≤ (K * c⁻¹^θ) * s^(-(a*θ)) * (ν.real E)^θ := by
  have hPos : 0 < c*s^a := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hνPos := hPos.trans_le hνLower
  have hν₀ : 0 < ν F := ENNReal.toReal_pos_iff.mp hνPos |>.1
  have hb := measureReal_le_of_normalizeOn_power hE hSub hμ₀ (measure_lt_top _ _) hν₀ (measure_lt_top _ _) h
  have hi := inv_anti₀ hPos hνLower
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hνPos.le) hi hθ
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  calc
    _ ≤ K * (ν.real F)⁻¹^θ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show μ.real F ≤ 1 from measureReal_le_one) hK)
        (Real.rpow_nonneg (inv_nonneg.mpr hνPos.le) _)
    _ ≤ K * (c*s^a)⁻¹^θ := mul_le_mul_of_nonneg_left hpow hK
    _ = _ := by
      rw [mul_inv_rev, mul_comm (s^a)⁻¹ c⁻¹, Real.mul_rpow (inv_nonneg.mpr hc.le) (inv_nonneg.mpr (Real.rpow_nonneg hs.le a)),
        ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le, neg_mul, mul_assoc]

end BallMass

section RootPower

/-- The counted geometric cover supplies the local sets and their summed
coefficients to the wall optimization. The dimension appears as a loss of
`n+1` in the coefficient exponent. The hypotheses `hLocal` are for root
normalized laws, with the local target mass factors left explicit in `Q,A`. -/
theorem doublePyramid_power_of_retained_local_bounds
    {μ ν : Measure (Ambient (n+1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hn : 0 < n) (D : Set (Ambient (n+1))) (o : Ambient (n+1))
    {ell b b' Λ θ Q A β M cutoff : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hΛ : 0 ≤ Λ) (hθ : 0 < θ) (hQ : 0 ≤ Q) (hA : 0 < A) (hβ : 0 < β)
    (hc : 0 < cutoff) (hc₁ : cutoff ≤ 1)
    (hthin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b')
    (hTail : ∀ s, 0 < s → s < cutoff → μ.real (doublePyramidBadWall D o ell b s) ≤ M*s^β)
    (hLocal : ∀ s, 0 < s → s < cutoff → ∀ y ∈ retainedWallPatch D o ell b' s,
      ∀ {E : Set (Ambient (n+1))}, MeasurableSet E →
      E ⊆ ball y (rootWallWindowRadius b b' Λ s/2) →
      μ.real E ≤ Q * s^(-A) * (ν.real E)^θ) :
    ∃ C : ℝ, 0 ≤ C ∧ MeasurePowerBound μ ν C (θ * (β / (A+(n+1 : ℝ)+β))) := by
  classical
  let τ := (b-b')/(1+b)/(Λ+1)
  let R := (n+2 : ℝ)*((1+b')*ell)
  let P := (4*R*(n+2 : ℝ)/τ+2)^(n+1)
  let r := rootWallWindowRadius b b' Λ
  let Bad := doublePyramidBadWall D o ell b
  let H := max (P*Q) M
  have hb : 0 < b := hb'.trans_lt hbb
  have hτ : 0 < τ := by dsimp [τ]; positivity [sub_pos.mpr hbb]
  have hR : 0 < R := by dsimp [R]; positivity
  have hr (s : ℝ) : r s = τ * s := by dsimp [r, τ, rootWallWindowRadius]; ring
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hH : 0 ≤ H := (mul_nonneg hP hQ).trans (le_max_left _ _)
  have hheight : (((n+1 : ℕ) : ℝ)+1) = (n : ℝ)+2 := by push_cast; ring
  have hEx (s : ℝ) (hs : 0 < s) (hcut : s < cutoff) :
      ∃ T : Finset (Ambient (n+1)), (∀ y ∈ T, y ∈ retainedWallPatch D o ell b' s) ∧
        (Bad s)ᶜ ⊆ ⋃ y ∈ T, ball y (r s/2) ∧
        (T.card : ℝ) ≤ P * s^(-(n+1 : ℝ)) := by
    obtain ⟨T, hT, hCov, _, hCard⟩ := exists_counted_retained_wall_cover hn D o hell hb' hbb hΛ hs
    refine ⟨T, hT, ?_, ?_⟩
    · change (doublePyramidBadWall D o ell b s)ᶜ ⊆ _
      rwa [compl_badWall_eq_retainedWallPatch hb' hbb hs hthin]
    · have hbase : 2*R/((r s/2)/((n+1 : ℕ)+1 : ℝ))+2 ≤ (4*R*(n+2 : ℝ)/τ+2)/s := by
        calc
          _ = (4*R*(n+2 : ℝ)/τ+2*s)/s := by
            rw [hr, hheight]
            field_simp [hτ.ne', hs.ne', show (n : ℝ)+2 ≠ 0 from by positivity]
            ring
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hcut.trans_le hc₁]) hs.le
      have hbase₀ : 0 ≤ 2*R/((r s/2)/((n+1 : ℕ)+1 : ℝ))+2 := by
        rw [hr]
        positivity
      calc
        _ ≤ ((4*R*(n+2 : ℝ)/τ+2)/s)^(n+1) := hCard.trans (pow_le_pow_left₀ hbase₀ hbase _)
        _ = _ := by
          have he : (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) := (Nat.cast_succ n).symm
          rw [div_pow, Real.rpow_neg hs.le, he, Real.rpow_natCast, div_eq_mul_inv]
  let T (s : ℝ) : Finset (Ambient (n+1)) := if h : 0 < s ∧ s < cutoff then (hEx s h.1 h.2).choose else ∅
  have hT (s) (hs : 0 < s) (hcut : s < cutoff) := (hEx s hs hcut).choose_spec
  have hTd (s) (hs : 0 < s) (hcut : s < cutoff) : T s = (hEx s hs hcut).choose :=
    by simp only [T, dite_eq_left (show 0 < s ∧ s < cutoff from ⟨hs,hcut⟩)]
  let ctr (s : ℝ) (j : ℕ) (hj : j < (T s).card) := ((T s).equivFin.symm ⟨j,hj⟩).val
  let U (s : ℝ) (j : ℕ) : Set (Ambient (n+1)) :=
    if hj : j < (T s).card then ball (ctr s j hj) (r s/2) else ∅
  let cf (s : ℝ) (j : ℕ) : ℝ := if j < (T s).card then Q*(max s 0)^(-A) else 0
  have hcf (s) (hs : 0 < s) (j) : cf s j = if j < (T s).card then Q*s^(-A) else 0 := by
    simp only [cf, max_eq_left hs.le]
  have hUeq (s j) (hj : j < (T s).card) : U s j = ball (ctr s j hj) (r s/2) := by simp only [U, dite_eq_left hj]
  refine ⟨H * ((cutoff/2)^(-(A+(n+1 : ℝ))) + (cutoff/2)^β), by positivity, ?_⟩
  refine measurePowerBound_of_return_wall_cover hθ hH (by positivity : 0 < A+(n+1 : ℝ)) hβ hc
    Bad U cf (measurableSet_doublePyramidBadWall D o ell b) ?_ ?_ ?_ ?_ ?_ ?_
  · intro s j
    by_cases hj : j < (T s).card
    · rw [hUeq s j hj]
      exact measurableSet_ball
    · exact (by simpa only [U, dite_eq_right hj] using (MeasurableSet.empty : MeasurableSet (∅ : Set (Ambient (n+1)))))
  · intro s hs hcut x hx
    have hcov : (Bad s)ᶜ ⊆ ⋃ y ∈ T s, ball y (r s/2) := by
      rw [hTd s hs hcut]
      exact (hT s hs hcut).2.1
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    let j := (T s).equivFin ⟨y, hy⟩
    refine mem_iUnion.mpr ⟨j.val, ?_⟩
    have hj : (⟨j.val,j.2⟩ : Fin (T s).card) = j := Fin.ext rfl
    have he : ctr s j.val j.2 = y := by
      change ((T s).equivFin.symm ⟨j.val,j.2⟩).val = y
      rw [hj]
      exact congrArg Subtype.val ((T s).equivFin.symm_apply_apply ⟨y,hy⟩)
    rwa [hUeq s j.val j.2, he]
  · intro s j
    dsimp [cf]
    split
    · exact mul_nonneg hQ (Real.rpow_nonneg (le_max_right s 0) _)
    · exact le_refl _
  · intro s hs hcut
    have hcount : ((T s).card : ℝ) ≤ P*s^(-(n+1 : ℝ)) := by rw [hTd s hs hcut]; exact (hT s hs hcut).2.2
    have hsum : (∑' j, ENNReal.ofReal (cf s j)) = ENNReal.ofReal (((T s).card : ℝ)*(Q*s^(-A))) := by
      rw [tsum_eq_sum (s := Finset.range (T s).card) (fun j hj => by
        rw [hcf s hs j, ite_eq_right (fun h => hj (Finset.mem_range.mpr h)), ENNReal.ofReal_zero])]
      rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (Q*s^(-A))) (fun j hj => by
        rw [hcf s hs j, ite_eq_left (Finset.mem_range.mp hj)])]
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul]
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    have hPow : s^(-(n+1 : ℝ)) * s^(-A) = s^(-(A+(n+1 : ℝ))) :=
      (Real.rpow_add hs _ _).symm.trans (congrArg (fun t : ℝ => s^t) (by ring))
    calc
      _ ≤ (P*s^(-(n+1 : ℝ)))*(Q*s^(-A)) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hQ (Real.rpow_nonneg hs.le _))
      _ = P*Q*s^(-(A+(n+1 : ℝ))) := by
        rw [← hPow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)
  · intro s hs hcut j E hE hSub
    by_cases hj : j < (T s).card
    · rw [hUeq s j hj] at hSub
      have hy : ctr s j hj ∈ retainedWallPatch D o ell b' s := by
        have ht : ctr s j hj ∈ T s := ((T s).equivFin.symm ⟨j,hj⟩).property
        rw [hTd s hs hcut] at ht
        exact (hT s hs hcut).1 _ ht
      simpa only [hcf s hs j, hj, ite_true] using hLocal s hs hcut (ctr s j hj) hy hE hSub
    · have he : E = ∅ := subset_empty_iff.mp (by simpa only [U, dite_eq_right hj] using hSub)
      simp [he, cf, hj]
  · intro s hs hcut
    exact (hTail s hs hcut).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le _))

end RootPower

end

end ABG5
