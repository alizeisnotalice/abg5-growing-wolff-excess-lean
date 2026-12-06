module

public import ABG5.FrameCutPlanarFlux
public import ABG5.NestedResetApertures

/-!
# Coverage by octadic sites on marked faces

A chart carries physical Euclidean coordinates on its relatively open
marked patch. Its octadic grid walls lie in ambient affine codimension two,
regardless of the orientation of the chart. The comparison with the
unreplaced frontier also covers accumulation of the thin replacements.
-/

@[expose] public section

open Harmonic MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace ABG5

noncomputable section

/-- An affine extension of a seam or wall on a marked face. -/
structure TerminalAffineCut (d : ℕ) where
  direction : Submodule ℝ (Ambient d)
  anchor : Ambient d
  codim : 2 ≤ Module.finrank ℝ directionᗮ

namespace TerminalAffineCut

def points {d : ℕ} (C : TerminalAffineCut d) : Set (Ambient d) :=
  {x | x - C.anchor ∈ C.direction}

/-- An invertible affine change of coordinates preserves the cut and its
codimension. -/
def map {d : ℕ} (C : TerminalAffineCut d)
    (L : Ambient d ≃ₗ[ℝ] Ambient d) (a : Ambient d) : TerminalAffineCut d where
  direction := C.direction.map L.toLinearMap
  anchor := a + L C.anchor
  codim := by
    have h₁ := Submodule.finrank_add_finrank_orthogonal C.direction
    have h₂ := Submodule.finrank_add_finrank_orthogonal (C.direction.map L.toLinearMap)
    have h₃ := LinearEquiv.finrank_map_eq L C.direction
    have hC := C.codim
    omega

theorem points_map {d : ℕ} (C : TerminalAffineCut d)
    (L : Ambient d ≃ₗ[ℝ] Ambient d) (a : Ambient d) :
    (C.map L a).points = (fun x => a + L x) '' C.points := by
  ext y
  constructor
  · intro hy
    change y - (a + L C.anchor) ∈ C.direction.map L.toLinearMap at hy
    obtain ⟨v, hv, hL⟩ := Submodule.mem_map.mp hy
    have he : L v = y - (a + L C.anchor) := hL
    refine ⟨C.anchor + v, ?_, ?_⟩
    · change C.anchor + v - C.anchor ∈ C.direction
      simpa only [add_sub_cancel_left] using hv
    · change a + L (C.anchor + v) = y
      rw [map_add, he]
      abel
  · rintro ⟨x, hx, rfl⟩
    change a + L x - (a + L C.anchor) ∈ C.direction.map L.toLinearMap
    exact Submodule.mem_map.mpr ⟨x - C.anchor, hx, by simp only [LinearEquiv.coe_coe, map_sub]; abel⟩

def isometricImage {d : ℕ} (C : TerminalAffineCut d) (pose : Ambient d ≃ᵢ Ambient d) :
    TerminalAffineCut d :=
  C.map pose.toRealAffineIsometryEquiv.linearIsometryEquiv.toLinearEquiv (pose 0)

theorem points_isometricImage {d : ℕ} (C : TerminalAffineCut d)
    (pose : Ambient d ≃ᵢ Ambient d) : (C.isometricImage pose).points = pose '' C.points := by
  rw [isometricImage, points_map]
  congr 1
  funext x
  have h := pose.toRealAffineIsometryEquiv.map_vadd (0 : Ambient d) x
  change pose (x + 0) = pose.toRealAffineIsometryEquiv.linearIsometryEquiv x + pose 0 at h
  change pose 0 + pose.toRealAffineIsometryEquiv.linearIsometryEquiv x = pose x
  simpa only [add_zero, add_comm] using h.symm

end TerminalAffineCut

/-- Relative interior of one marked flat chart, in physical face coordinates. -/
structure TiltedTerminalChart (d : ℕ) where
  pose : Ambient (d+1) ≃ᵢ Ambient (d+1)
  patch : Set (Ambient d)
  isOpen_patch : IsOpen patch
  patch_compl_nonempty : patchᶜ.Nonempty

namespace TiltedTerminalChart

variable {d : ℕ}

def physicalPatch (c : TiltedTerminalChart d) : Set (Ambient (d+1)) :=
  (c.pose ∘ resetFrameBasePoint) '' c.patch

/-- The whole affine wall of the global octadic grid on this chart. The
integer index includes grid walls at negative coordinates. -/
def gridCut (c : TiltedTerminalChart d) (k : ℕ) (j : Fin d) (m : ℤ) :
    TerminalAffineCut (d+1) :=
  (⟨pyramidWallDirection j,
    resetFrameBasePoint (EuclideanSpace.single j ((m:ℝ)*resetOctadicSide k)),
    pyramidWallDirection_codim j⟩ : TerminalAffineCut (d+1)).isometricImage c.pose

theorem mem_gridCut (c : TiltedTerminalChart d) {x : Ambient d}
    {k : ℕ} {j : Fin d} {m : ℤ} (hx : x j = (m:ℝ)*resetOctadicSide k) :
    c.pose (resetFrameBasePoint x) ∈ (c.gridCut k j m).points := by
  rw [gridCut, TerminalAffineCut.points_isometricImage]
  refine ⟨resetFrameBasePoint x, ?_, rfl⟩
  let o := resetFrameBasePoint (EuclideanSpace.single j ((m:ℝ)*resetOctadicSide k))
  have ho : pyramidWallOrigin o 0 j true = o := by
    simp [pyramidWallOrigin, EuclideanSpace.single]
  change resetFrameBasePoint x - o ∈ pyramidWallDirection j
  rw [← ho]
  change resetFrameBasePoint x ∈ pyramidWallEdge o 0 j true
  rw [mem_pyramidWallEdge_iff]
  simp [o, resetFrameBasePoint, EuclideanSpace.single, hx]

end TiltedTerminalChart

section Sites

variable {d : ℕ} {ι : Type*}

/-- All maximal admissible relative open cubes in the marked charts, with
a common minimum refinement level and horizontal root-wall clearance. -/
def TiltedTerminalSite (chart : ι → TiltedTerminalChart d) (P : Set (Ambient d))
    (parent : Ambient (d+1) ≃ᵢ Ambient (d+1)) (A : ℝ) (minLevel : ℕ) :=
  {w : ι × ℕ × Grid d //
    ResetOctadicMaximal (resetOctadicClearance (chart w.1).patchᶜ P (chart w.1).pose parent)
      A minLevel w.2.1 w.2.2}

namespace TiltedTerminalSite

variable {chart : ι → TiltedTerminalChart d} {P : Set (Ambient d)}
    {parent : Ambient (d+1) ≃ᵢ Ambient (d+1)} {A : ℝ} {minLevel : ℕ}

instance [Countable ι] : Countable (TiltedTerminalSite chart P parent A minLevel) := by
  unfold TiltedTerminalSite
  infer_instance

def support (b : ℝ) (s : TiltedTerminalSite chart P parent A minLevel) : Set (Ambient (d+1)) :=
  (chart s.1.1).pose '' resetDoublePyramid (resetOctadicCube s.1.2.1 s.1.2.2) b

theorem isOpen_support (b : ℝ) (s : TiltedTerminalSite chart P parent A minLevel) :
    IsOpen (s.support b) :=
  (chart s.1.1).pose.toHomeomorph.isOpenMap _ (isOpen_resetDoublePyramid _ _)

theorem side_le_cutoff (s : TiltedTerminalSite chart P parent A minLevel) :
    resetOctadicSide s.1.2.1 ≤ resetOctadicSide minLevel :=
  s.2.1.side_le_minLevel

/-- Outside the global grid cuts, a point of a marked patch in the open
root aperture belongs to a maximal physical site. -/
theorem exists_mem_support_of_mem_patch
    (hd : 0 < d) {bRoot : ℝ} {c : ι} {x : Ambient (d+1)}
    (hx : x ∈ (chart c).physicalPatch)
    (hRoot : x ∈ parent '' resetDoublePyramid P bRoot)
    (hCuts : ∀ k j m, x ∉ ((chart c).gridCut k j m).points)
    (hA : 0 < A) {b : ℝ} (hb : 0 < b) :
    ∃ s : TiltedTerminalSite chart P parent A minLevel, x ∈ s.support b := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hRoot' : parent.symm ((chart c).pose (resetFrameBasePoint v)) ∈ resetDoublePyramid P bRoot := by
    obtain ⟨y, hy, he⟩ := hRoot
    change parent y = (chart c).pose (resetFrameBasePoint v) at he
    rw [← he, parent.symm_apply_apply]
    exact hy
  have hw : 0 < resetWall P (parent.symm ((chart c).pose (resetFrameBasePoint v))) := by
    change |(parent.symm ((chart c).pose (resetFrameBasePoint v))) (Fin.last d)| <
      bRoot * resetWall P (parent.symm ((chart c).pose (resetFrameBasePoint v))) at hRoot'
    have hmul := (abs_nonneg _).trans_lt hRoot'
    have hBr : 0 < bRoot := by
      by_contra! hh
      exact (mul_nonpos_of_nonpos_of_nonneg hh infDist_nonneg).not_gt hmul
    exact pos_of_mul_pos_right hmul hBr.le
  have hseam (k : ℕ) (j : Fin d) :
      (cell (resetOctadicSide k) v.ofLp j : ℝ) * resetOctadicSide k < v j := by
    apply lt_of_le_of_ne
    · exact (le_div_iff₀ (resetOctadicSide_pos k)).mp (Int.floor_le _)
    · intro he
      exact hCuts k j _ ((chart c).mem_gridCut he.symm)
  obtain ⟨k, i, hi, hvi⟩ := exists_physical_resetOctadicMaximal
    (chart c).patchᶜ P (chart c).pose parent (chart c).isOpen_patch.isClosed_compl
    (chart c).patch_compl_nonempty hA minLevel (by simpa using hv) hw hseam
  refine ⟨⟨(c, k, i), hi⟩, resetFrameBasePoint v, ?_, rfl⟩
  have hOpen : IsOpen (resetOctadicCube k i) := by
    let I (j : Fin d) : Set (Ambient d) :=
      {v | (i j:ℝ)*resetOctadicSide k < v j ∧ v j < ((i j:ℝ)+1)*resetOctadicSide k}
    have he : resetOctadicCube k i = ⋂ j, I j := by
      ext p
      simp [resetOctadicCube, I]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
  have hwall : 0 < resetWall (resetOctadicCube k i) (resetFrameBasePoint v) := by
    let j : Fin d := ⟨0, hd⟩
    have hOutside : (resetOctadicCube k i)ᶜ.Nonempty := by
      refine ⟨EuclideanSpace.single j ((i j:ℝ)*resetOctadicSide k), fun h => ?_⟩
      have hl := (h j).1
      simp [EuclideanSpace.single] at hl
    unfold resetWall
    rw [resetFrameBasePoint_drop]
    exact (hOpen.isClosed_compl.notMem_iff_infDist_pos hOutside).mp (by simpa using hvi)
  change |resetFrameBasePoint v (Fin.last d)| < b * resetWall _ _
  have h0 : resetFrameBasePoint v (Fin.last d) = 0 := by simp [resetFrameBasePoint]
  rw [h0, abs_zero]
  exact mul_pos hb hwall

/-- The whole marked coordinate patch lies on the old frontier, so the
site inherits disks of radius given by its clearance test. -/
theorem markedFace (s : TiltedTerminalSite chart P parent A minLevel)
    {F : Set (Ambient (d+1))} (hd : 0 < d)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F) :
    MarkedResetFace F (resetOctadicCube s.1.2.1 s.1.2.2) (chart s.1.1).pose
      (resetOctadicSide s.1.2.1) A :=
  s.2.1.markedResetFace hd
    (fun v hv => hPatch s.1.1 ⟨v, notMem_compl_iff.mp hv, rfl⟩)

/-- The clearance test puts the site support inside the root whenever
the old marked feet lie in a uniformly thinner root aperture. -/
theorem support_subset_root (s : TiltedTerminalSite chart P parent A minLevel)
    {F : Set (Ambient (d+1))} (hd : 0 < d) (hA : 0 < A)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F) {b bRoot ηRoot : ℝ}
    (hb : 0 < b) (hbRoot : 0 ≤ bRoot) (hηRoot : ηRoot < bRoot)
    (hScale : b ≤ ((bRoot-ηRoot)/(1+bRoot))*A)
    (hThin : ∀ x ∈ (chart s.1.1).physicalPatch,
      |(parent.symm x) (Fin.last d)| ≤ ηRoot * resetWall P (parent.symm x)) :
    s.support b ⊆ parent '' resetDoublePyramid P bRoot :=
  s.2.1.pyramid_subset_parent hd hA
    (fun v hv => hPatch s.1.1 ⟨v, notMem_compl_iff.mp hv, rfl⟩)
    (fun v hv => hThin _ ⟨v, notMem_compl_iff.mp hv, rfl⟩) hb hbRoot hηRoot hScale

private theorem mem_patch_of_mem_cube (s : TiltedTerminalSite chart P parent A minLevel)
    (hA : 0 < A) {v : Ambient d} (hv : v ∈ resetOctadicCube s.1.2.1 s.1.2.2) :
    v ∈ (chart s.1.1).patch := by
  have hclear := (s.2.1.2 v hv).trans (min_le_left _ _)
  by_contra h
  rw [infDist_zero_of_mem h] at hclear
  exact (mul_pos hA (resetOctadicSide_pos _)).not_ge hclear

/-- Distinct terminal site supports have disjoint interiors. The
different-chart case uses disjoint marked patches and physical
coplanarity at a hypothetical pyramid overlap. -/
theorem pairwiseDisjoint_support
    {F : Set (Ambient (d+1))} {K b : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hF : UniformPhaseModel F K) (hK : 0 < K) (hb : 0 < b)
    (hShallow : (1+2*K)*(2*b) ≤ A)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hDistinct : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch) :
    Pairwise fun s t : TiltedTerminalSite chart P parent A minLevel =>
      Disjoint (s.support b) (t.support b) := by
  intro s t hst
  apply (s.markedFace hd hPatch).pyramid_disjoint (t.markedFace hd hPatch) hF hK hb hShallow
  intro u v hu hv he
  by_cases hct : s.1.1 = t.1.1
  · have h := congrArg (fun c => (chart c).pose (resetFrameFoot u)) hct
    have hUV : dropLast u = dropLast v := by
      simpa only [resetFrameFoot_drop] using
        congrArg dropLast ((chart t.1.1).pose.injective (h.symm.trans he))
    have hs' : ResetOctadicMaximal
        (resetOctadicClearance (chart t.1.1).patchᶜ P (chart t.1.1).pose parent)
        A minLevel s.1.2.1 s.1.2.2 := by simpa only [← hct] using s.2
    have hne : (s.1.2.1, s.1.2.2) ≠ (t.1.2.1, t.1.2.2) := by
      intro hst'
      exact hst (Subtype.ext (Prod.ext hct hst'))
    exact Set.disjoint_left.mp (resetOctadicMaximal_disjoint hs' t.2 hne) hu (hUV ▸ hv)
  · have hu' : (chart s.1.1).pose (resetFrameFoot u) ∈ (chart s.1.1).physicalPatch :=
      ⟨dropLast u, s.mem_patch_of_mem_cube hA hu, by simp⟩
    have hv' : (chart t.1.1).pose (resetFrameFoot v) ∈ (chart t.1.1).physicalPatch :=
      ⟨dropLast v, t.mem_patch_of_mem_cube hA hv, by simp⟩
    exact Set.disjoint_left.mp (hDistinct hct) hu' (he.symm ▸ hv')

end TiltedTerminalSite

end Sites
section Frontier

variable {d : ℕ}

/-- At a point outside all supports, accumulation of thin outward additions
cannot create frontier disjoint from the old frontier. Every changed point
in a small ball about that point has an old closed-fluid companion within
a fixed multiple of the radius. -/
theorem frontier_diff_subset_frontier_of_thin_reset {ι : Type*}
    {F D : Set (Ambient (d+1))} (hF : IsOpen F) (hD : IsOpen D) (hFD : F ⊆ D)
    {b η : ℝ} (hη : 0 < η) (hηb : 2*η < b) (S : ι → Set (Ambient (d+1)))
    (hChanged : D \ F ⊆ ⋃ i, S i)
    (chart : ∀ i, ThinOutwardResetChart F D (S i) b η) :
    frontier D \ (⋃ i, S i) ⊆ frontier F := by
  intro z hz
  have hzD := hz.1
  rw [frontier, hD.interior_eq] at hzD
  rw [frontier, hF.interior_eq]
  refine ⟨?_, fun hzF => hzD.2 (hFD hzF)⟩
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  let C := 4*η*(1+b)/(b-η)
  have hC : 0 ≤ C := by
    have h₁ : 0 < 1+b := by linarith
    have h₂ : 0 < b-η := by linarith
    exact div_nonneg (mul_nonneg (by positivity) h₁.le) h₂.le
  let r := δ/(2*(1+C))
  have hr : 0 < r := div_pos hδ (by positivity)
  have hrδ : (1+C)*r = δ/2 := by
    have h : 1+C ≠ 0 := by linarith
    dsimp [r]
    field_simp
  have hrle : r ≤ δ/2 := by nlinarith [mul_nonneg hC hr.le]
  obtain ⟨x, hxD, hzx⟩ := Metric.mem_closure_iff.mp hzD.1 r hr
  by_cases hxF : x ∈ F
  · exact ⟨x, hxF, hzx.trans_le (hrle.trans (half_lt_self hδ).le)⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hChanged ⟨hxD, hxF⟩)
    have hClip : ¬ ball z r ⊆ S i := by
      intro h
      exact hz.2 (mem_iUnion.mpr ⟨i, h (mem_ball_self hr)⟩)
    obtain ⟨y, hy, _, _, hxy, _⟩ := (chart i).companions_in_clipped_ball hη hηb hr hClip
      (by simpa only [mem_ball, dist_comm] using hzx) hxi hxD hxF
    obtain ⟨v, hv, hyv⟩ := Metric.mem_closure_iff.mp hy (δ/2) (half_pos hδ)
    refine ⟨v, hv, ?_⟩
    have hzy : dist z y < δ/2 := by
      calc
        dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
        _ < r + C*r := add_lt_add_of_lt_of_le hzx hxy
        _ = δ/2 := by rw [← hrδ]; ring
    exact (dist_triangle z y v).trans_lt (by linarith)

end Frontier

section Recording

variable {d : ℕ} {ι J : Type*}

/-- All exceptional affine extensions, both the stipulated seams of the
marked geometry and the walls of every relative octadic grid. -/
def tiltedTerminalCuts (chart : ι → TiltedTerminalChart d)
    (seam : J → TerminalAffineCut (d+1)) : Set (Ambient (d+1)) :=
  (⋃ j, (seam j).points) ∪ (⋃ c, ⋃ k, ⋃ j, ⋃ m, ((chart c).gridCut k j m).points)

/-- The recorded seams and all grid walls in a single countable family. -/
def tiltedTerminalCutAt (chart : ι → TiltedTerminalChart d)
    (seam : J → TerminalAffineCut (d+1)) :
    J ⊕ (ι × ℕ × Fin d × ℤ) → TerminalAffineCut (d+1) :=
  Sum.elim seam fun q => (chart q.1).gridCut q.2.1 q.2.2.1 q.2.2.2

theorem tiltedTerminalCuts_eq_iUnion (chart : ι → TiltedTerminalChart d)
    (seam : J → TerminalAffineCut (d+1)) :
    tiltedTerminalCuts chart seam = ⋃ q, (tiltedTerminalCutAt chart seam q).points := by
  rw [iUnion_sum]
  simp only [tiltedTerminalCutAt, Sum.elim_inl, Sum.elim_inr, iUnion_prod', tiltedTerminalCuts]

/-- Physical coverage on the actual frontier inside the root aperture.
The marked decomposition concerns the frozen cutoff alone. The actual
frontier statement follows from it and the changed-fluid localization. -/
theorem tiltedTerminal_uncovered_subset_cuts
    {chart : ι → TiltedTerminalChart d} (seam : J → TerminalAffineCut (d+1))
    {P : Set (Ambient d)} {parent : Ambient (d+1) ≃ᵢ Ambient (d+1)}
    {F D : Set (Ambient (d+1))} {bRoot b η A : ℝ} (minLevel : ℕ)
    (hd : 0 < d) (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b)
    (hF : IsOpen F) (hD : IsOpen D) (hFD : F ⊆ D)
    (hMarking : frontier F ∩ (parent '' resetDoublePyramid P bRoot) ⊆
      (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points))
    (hChanged : D \ F ⊆ ⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b)
    (hThin : ∀ s : TiltedTerminalSite chart P parent A minLevel,
      ThinOutwardResetChart F D (s.support b) b η) :
    (frontier D ∩ (parent '' resetDoublePyramid P bRoot)) \
      (⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b) ⊆
      tiltedTerminalCuts chart seam := by
  intro x hx
  have hxF := frontier_diff_subset_frontier_of_thin_reset hF hD hFD hη hηb
    (fun s : TiltedTerminalSite chart P parent A minLevel => s.support b) hChanged hThin ⟨hx.1.1, hx.2⟩
  rcases hMarking ⟨hxF, hx.1.2⟩ with hFace | hSeam
  · obtain ⟨c, hc⟩ := mem_iUnion.mp hFace
    by_contra hNot
    have hCuts (k : ℕ) (j : Fin d) (m : ℤ) :
        x ∉ ((chart c).gridCut k j m).points := by
      intro h
      exact hNot (Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr
        ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, h⟩⟩⟩⟩))
    obtain ⟨s, hs⟩ := TiltedTerminalSite.exists_mem_support_of_mem_patch
      (minLevel := minLevel) hd hc hx.1.2 hCuts hA (by linarith)
    exact hx.2 (mem_iUnion.mpr ⟨s, hs⟩)
  · exact Or.inl hSeam

end Recording

section Flux

variable {n : ℕ}

theorem TerminalAffineCut.planarEntranceMeasure_eq_zero {K M τ : ℝ}
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (cut : TerminalAffineCut ((n+1)+1)) :
    planarEntranceMeasure hD cut.points = 0 :=
  planarEntranceMeasure_affine_codim_two_null hK hM hτ hτK hD hShape
    cut.direction cut.codim cut.anchor

theorem tiltedTerminalCuts_planarEntranceMeasure_eq_zero {ι J : Type*} [Countable ι] [Countable J]
    {K M τ : ℝ} {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (chart : ι → TiltedTerminalChart (n+1)) (seam : J → TerminalAffineCut ((n+1)+1)) :
    planarEntranceMeasure hD (tiltedTerminalCuts chart seam) = 0 := by
  apply measure_union_null
  · exact measure_iUnion_null fun j => (seam j).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK
  · exact measure_iUnion_null fun c => measure_iUnion_null fun k =>
      measure_iUnion_null fun j => measure_iUnion_null fun m =>
        ((chart c).gridCut k j m).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK

/-- The actual planar flux on the root frontier gives zero mass to the
region that no maximal marked terminal site covers. -/
theorem planarEntranceMeasure_tiltedTerminal_uncovered_eq_zero
    {ι J : Type*} [Countable ι] [Countable J]
    {chart : ι → TiltedTerminalChart (n+1)} (seam : J → TerminalAffineCut ((n+1)+1))
    {P : Set (Ambient (n+1))} {parent : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1)}
    {F D : Set (Ambient ((n+1)+1))} {bRoot b η A K M τ : ℝ} (minLevel : ℕ)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b)
    (hF : IsOpen F) (hD : IsOpen D) (hFD : F ⊆ D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hMarking : frontier F ∩ (parent '' resetDoublePyramid P bRoot) ⊆
      (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points))
    (hChanged : D \ F ⊆ ⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b)
    (hThin : ∀ s : TiltedTerminalSite chart P parent A minLevel,
      ThinOutwardResetChart F D (s.support b) b η) :
    planarEntranceMeasure hD ((frontier D ∩ (parent '' resetDoublePyramid P bRoot)) \
      (⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b)) = 0 :=
  measure_mono_null
    (tiltedTerminal_uncovered_subset_cuts seam minLevel (Nat.succ_pos n) hA hη hηb
      hF hD hFD hMarking hChanged hThin)
    (tiltedTerminalCuts_planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK chart seam)

private theorem measurableSet_dropLast_image_frontier_inter_open
    {D U : Set (Ambient ((n+1)+1))} (hU : IsOpen U) :
    MeasurableSet (dropLast '' (frontier D ∩ U)) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨K, hK, he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace U)
  rw [← he, inter_iUnion, image_iUnion]
  exact MeasurableSet.iUnion fun i =>
    (((hK i).inter_left isClosed_frontier).image (continuous_dropLast (n+1))).isClosed.measurableSet

/-- The omitted event for the actual projected entrance measure on the
root frontier. A projected point is covered when it has a lift in a
covered frontier cell. -/
theorem projected_planarEntranceMeasure_tiltedTerminal_uncovered_eq_zero
    {ι J : Type*} [Countable ι] [Countable J]
    {chart : ι → TiltedTerminalChart (n+1)} (seam : J → TerminalAffineCut ((n+1)+1))
    {P : Set (Ambient (n+1))} {parent : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1)}
    {F D : Set (Ambient ((n+1)+1))} {bRoot b η A K M τ : ℝ} (minLevel : ℕ)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b)
    (hF : IsOpen F) (hD : IsOpen D) (hFD : F ⊆ D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hMarking : frontier F ∩ (parent '' resetDoublePyramid P bRoot) ⊆
      (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points))
    (hChanged : D \ F ⊆ ⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b)
    (hThin : ∀ s : TiltedTerminalSite chart P parent A minLevel,
      ThinOutwardResetChart F D (s.support b) b η) :
    let R := parent '' resetDoublePyramid P bRoot
    let S := ⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b
    ((planarEntranceMeasure hD).restrict R |>.map dropLast)
      (dropLast '' (frontier D ∩ (R ∩ S)))ᶜ = 0 := by
  intro R S
  have hR : IsOpen R := parent.toHomeomorph.isOpenMap _ (isOpen_resetDoublePyramid _ _)
  have hS : IsOpen S := isOpen_iUnion fun s => s.isOpen_support b
  let C := dropLast '' (frontier D ∩ (R ∩ S))
  have hC : MeasurableSet C := measurableSet_dropLast_image_frontier_inter_open (hR.inter hS)
  change ((planarEntranceMeasure hD).restrict R |>.map dropLast) Cᶜ = 0
  rw [Measure.map_apply (continuous_dropLast (n+1)).measurable hC.compl,
    Measure.restrict_apply ((continuous_dropLast (n+1)).measurable hC.compl)]
  have hNull := planarEntranceMeasure_tiltedTerminal_uncovered_eq_zero
    seam minLevel hA hη hηb hF hD hFD hShape hK hM hτ hτK hMarking hChanged hThin
  obtain ⟨floor, hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier hD hShape.upper hFloor
  calc
    _ = planarEntranceMeasure hD ((dropLast ⁻¹' Cᶜ ∩ R) ∩ frontier D) := by
      exact measure_congr (hFront.mono fun _ hx => ⟨fun h => ⟨h, hx⟩, And.left⟩)
    _ = 0 := by
      apply measure_mono_null _ hNull
      rintro x ⟨⟨hxC, hxR⟩, hxD⟩
      exact ⟨⟨hxD, hxR⟩, fun hxS => hxC ⟨x, ⟨hxD, hxR, hxS⟩, rfl⟩⟩

end Flux

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]
  (G : ResetMotion ((n+1)+1) X I)

/-- Every addition after the frozen first piece is in a first-generation
aperture. Width-zero branches make no contribution. -/
theorem fluid_diff_frozen_subset_first_apertures (t : X)
    (R : Set (Ambient ((n+1)+1))) (hCap : G.piece t [] ⊆ R)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) :
    G.fluid t \ (G.base ∪ G.piece t []) ⊆ ⋃ i, G.wordAperture t R [i] := by
  intro z hz
  have hz' : z ∈ G.base ∪ ⋃ w, G.piece t w := by
    simpa [G.fluid_eq_motionDomain, motionDomain, piece] using hz.1
  rcases hz' with hbase | hpieces
  · exact (hz.2 (Or.inl hbase)).elim
  obtain ⟨w, hw⟩ := mem_iUnion.mp hpieces
  cases w with
  | nil => exact (hz.2 (Or.inr hw)).elim
  | cons i v =>
    have hp := ((G.mem_piece_iff t (i :: v) z).mp hw).1
    have hwidth : 0 < G.siteWidth t [i] * G.siteWidth t v :=
      pos_of_mul_pos_left
        (show 0 < (G.siteWidth t [i] * G.siteWidth t v) * G.amplitude t by
          rw [← G.siteWidth_append]
          exact hp) (G.amplitude_bounds t).1
    have hi := pos_of_mul_pos_left hwidth (G.siteWidth_bounds t v).1
    have hv := pos_of_mul_pos_right hwidth (G.siteWidth_bounds t [i]).1
    have hP : G.piece t v ⊆ R := by
      rw [← List.append_nil v, ← G.image_piece_wordSimilarity t v [] hv]
      exact (image_mono hCap).trans (by
        simpa only [G.wordSimilarity_apply t v hv] using G.wordMap_image_subset_aperture t R hChild v hv)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [G.wordAperture_eq_image t R [i] hi]
    apply image_mono hP
    rwa [G.image_piece_wordSimilarity t [i] v hi]

/-- An affine cut carried to the physical coordinates of a positive-width word. -/
def wordCut (t : X) (w : List I) (hw : 0 < G.siteWidth t w)
    (cut : TerminalAffineCut ((n+1)+1)) : TerminalAffineCut ((n+1)+1) :=
  cut.map ((G.wordTurn w).toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ _ (G.siteWidth t w) hw.ne')) (G.wordMap t w 0)

private theorem wordCut_points (t : X) (w : List I) (hw : 0 < G.siteWidth t w)
    (cut : TerminalAffineCut ((n+1)+1)) :
    (G.wordCut t w hw cut).points = G.wordSimilarity t w hw '' cut.points := by
  rw [wordCut, TerminalAffineCut.points_map]
  congr 1

/-- Every parent cell minus its children is contained in the corresponding
images of the root omissions. This uses exact agreement of the repeated
fluid in each positive word aperture. -/
theorem wordBoundaryCell_diff_children_subset_root_images {J : Type*}
    (t : X) {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (cut : J → TerminalAffineCut ((n+1)+1))
    (hRoot : G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i]) ⊆
      ⋃ j, (cut j).points)
    (w : List I) (hw : 0 < G.siteWidth t w)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ R = G.fluid t ∩ R) :
    G.wordBoundaryCell t R w \ (⋃ i, G.wordBoundaryCell t R (w ++ [i])) ⊆
      ⋃ j, (G.wordCut t w hw (cut j)).points := by
  intro z hz
  have hcell := G.wordBoundaryCell_append_of_agreement t hR hChild w [] hw hAgree
  rw [List.append_nil] at hcell
  obtain ⟨y, hy, rfl⟩ := (hcell ▸ hz.1)
  have hyChild : y ∉ ⋃ i, G.wordBoundaryCell t R [i] := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    apply hz.2
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [G.wordBoundaryCell_append_of_agreement t hR hChild w [i] hw hAgree]
    exact ⟨y, hi, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hRoot ⟨hy, hyChild⟩)
  exact mem_iUnion.mpr ⟨j, by rw [G.wordCut_points]; exact ⟨y, hj, rfl⟩⟩

/-- Affine-cut root coverage gives almost-everywhere coding at every
finite word depth for the actual repeated fluid and actual planar flux.
The result uses only the first-generation placement tests to obtain
agreement in deeper apertures. -/
theorem ae_wordBoundaryCell_of_affine_root_omissions
    [Countable I] {J : Type*} [Countable J] (t : X)
    {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R)
    (hCap : G.piece t [] ⊆ R)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    {K M τ : ℝ} (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (cut : J → TerminalAffineCut ((n+1)+1))
    (hRoot : G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i]) ⊆
      ⋃ j, (cut j).points) :
    ∀ m, ∀ᵐ z ∂(planarEntranceMeasure (G.open_fluid t)).restrict R,
      ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
  let μ := planarEntranceMeasure (G.open_fluid t)
  have hNull (w : List I) :
      μ (G.wordBoundaryCell t R w \ (⋃ i, G.wordBoundaryCell t R (w ++ [i]))) = 0 := by
    by_cases hw : 0 < G.siteWidth t w
    · exact measure_mono_null
        (G.wordBoundaryCell_diff_children_subset_root_images t hR hChild cut hRoot w hw
          (G.fluid_word_agrees_of_first_generation t R hCap hChild hSiblings hFlat w hw))
        (measure_iUnion_null fun j =>
          (G.wordCut t w hw (cut j)).planarEntranceMeasure_eq_zero (G.open_fluid t)
            hShape hK hM hτ hτK)
    · simp [wordBoundaryCell, wordAperture, hw]
  have hGood : ∀ᵐ z ∂μ, ∀ w : List I, z ∈ G.wordBoundaryCell t R w →
      ∃ i, z ∈ G.wordBoundaryCell t R (w ++ [i]) := by
    apply ae_all_iff.mpr
    intro w
    rw [ae_iff]
    convert hNull w using 2
    ext z
    simp [not_imp]
  obtain ⟨floor, hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) hShape.upper hFloor
  intro m
  apply (ae_restrict_iff' hR.measurableSet).mpr
  filter_upwards [hFront, hGood] with z hz hzg hzR
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [List.ofFn_zero, wordBoundaryCell, G.wordAperture_nil]
    exact ⟨hz, hzR⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨i, hi⟩ := hzg (List.ofFn w) hw
    refine ⟨Fin.snoc w i, ?_⟩
    simpa only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append] using hi

/-- The repeated marked prototype has an actual almost-everywhere code
at every level. The supports are precisely the maximal physical Whitney
sites, and the child containment and separation come from their clearance
and the thin frozen root. -/
theorem ae_wordBoundaryCell_of_tiltedTerminalCharts
    {J C : Type*} [Countable J] [Countable C]
    {chart : C → TiltedTerminalChart (n+1)} (seam : J → TerminalAffineCut ((n+1)+1))
    {P : Set (Ambient (n+1))} {parent : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1)}
    {A bRoot b ηRoot η K₀ K M τ : ℝ} (minLevel : ℕ)
    (G : ResetMotion ((n+1)+1) X (TiltedTerminalSite chart P parent A minLevel)) (t : X)
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hbRoot : 0 ≤ bRoot)
    (hηRoot : ηRoot < bRoot) (hScale : b ≤ ((bRoot-ηRoot)/(1+bRoot))*A)
    (hK₀ : 0 < K₀) (hShallow : (1+2*K₀)*(2*b) ≤ A)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    let F := G.base ∪ G.piece t []
    let R := parent '' resetDoublePyramid P bRoot
    UniformPhaseModel F K₀ →
    G.piece t [] ⊆ R →
    (frontier F ∩ R ⊆ (⋃ c, (chart c).physicalPatch) ∪ (⋃ j, (seam j).points)) →
    (∀ c, (chart c).physicalPatch ⊆ frontier F) →
    (Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch) →
    (∀ c, ∀ x ∈ (chart c).physicalPatch,
      |(parent.symm x) (Fin.last (n+1))| ≤ ηRoot * resetWall P (parent.symm x)) →
    (∀ s : TiltedTerminalSite chart P parent A minLevel, G.wordAperture t R [s] = s.support b) →
    (∀ s : TiltedTerminalSite chart P parent A minLevel,
      ThinOutwardResetChart F (G.fluid t) (s.support b) b η) →
    (∀ s, 0 < G.ratio t s → ∀ x ∈ R, G.wordMap t [s] x ∈ F ↔ x ∈ G.base) →
    ∀ m, ∀ᵐ z ∂(planarEntranceMeasure (G.open_fluid t)).restrict R,
      ∃ w : Fin m → TiltedTerminalSite chart P parent A minLevel,
        z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
  intro F R hF hCap hMarking hPatch hDistinct hFeet hMount hThin hFlat
  have hR : IsOpen R := parent.toHomeomorph.isOpenMap _ (isOpen_resetDoublePyramid _ _)
  have hb : 0 < b := by linarith
  have hWidth (s : TiltedTerminalSite chart P parent A minLevel) (hs : 0 < G.ratio t s) :
      G.wordMap t [s] '' R = s.support b := by
    simpa [wordAperture, hs] using hMount s
  have hChild (s) (hs : 0 < G.ratio t s) : G.wordMap t [s] '' R ⊆ R := by
    rw [hWidth s hs]
    exact s.support_subset_root (Nat.succ_pos n) hA hPatch hb hbRoot hηRoot hScale (hFeet _)
  have hSiblings (s t') (hne : s ≠ t') (hs : 0 < G.ratio t s) (ht : 0 < G.ratio t t') :
      Disjoint (G.wordMap t [s] '' R) (G.wordMap t [t'] '' R) := by
    rw [hWidth s hs, hWidth t' ht]
    exact TiltedTerminalSite.pairwiseDisjoint_support (A := A) (minLevel := minLevel)
      (Nat.succ_pos n) hA hF hK₀ hb hShallow hPatch hDistinct hne
  have hFD : F ⊆ G.fluid t := by
    intro z hz
    have hk : z ∈ G.base ∪ ⋃ w, G.piece t w := by
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.mpr ⟨[], h⟩)
    simpa [G.fluid_eq_motionDomain, motionDomain, piece] using hk
  have hChanged : G.fluid t \ F ⊆ ⋃ s : TiltedTerminalSite chart P parent A minLevel, s.support b := by
    simpa only [hMount] using G.fluid_diff_frozen_subset_first_apertures t R hCap hChild
  apply G.ae_wordBoundaryCell_of_affine_root_omissions t hR hCap hChild hSiblings hFlat
    hShape hK hM hτ hτK (tiltedTerminalCutAt chart seam)
  rw [← tiltedTerminalCuts_eq_iUnion]
  intro z hz
  apply tiltedTerminal_uncovered_subset_cuts seam minLevel (Nat.succ_pos n)
    hA hη hηb hF.isOpen (G.open_fluid t) hFD hMarking hChanged hThin
  refine ⟨?_, ?_⟩
  · simpa only [wordBoundaryCell, G.wordAperture_nil] using hz.1
  · intro hzS
    obtain ⟨s, hs⟩ := mem_iUnion.mp hzS
    exact hz.2 (mem_iUnion.mpr ⟨s, hz.1.1, hMount s ▸ hs⟩)

end ResetMotion

end
end ABG5
