module

public import ABG5.G26PolyhedralCarving
public import ABG5.PhysicalTerminalTail
public import ABG5.AttenuationPrefixPower

/-! Near-edge recording for the fixed signed octadic labels of the actual atlas. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

variable {n : ℕ}

local notation "E" => Ambient ((n+1)+1)
local notation "P" => frameUnitOpenCube (n+1)
local notation "center" => attenuationUnitCenter (n+1)

def unitTerminalRimCut (q : Fin (n+1) × Bool) : TerminalAffineCut ((n+1)+1) :=
  ⟨pyramidWallDirection q.1, pyramidWallOrigin center 1 q.1 q.2, pyramidWallDirection_codim q.1⟩

/-- Record the finite polyhedral seams and the finite actual root rim. -/
def polyhedralTerminalEdge (T : ι → TerminalAffineTest ((n+1)+1)) :
    TerminalSeamIndex T ⊕ (Fin (n+1) × Bool) → TerminalAffineCut ((n+1)+1) :=
  Sum.elim (terminalSeam T) unitTerminalRimCut

def terminalRootRadius (n : ℕ) (η : ℝ) : ℝ := (n+3:ℝ) * (1+η)

/-- The observation ball leaves a whole unit of clearance outside the
physical root. Its artificial boundary supplies no marked edge. -/
def terminalRootObservation (n : ℕ) (η : ℝ) : Set E :=
  ball center (terminalRootRadius n η + 1)

theorem root_subset_terminalRootRadius {η : ℝ} (hη : 0 < η) :
    resetDoublePyramid P η ⊆ ball center (terminalRootRadius n η) := by
  rw [initialUnit_resetDoublePyramid_eq_rootDoublePyramid hη]
  refine (show rootDoublePyramid center 1 η ⊆ closedThinPyramid center 1 η from ?_).trans ?_
  · intro x hx i
    have h : pyramidHeight center x < η * pyramidWallGap center 1 i x := hx i
    exact ⟨(pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) hη.le).le,h.le⟩
  · simpa only [mul_one, Nat.cast_succ, add_assoc, show (1:ℝ)+2 = 3 by norm_num,
      terminalRootRadius] using
      closedThinPyramid_subset_ball (o := center) (Nat.succ_pos n) one_pos hη.le

theorem root_subset_terminalRootObservation {η : ℝ} (hη : 0 < η) :
    resetDoublePyramid P η ⊆ terminalRootObservation n η :=
  root_subset_terminalRootRadius hη |>.trans (ball_subset_ball (by linarith))

theorem terminalBase_eq_rootCube :
    P = {v : Ambient (n+1) | ∀ i : Fin (n+1), |v i-center i.castSucc| < 1/2} := by
  ext v
  change (∀ i : Fin (n+1), 0 < v i ∧ v i < 1) ↔ _
  simp only [mem_ofPred_eq, attenuationUnitCenter, resetFrameBasePoint, Fin.snoc_castSucc, WithLp.ofLp_toLp, abs_lt]
  constructor <;> intro h i <;> obtain ⟨h₁,h₂⟩ := h i <;> constructor <;> linarith

theorem terminalFoot_closedThin {B : ℝ} (hB : 0 ≤ B)
    {x : E} (hx : dropLast x ∈ P) (hThin : |x (Fin.last (n+1))| ≤ B*resetWall P x) :
    x ∈ closedThinPyramid center 1 B := by
  intro i
  have h := resetWall_initialRoot_le_facetGap x hx i
  exact ⟨infDist_nonneg.trans h, by
    simpa [pyramidHeight, attenuationUnitCenter, resetFrameBasePoint] using
      hThin.trans (mul_le_mul_of_nonneg_left h hB)⟩

/-- The true fixed root aperture supplies an affine edge within a
fixed multiple of the side of every selected octadic support. -/
theorem terminalSupport_near_patch_edge {ι Chart : Type*} [Finite ι]
    {T : ι → TerminalAffineTest ((n+1)+1)} {F : Set E} {A B b η : ℝ} {minLevel : ℕ}
    {chart : Chart → TiltedTerminalChart (n+1)}
    (hA : 0 < A) (hB : 0 ≤ B) (hb : 0 < b) (hBη : B < η)
    (hChartEdge : ∀ c v, v ∈ frontier (chart c).patch →
      (chart c).pose (resetFrameBasePoint v) ∈ terminalRootObservation n η →
      (chart c).pose (resetFrameBasePoint v) ∈ ⋃ j, (terminalSeam T j).points)
    (hMark : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hThin : ∀ x ∈ frontier F, |x (Fin.last (n+1))| ≤ B*resetWall P x)
    (hSupport : ∀ s : TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel,
      s.support b ⊆ resetDoublePyramid P η) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (s : TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel) x,
        x ∈ s.support b → ∃ q z, z ∈ (polyhedralTerminalEdge T q).points ∧
          dist x z < L*s.width := by
  let R := terminalRootRadius n η
  let J := TerminalSeamIndex T ⊕ (Fin (n+1) × Bool)
  let q₀ : J := .inr (0,false)
  let w₀ := (polyhedralTerminalEdge T q₀).anchor
  let C := 8*(A+Real.sqrt ((n+1:ℕ):ℝ))
  let D := R+dist center w₀+1
  let M := max ((resetOctadicSide minLevel)⁻¹) C
  let L := max (D*M) (b+(1+B)*C)
  have hη : 0 < η := hB.trans_lt hBη
  have hR : 0 < R := by dsimp [R,terminalRootRadius]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := (show 0 < b+(1+B)*C by positivity).trans_le (le_max_right _ _)
  refine ⟨L,hL,fun s x hx => ?_⟩
  have hs : 0 < s.width := resetOctadicSide_pos _
  have hxR : dist x center < R := root_subset_terminalRootRadius hη (hSupport s hx)
  have hCoarse (hm : 1 ≤ M*s.width) :
      ∃ q : J, ∃ z, z ∈ (polyhedralTerminalEdge T q).points ∧ dist x z < L*s.width := by
    refine ⟨q₀,w₀,?_,?_⟩
    · change w₀-w₀ ∈ (polyhedralTerminalEdge T q₀).direction
      rw [sub_self]
      exact Submodule.zero_mem _
    · calc
        dist x w₀ ≤ dist x center + dist center w₀ := dist_triangle ..
        _ < D := by dsimp [D]; linarith
        _ ≤ D*(M*s.width) := le_mul_of_one_le_right hD.le hm
        _ = (D*M)*s.width := by ring
        _ ≤ L*s.width := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  by_cases hlevel : s.1.2.1 = minLevel
  · apply hCoarse
    have hs' : s.width = resetOctadicSide minLevel := congrArg resetOctadicSide hlevel
    calc
      1 = (resetOctadicSide minLevel)⁻¹*s.width := by rw [hs', inv_mul_cancel₀ (resetOctadicSide_pos _).ne']
      _ ≤ M*s.width := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  by_cases hSmall : C*s.width < 1
  · let c := chart s.1.1
    obtain ⟨y,hy,rfl⟩ := hx
    let u := dropLast y
    let p := c.pose (resetFrameBasePoint u)
    have hu : u ∈ resetOctadicCube s.1.2.1 s.1.2.2 := by
      by_contra hu
      have he := infDist_zero_of_mem (show u ∈ (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ from hu)
      change |y (Fin.last (n+1))| < b*infDist u (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ at hy
      rw [he,mul_zero] at hy
      exact hy.not_ge (abs_nonneg _)
    have hAdmissible := s.2.1.2 u hu
    have huPatch : u ∈ c.patch := by
      have h := hAdmissible.trans (min_le_left _ _)
      by_contra huNot
      rw [infDist_zero_of_mem huNot] at h
      exact (mul_pos hA hs).not_ge h
    have hpMark : p ∈ frontier F := hMark s.1.1 ⟨u,huPatch,rfl⟩
    have hpThin := hThin p hpMark
    have hpWall : 0 < resetWall P p := (mul_pos hA hs).trans_le
      (hAdmissible.trans (min_le_right _ _))
    have hpBase : dropLast p ∈ P := by
      by_contra hOut
      exact hpWall.ne' (infDist_zero_of_mem hOut)
    have hpR : p ∈ resetDoublePyramid P η :=
      hpThin.trans_lt (mul_lt_mul_of_pos_right hBη hpWall)
    have hDist : dist (c.pose y) p < b*s.width := by
      rw [c.pose.dist_eq, show resetFrameBasePoint u = resetFrameFoot y from
        resetFrameBasePoint_drop_eq_foot y, dist_comm y (resetFrameFoot y)]
      change dist (down y (y (Fin.last (n+1)))) y < _
      rw [resetFrame_normal_dist]
      exact hy.trans_le (mul_le_mul_of_nonneg_left (resetOctadicCube_wall_le (Nat.succ_pos n) y hu) hb.le)
    obtain ⟨k,hk⟩ : ∃ k, s.1.2.1 = k+1 := by
      have h := s.2.1.1
      exact ⟨s.1.2.1-1, by omega⟩
    have hMax : ResetOctadicMaximal
        (resetOctadicClearance c.patchᶜ P c.pose (IsometryEquiv.refl _))
          A minLevel (k+1) s.1.2.2 := hk ▸ s.2
    have hu' : u ∈ resetOctadicCube (k+1) s.1.2.2 := hk ▸ hu
    have hkLevel : minLevel ≤ k := by have h := s.2.1.1; omega
    have hReject := hMax.clearance_lt_of_rejected_parent hkLevel hu'
    rw [← hk] at hReject
    have hRefl (z : E) : (IsometryEquiv.refl E).symm z = z := rfl
    simp only [resetOctadicClearance, hRefl] at hReject
    change min (infDist u c.patchᶜ) (resetWall P p) < C*s.width at hReject
    rcases min_lt_iff.mp hReject with hBad | hWall
    · have hProper : c.patch ≠ univ := nonempty_compl.mp c.patch_compl_nonempty
      obtain ⟨v,hv,hvd⟩ := exists_mem_frontier_infDist_compl_eq_dist huPatch hProper
      let q := c.pose (resetFrameBasePoint v)
      have hpqd : dist p q = dist u v := by
        rw [c.pose.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
        simp [resetFrameBasePoint]
      have hpq : dist p q < C*s.width := by rwa [hpqd, ← hvd]
      have hqObs : q ∈ terminalRootObservation n η := by
        have he := root_subset_terminalRootRadius hη hpR
        change dist q center < R+1
        have ht := dist_triangle q p center
        rw [dist_comm q p] at ht
        have he' : dist p center < R := he
        linarith [hpq.trans hSmall]
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hChartEdge s.1.1 v hv hqObs)
      refine ⟨.inl j,q,hj,?_⟩
      calc
        dist (c.pose y) q ≤ dist (c.pose y) p + dist p q := dist_triangle ..
        _ < (b+C)*s.width := by rw [add_mul]; exact add_lt_add hDist hpq
        _ ≤ L*s.width := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          exact (show b+C ≤ b+(1+B)*C by nlinarith [mul_nonneg hB hC.le]).trans (le_max_right _ _)
    · have hBaseCompl : Pᶜ.Nonempty :=
        ⟨0, fun h => by simpa using (h (0 : Fin (n+1))).1⟩
      obtain ⟨i,e,hTube⟩ := thin_parent_wall_near_affine_cut terminalBase_eq_rootCube
        hBaseCompl hB (terminalFoot_closedThin hB hpBase hpThin) hWall
      let j : J := .inr (i,e)
      have hNonempty : (polyhedralTerminalEdge T j).points.Nonempty := by
        refine ⟨(polyhedralTerminalEdge T j).anchor,?_⟩
        change (polyhedralTerminalEdge T j).anchor - (polyhedralTerminalEdge T j).anchor ∈
          (polyhedralTerminalEdge T j).direction
        rw [sub_self]
        exact Submodule.zero_mem _
      obtain ⟨q,hq,hpq⟩ := (infDist_lt_iff hNonempty).mp hTube
      refine ⟨j,q,hq,?_⟩
      calc
        dist (c.pose y) q ≤ dist (c.pose y) p + dist p q := dist_triangle ..
        _ < (b+(1+B)*C)*s.width := by
          rw [add_mul,mul_assoc]
          exact add_lt_add hDist hpq
        _ ≤ L*s.width := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
  · apply hCoarse
    exact (le_of_not_gt hSmall).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)


/-- The sign-cell atlas is a special case of the patch-edge estimate. -/
theorem terminalSupport_near_actual_edge {ι : Type*} [Finite ι]
    {T : ι → TerminalAffineTest ((n+1)+1)} {F : Set E} {A B b η : ℝ} {minLevel : ℕ}
    {chart : TerminalFacetIndex T F (terminalRootObservation n η) → TiltedTerminalChart (n+1)}
    (hA : 0 < A) (hB : 0 ≤ B) (hb : 0 < b) (hBη : B < η)
    (hSig : TerminalSignRealization T F) (hF : IsOpen F)
    (hChart : ∀ c, (chart c).physicalPatch =
      {z ∈ terminalRootObservation n η | ∀ i, (T i).sign z = c.1 i})
    (hMark : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hThin : ∀ x ∈ frontier F, |x (Fin.last (n+1))| ≤ B*resetWall P x)
    (hSupport : ∀ s : TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel,
      s.support b ⊆ resetDoublePyramid P η) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (s : TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel) x,
        x ∈ s.support b → ∃ q z, z ∈ (polyhedralTerminalEdge T q).points ∧
          dist x z < L*s.width :=
  terminalSupport_near_patch_edge hA hB hb hBη
    (fun c _ hv hW ↦ terminalFacet_relativeBoundary_subset_seams hSig hF c (chart c) (hChart c) hv hW)
    hMark hThin hSupport

/-- Simultaneous fixed prototype, packing, signed apertures and countable
coverage cuts on a single atlas of the actual world cap. -/
theorem exists_g26WorldCap_fixedTerminalPacking
    (D : Set E) {A B U b η : ℝ} (minLevel : ℕ)
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hb : 0 < b) (hBη : B < η)
    (hFit : b ≤ ((η-B)/(1+η))*A) (hDisk : (1+2*U)*(2*b) ≤ A)
    (hUniform : UniformPhaseModel (upperHalfSpace (n+1) ∪ g26CenteredCap D B) U)
    (hAffine : FiniteAffineSet (upperHalfSpace (n+1) ∪ g26WorldCap D B)) :
    let F := upperHalfSpace (n+1) ∪ g26WorldCap D B
    let W := terminalRootObservation n η
    ∃ m : ℕ, ∃ T : Fin m → TerminalAffineTest ((n+1)+1),
      ∃ chart : TerminalFacetIndex T F W → TiltedTerminalChart (n+1),
        let J := TiltedTerminalSite chart P (IsometryEquiv.refl _) A minLevel
        (∀ c, (chart c).InsidePositive F) ∧
        Pairwise (fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch) ∧
        (∀ s : J, (fun z => s.centralCenter+s.width • s.centralTurn z) ''
          resetDoublePyramid (terminalUnitBase (n+1)) b = s.support b) ∧
        (∀ s : J, s.support b ⊆ resetDoublePyramid P η) ∧
        Pairwise (fun s t : J => Disjoint (s.support b) (t.support b)) ∧
        (∀ (s : J) z, z ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
          (s.centralCenter+s.width • s.centralTurn z ∈ F ↔ z ∈ upperHalfSpace (n+1))) ∧
        ((frontier F ∩ resetDoublePyramid P η) \ (⋃ s : J, s.support b) ⊆
          tiltedTerminalCuts chart (terminalSeam T)) ∧
        ∃ L : ℝ, 0 < L ∧
          ∃ proto : FixedTerminalPrototype (n+1) J (TerminalSeamIndex T ⊕ (Fin (n+1) × Bool)) L,
            (∀ s, proto.support s = s.support b) ∧ (∀ s, proto.side s = s.width) ∧
            Nonempty (FixedTerminalFacePacking proto (TerminalFacetIndex T F W)) := by
  intro F W
  have hη := hB.trans_lt hBη
  have hWorld : UniformPhaseModel F U := g26WorldCap_phase hUniform
  have hC : HasExteriorCorkscrews F :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (by positivity) hWorld.corkscrews
  obtain ⟨m,T,hSig⟩ := hAffine.exists_terminalSignRealization
  obtain ⟨chart,hBdd,hCells,hChartDis,hCover,hInterior⟩ :=
    exists_tiltedTerminal_atlas (Nat.succ_pos n) hSig hWorld.isOpen hC
      (show IsOpen W from isOpen_ball) (show Bornology.IsBounded W from isBounded_ball)
  have hSign (c) : (chart c).InsidePositive F := by
    obtain ⟨S,hS,hPS,hHalf⟩ := hInterior c
    exact (chart c).insidePositive_of_open_neighborhood hS hPS hHalf
  obtain ⟨hMount,hInside,hDis,hFlat⟩ :=
    g26WorldCap_signedTerminalGeometry (chart := chart) (minLevel := minLevel) D
      hA hB hU hb hη.le hBη hFit hDisk hUniform hSign hChartDis
  have hRB : resetDoublePyramid P η ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hh := resetDoublePyramid_subset_resetWallCylinder P (IsometryEquiv.refl _) η
    change id '' resetDoublePyramid P η ⊆ resetWallCylinder P (IsometryEquiv.refl _) at hh
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hh
  obtain ⟨L,hL,hNear⟩ := terminalSupport_near_actual_edge hA hB hb hBη hSig hWorld.isOpen
    hCells (fun c => (hSign c).frontier) (fun _ => frontier_g26WorldCap_thin D hB hWorld.isOpen) hInside
  obtain ⟨proto,hProtoS,hProtoW,hPacking⟩ := TiltedTerminalSite.exists_fixedTerminalFacePacking
    (Nat.succ_pos n) hA hb hBdd (polyhedralTerminalEdge T) (fun s => (hInside s).trans hRB) hNear hDis
  refine ⟨m,T,chart,hSign,hChartDis,hMount,hInside,hDis,hFlat,?_,L,hL,
    proto,hProtoS,hProtoW,hPacking⟩
  exact TiltedTerminalSite.frozen_uncovered_subset_cuts (terminalSeam T)
    (Nat.succ_pos n) hA hb (tiltedTerminal_marking_of_atlas (root_subset_terminalRootObservation hη) hCover)

end

end ABG5
