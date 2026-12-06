module

public import ABG5.AttenuationFirstGeneration

/-! The fixed central prototype's signed geometry on its actual marked tilted terminals. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric
open scoped Pointwise

noncomputable section

namespace TiltedTerminalSite

variable {d : ℕ} {C Edges : Type*} {chart : C → TiltedTerminalChart d}
    {A : ℝ} {minLevel : ℕ}

local notation "Sites" => TiltedTerminalSite chart (frameUnitOpenCube d) (IsometryEquiv.refl _) A minLevel

/-- The physical center of the literal terminal cube on the marked
tilted face. -/
def centralCenter (s : Sites) : Ambient (d+1) :=
  (chart s.1.1).pose (resetFrameBasePoint (terminalSiteCenter s.1.2.1 s.1.2.2))

/-- The original tilted face's inside-positive orientation. -/
def centralTurn (s : Sites) : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1) :=
  (chart s.1.1).pose.toRealAffineIsometryEquiv.linearIsometryEquiv

theorem centralPlacement_support (s : Sites) (b : ℝ) :
    (fun z ↦ s.centralCenter+s.width • s.centralTurn z) ''
      resetDoublePyramid (terminalUnitBase d) b = s.support b := by
  have hMap : (fun z ↦ s.centralCenter+s.width • s.centralTurn z) =
      (fun z ↦ (chart s.1.1).pose
        (resetFrameBasePoint (terminalSiteCenter s.1.2.1 s.1.2.2) + s.width • z)) :=
    funext fun z ↦ (terminalSitePlacement_eq_affine (chart s.1.1).pose s.1.2.1 s.1.2.2 z).symm
  rw [hMap]
  exact image_terminalUnitPyramid _ _ _ _

/-- The normalized first-level signs follow from the boundary disks and
an arbitrarily short inward normal ray at each marked foot. -/
theorem centralPlacement_flat_of_inward (s : Sites)
    {F : Set (Ambient (d+1))} (hd : 0 < d) {K b : ℝ} (hK : 0 < K) (hb : 0 < b)
    (hF : UniformPhaseModel F K) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hSide : ∀ z, dropLast z ∈ resetOctadicCube s.1.2.1 s.1.2.2 →
      ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, (chart s.1.1).pose (down (resetFrameFoot z) (-t)) ∈ F)
    (u : Ambient (d+1)) (hu : u ∈ resetDoublePyramid (sweepUnitBase d) b) :
    s.centralCenter+s.width • s.centralTurn u ∈ F ↔ u ∈ upperHalfSpace d := by
  let e := (chart s.1.1).pose
  let z := resetFrameBasePoint (terminalSiteCenter s.1.2.1 s.1.2.2)+s.width • u
  have hP : e z = s.centralCenter+s.width • s.centralTurn u :=
    terminalSitePlacement_eq_affine e s.1.2.1 s.1.2.2 u
  have hz : z ∈ resetDoublePyramid (resetOctadicCube s.1.2.1 s.1.2.2) b := by
    have hMem : e z ∈ s.support b := by
      rw [← s.centralPlacement_support b, hP, terminalUnitBase_eq_sweepUnitBase]
      exact ⟨u,hu,rfl⟩
    change e z ∈ e '' _ at hMem
    exact e.injective.mem_set_image.mp hMem
  have hs : 0 < s.width := resetOctadicSide_pos _
  have hBS := mul_pos hb hs
  have hbr : b*s.width ≤ 2*b*s.width := by nlinarith
  have hR : (1+2*K)*(2*b*s.width) ≤ A*s.width := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hDisk hs.le
  have hSide' (v : Ambient (d+1)) (hv : dropLast v ∈ resetOctadicCube s.1.2.1 s.1.2.2) :
      ∃ w ∈ ball (e (resetFrameFoot v)) (2*b*s.width), w ∈ F ∧ 0 < resetFrameHeight e w := by
    let p := resetFrameFoot v
    obtain ⟨δ,hδ,hRay⟩ := hSide v hv
    let t := min (δ/2) (b*s.width)
    have hT : 0 < t := lt_min (by positivity) hBS
    have hTδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have hTR : t < 2*b*s.width := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨e (down p (-t)),?_,hRay t ⟨hT,hTδ⟩,?_⟩
    · rw [mem_ball,e.dist_eq,resetFrame_normal_dist,abs_neg,abs_of_pos hT]
      exact hTR
    · simpa only [resetFrameHeight_pose,down_last,p,resetFrameFoot_height,zero_sub,neg_neg] using hT
  rw [← hP,(s.markedFace hd hPatch).pyramid_flat hF hK hb hbr hR hSide' z hz]
  have hZ : z (Fin.last d) = s.width*u (Fin.last d) := by
    simpa only [resetFrameHeight_pose,z,TiltedTerminalSite.width] using
      resetFrameHeight_terminalSitePlacement e s.1.2.1 s.1.2.2 u
  change 0 < z (Fin.last d) ↔ 0 < u (Fin.last d)
  rw [hZ,mul_pos_iff_of_pos_left hs]

/-- The original marked sites meet all of the central hypotheses of the
varying first-generation proof. The same numerical disk clearance
controls containment, separation, and the positive side. -/
theorem centralPlacement_geometry_of_inward
    {F : Set (Ambient (d+1))} (hd : 0 < d) (hA : 0 < A)
    {K b η₀ η : ℝ} (hK : 0 < K) (hb : 0 < b) (hη : 0 ≤ η) (hη₀ : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ A)
    (hF : UniformPhaseModel F K)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier F)
    (hThin : ∀ c z, z ∈ (chart c).physicalPatch →
      |z (Fin.last d)| ≤ η₀*resetWall (frameUnitOpenCube d) z)
    (hDis : Pairwise fun c c' ↦ Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    (hSide : ∀ c v, v ∈ (chart c).patch → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      (chart c).pose (down (resetFrameBasePoint v) (-t)) ∈ F) :
    (∀ s : Sites, (fun z ↦ s.centralCenter+s.width • s.centralTurn z) ''
      resetDoublePyramid (terminalUnitBase d) b = s.support b) ∧
    (∀ s : Sites, s.support b ⊆ resetDoublePyramid (frameUnitOpenCube d) η) ∧
    Pairwise (fun i j : Sites ↦ Disjoint (i.support b) (j.support b)) ∧
    (∀ (s : Sites) u, u ∈ resetDoublePyramid (sweepUnitBase d) b →
      (s.centralCenter+s.width • s.centralTurn u ∈ F ↔ u ∈ upperHalfSpace d)) := by
  refine ⟨fun s ↦ s.centralPlacement_support b,?_,
    pairwiseDisjoint_support hd hA hF hK hb hDisk hPatch hDis,
    fun s ↦ s.centralPlacement_flat_of_inward hd hK hb hF hDisk hPatch ?_⟩
  · intro s
    have hSub := s.support_subset_root hd hA hPatch hb hη hη₀ hFit (hThin s.1.1)
    change s.support b ⊆ id '' resetDoublePyramid (frameUnitOpenCube d) η at hSub
    rwa [image_id] at hSub
  · intro z hz
    have hMem : dropLast z ∈ (chart s.1.1).patch := by
      have hClr := (s.2.1.2 _ hz).trans (min_le_left _ _)
      by_contra h
      rw [infDist_zero_of_mem h] at hClr
      exact (mul_pos hA (resetOctadicSide_pos _)).not_ge hClr
    simpa only [resetFrameBasePoint_drop_eq_foot] using
      hSide s.1.1 (dropLast z) hMem

end TiltedTerminalSite

end

end ABG5
