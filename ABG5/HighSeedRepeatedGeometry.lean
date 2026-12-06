module

public import ABG5.HighSeedTunableCollarWitness
public import ABG5.InitialMacrocellGain
public import ABG5.OctadicResetDisplacement

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Pointwise

noncomputable section

variable {I : Type*}

/-- Data on the actual word motion. Every descendant belongs to its
first-generation support by the marked cutoff layout. -/
structure InitialMarkedRepeat (F : Set (Ambient 3)) (G : ResetMotion 3 Unit I)
    (b η r : ℝ) where
  layout : MarkedCutoffLayout G ()
  base_eq : G.base = upperHalfSpace 2
  frozen_eq : G.base ∪ G.piece () [] = F
  clearance : I → ℝ
  clearance_pos : ∀ i, 0 < clearance i
  face : ∀ i, MarkedResetFace F (G.siteWidth () [i] • sweepUnitBase 2)
    (G.placedWordPose () [i]) (G.siteWidth () [i]) (clearance i)
  bound : ∀ i, G.siteWidth () [i] ≤ r
  support_eq : ∀ i, layout.support [i] =
    G.placedWordPose () [i] '' resetDoublePyramid (G.siteWidth () [i] • sweepUnitBase 2) b
  support_thin : ∀ i, layout.support [i] ⊆ closedThinPyramid 0 1 η

namespace InitialMarkedRepeat

/-- Reuse the exact normalized first-level support theorem to build the
comparison data from the physical tilted site markings. -/
def of_unit_marks {F : Set (Ambient 3)} (G : ResetMotion 3 Unit I)
    (hBase : G.base = upperHalfSpace 2) (hFrozen : G.base ∪ G.piece () [] = F)
    (h : ∀ i, 0 < G.ratio () i) {A clearance K b η₀ η r : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hηb : η < b) (hη₀ : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ clearance)
    (hK : 0 < K) (hClear : 0 < clearance) (hF : UniformPhaseModel F K)
    (hPiece : G.piece () [] ⊆ resetDoublePyramid (sweepUnitBase 2) b)
    (marks : ∀ i, UnitResetSiteMarking G () i A clearance b η₀)
    (hWidth : ∀ i, G.siteWidth () [i] ≤ r)
    (hFeet : ∀ i j, i ≠ j → ∀ u v,
      dropLast u ∈ G.siteWidth () [i] • sweepUnitBase 2 →
      dropLast v ∈ G.siteWidth () [j] • sweepUnitBase 2 →
      G.placedWordPose () [i] (resetFrameFoot u) ≠ G.placedWordPose () [j] (resetFrameFoot v)) :
    InitialMarkedRepeat F G b η r := by
  obtain ⟨hInside,hDisjoint,hFlat,hThin⟩ := G.firstLevel_unitSites_of_marks () hBase h
    hb hη hηb hη₀ hFit hDisk hK (hFrozen.symm ▸ hF) marks hFeet
  let P := resetDoublePyramid (sweepUnitBase 2) b
  refine {
    layout := G.markedCutoffLayout_of_normalized_sites () h P hPiece hInside hDisjoint hFlat
    base_eq := hBase
    frozen_eq := hFrozen
    clearance := fun _ => clearance
    clearance_pos := fun _ => hClear
    face := fun i => hFrozen ▸ (marks i).disk
    bound := hWidth
    support_eq := ?_
    support_thin := hThin }
  intro i
  exact G.placedWord_unitSupport_eq () h [i] b

variable {F : Set (Ambient 3)} {G : ResetMotion 3 Unit I} {b η r : ℝ}
  (P : InitialMarkedRepeat F G b η r)
include P

theorem frozen_subset_fluid : F ⊆ G.fluid () := by
  rw [← P.frozen_eq, G.fluid_eq_motionDomain]
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (mem_iUnion_of_mem [] hx)

theorem extra_subset_supports : G.fluid () \ F ⊆ ⋃ i, P.layout.support [i] := by
  intro x hx
  have hxU := hx.1
  rw [G.fluid_eq_motionDomain] at hxU
  rcases hxU with hh | hh
  · exact (hx.2 (P.frozen_eq ▸ Or.inl hh)).elim
  obtain ⟨w,hw⟩ := mem_iUnion.mp hh
  change x ∈ G.piece () w at hw
  cases w with
  | nil => exact (hx.2 (P.frozen_eq ▸ Or.inr hw)).elim
  | cons i v =>
    have hPre : [i] <+: i::v := ⟨v,rfl⟩
    exact mem_iUnion_of_mem i (P.layout.support_mono_prefix hPre (P.layout.piece_supported _ hw))

theorem frontier_shadow (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∀ x ∈ G.fluid (), ∃ y ∈ closure F, dist y x ≤ b*r := by
  apply frontier_shadow_of_marked_reset_cover
    (Q := fun i => G.siteWidth () [i] • sweepUnitBase 2)
    (pose := fun i => G.placedWordPose () [i]) (side := fun i => G.siteWidth () [i])
    (clearance := P.clearance) hb hr P.clearance_pos P.bound P.face
  simpa only [← P.support_eq] using P.extra_subset_supports

theorem fluid_thin (hFrozen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    G.fluid () \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η := by
  apply P.layout.nonpositive_fluid_subset_thin_root P.base_eq _ P.support_thin
  exact (sdiff_subset_sdiff_left (show G.piece () [] ⊆ F by rw [← P.frozen_eq]; exact subset_union_right)).trans
    hFrozen

theorem fluid_upper : upperHalfSpace 2 ⊆ G.fluid () := by
  apply Subset.trans _ P.frozen_subset_fluid
  rw [← P.frozen_eq, P.base_eq]
  exact subset_union_left

theorem fluid_floor (hη : 0 ≤ η) (hFrozen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    ∀ z ∈ G.fluid (), -(η/2) ≤ planarHeight z := by
  intro z hz
  by_cases h : z ∈ upperHalfSpace 2
  · linarith [(show 0 < planarHeight z from h)]
  · have ht := (P.fluid_thin hFrozen ⟨hz,h⟩ (0 : Fin 2)).2
    simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero] at ht
    change |planarHeight z| ≤ η*(1/2 - |z (0 : Fin 2).castSucc|) at ht
    have hm := mul_nonneg hη (abs_nonneg (z (0 : Fin 2).castSucc))
    linarith [neg_abs_le (planarHeight z)]

theorem fluid_compact_perturbation (hη : 0 ≤ η)
    (hFrozen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    IsCompact (closure (G.fluid () \ upperHalfSpace 2)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_ball.subset ((P.fluid_thin hFrozen).trans
      (closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1) hη))).closure

theorem perturbation_in_aperture (hη : 0 ≤ η) {bRoot : ℝ} (hηb : η < bRoot)
    (hFrozen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    G.fluid () \ upperHalfSpace 2 ⊆ rootDoublePyramid 0 1 bRoot := by
  intro z hz
  have ht := P.fluid_thin hFrozen hz
  have hDepth x (hx : x ∈ G.fluid ()) :
      -η * infDist (dropLast x) (sweepUnitBase 2)ᶜ ≤ planarHeight x := by
    by_cases h : x ∈ upperHalfSpace 2
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) infDist_nonneg).trans
        (show 0 < planarHeight x from h).le
    · exact depth_of_mem_closedThinPyramid_unit (by decide : 0 < 2) hη (P.fluid_thin hFrozen ⟨hx,h⟩)
  have hFoot := sweep_nonpositive_mem_unitBase (G.open_fluid ()) hDepth hz.1 (le_of_not_gt hz.2)
  intro k
  have hGap : 0 < pyramidWallGap (0 : Ambient 3) 1 k z := by
    have h : |z k.castSucc| < 1/2 := hFoot k
    simpa only [pyramidWallGap, PiLp.zero_apply, sub_zero] using sub_pos.mpr h
  exact (ht k).2.trans_lt (mul_lt_mul_of_pos_right hηb hGap)

theorem frontier_carrier (hη : 0 ≤ η) {bRoot : ℝ} (hηb : η < bRoot)
    (hFrozen : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    frontier (G.fluid ()) ⊆ rootDoublePyramid 0 1 bRoot ∪ {x | planarHeight x = 0} := by
  intro x hx
  have hOpen := G.open_fluid ()
  have hNonpos : planarHeight x ≤ 0 := le_of_not_gt fun h =>
    hx.2 (hOpen.interior_eq.symm ▸ P.fluid_upper h)
  rcases hNonpos.eq_or_lt with he | hl
  · exact Or.inr he
  · apply Or.inl
    have hDiff : x ∈ closure (G.fluid () \ upperHalfSpace 2) := by
      have hxcl := frontier_subset_closure hx
      rw [_root_.mem_closure_iff] at hxcl ⊢
      intro U hU hxU
      let V := {y : Ambient 3 | planarHeight y < 0}
      have hv : IsOpen V := isOpen_lt continuous_planarHeight continuous_const
      obtain ⟨y,hy,hd⟩ := hxcl (U ∩ V) (hU.inter hv) ⟨hxU,hl⟩
      exact ⟨y,hy.1,hd,not_lt_of_ge (show planarHeight y < 0 from hy.2).le⟩
    have ht := closure_minimal (P.fluid_thin hFrozen) (isClosed_closedThinPyramid 0 1 η) hDiff
    intro k
    have hh := (ht k).2
    have hAbs : pyramidHeight (0 : Ambient 3) x = -planarHeight x := by
      simp only [pyramidHeight, PiLp.zero_apply, sub_zero, planarHeight]
      exact abs_of_nonpos hl.le
    have hg : 0 < pyramidWallGap (0 : Ambient 3) 1 k x := by
      by_contra! h
      rw [hAbs] at hh
      linarith [mul_nonpos_of_nonneg_of_nonpos hη h]
    exact hh.trans_lt (mul_lt_mul_of_pos_right hηb hg)

end InitialMarkedRepeat

/-- Actual Brownian continuation through repeated roots with varying
frozen and repeated domains. The first-level marked disks control the
entire descendant shadow at the octadic input pitch. -/
theorem exists_initial_marked_repeat_displacement {a b L : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hL : 0 < L) :
    ∃ e : ℕ → ENNReal, Tendsto e atTop (𝓝 0) ∧
      ∀ {I : ℕ → Type*} (F : ℕ → Set (Ambient 3)) (G : (m : ℕ) → ResetMotion 3 Unit (I m))
        (hF : ∀ m, IsOpen (F m)) {η : ℝ} (_hη : 0 ≤ η)
        (_P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m))
        (_hThin : ∀ m, F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
        (_hCork : ∀ m, TwoSidedPhaseBalls (F m) a),
        ∀ᶠ m in atTop, ∀ᵐ x ∂planarEntranceMeasure (hF m),
          harmonicMeasure ((G m).fluid ()) x {y | octadicCoarseSide L m < dist y x} ≤ e m := by
  obtain ⟨W,hW,θ,_,hθ,hShell⟩ := exists_planar_cutoff_displacement (n := 2)
    (show 0 < a/2 by positivity)
  let A := 1+2*b/a
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨count,hCount,hMesh⟩ := exists_octadic_shell_counts (A := A) hL hW
  refine ⟨fun m => θ^count m,(ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hCount,?_⟩
  intro I F G hF η hη P hThin hCork
  filter_upwards [hMesh] with m hm
  let r₀ := L⁻¹*resetOctadicSide m
  have h₀ : 0 < r₀ := by positivity [resetOctadicSide_pos m]
  let r := A*r₀
  have hr := mul_pos hA h₀
  have hShadow : b*r₀ ≤ a*r/2 := by
    have he : a*A = a+2*b := by dsimp [A]; field_simp
    dsimp [r]
    nlinarith only [congrArg (fun x : ℝ => x*r₀) he, mul_nonneg ha.le h₀.le]
  have hUpper : upperHalfSpace 2 ⊆ F m := by
    rw [← (P m).frozen_eq, (P m).base_eq]
    exact subset_union_left
  have hFloor := (P m).fluid_floor hη (hThin m)
  have hFloorF z (hz : z ∈ F m) := hFloor z ((P m).frozen_subset_fluid hz)
  have hfin : FiniteExits ((G m).fluid ()) := finiteExits_of_lower_coordinate (Fin.last 2) hFloor
  have h := hShell (hF m) ((G m).open_fluid ()) hUpper hFloorF hfin (B := univ)
    (count m) hr hm ?_
  · exact h.mono (fun _ hx => hx (mem_univ _))
  intro x hx _ _
  apply hole_scales_of_shadow ha.le hr.le hW.le _ _ hShadow ((P m).frontier_shadow hb h₀.le)
  intro j hj
  have hR : 0 < r*W^j := mul_pos hr (pow_pos (zero_lt_one.trans hW) j)
  obtain ⟨p,z,hp,hz⟩ := hCork m x hx _ hR
  have hzCenter : z ∈ ball z (a*(r*W^j)) := mem_ball_self (mul_pos ha hR)
  refine ⟨z,(mem_ball.mp (hz hzCenter).2).le,?_⟩
  exact hz.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))

end
end ABG5.HighSeedReference
