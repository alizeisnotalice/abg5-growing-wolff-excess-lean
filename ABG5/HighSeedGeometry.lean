module

public import ABG5.OctadicMarkedCutoff
public import ABG5.HighSeedReference
public import ABG4.MixedHighGridCoupling
public import ABG4.MixedOutwardPhaseModels
public import ABG4.MixedChildCoverage

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.MixedPhaseGeometry ABG4.OrganizedSites ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.SixFaces Harmonic Filter Metric Set
open scoped Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

theorem resetSide_eq_scale (m : ℕ) : resetOctadicSide m = octadicScale m := by
  rw [resetOctadicSide, octadicScale, inv_pow]

private theorem scale_le_iff {m n : ℕ} : octadicScale m ≤ octadicScale n ↔ n ≤ m := by
  rw [octadicScale,octadicScale,inv_le_inv₀ (by positivity) (by positivity)]
  exact (pow_right_strictMono₀ (show (1:ℝ) < 8 by norm_num)).le_iff_le

theorem cap_at_index (B : GeneratorBounds t) (w : List (HighLabel t)) :
    siteCap 1 (positiveProfile B) ((tree t 1).site ((highRules t).index (highAddress w))) =
      (motion B).piece () w := by
  rw [piece_eq_chart, siteCap]
  change ((layout (NodeHeight t) 1).numbered.site ((highRules t).index (highAddress w))).placement.chart '' _ = _
  rw [sitePlacement_eq_wordPlacement, profile_one]

private theorem stage_eq_union (B : GeneratorBounds t) (k : ℕ) :
    stage B 1 k = upperHalfSpace 2 ∪
      ⋃ j ∈ {j : ℕ | j < k}, siteCap 1 (positiveProfile B) ((tree t 1).site j) := by
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq]
  induction k with
  | zero =>
    rw [show stage B 1 0 = upperHalfSpace 2 from fluidStage_zero ..]
    simp
  | succ k ih =>
    rw [show stage B 1 (k+1) = stage B 1 k ∪
      siteCap 1 (positiveProfile B) ((tree t 1).site k) from fluidStage_succ .., mem_union, ih]
    constructor
    · rintro ((hx | ⟨j,hj,hx⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨j,by omega,hx⟩
      · exact Or.inr ⟨k,by omega,hx⟩
    · rintro (hx | ⟨j,hj,hx⟩)
      · exact Or.inl (Or.inl hx)
      · rcases (show j < k ∨ j = k by omega) with hj | rfl
        · exact Or.inl (Or.inr ⟨j,hj,hx⟩)
        · exact Or.inr hx

/-- The retained physical previous stage in ABG4 is exactly the ABG5
word-width cutoff. The shift by one accounts for the unmodified plane at
index zero in the stage-grid convention. -/
theorem widthCutoff_eq_preGridStage (B : GeneratorBounds t) (m : ℕ) :
    (motion B).widthCutoff () m = MixedHighGridCoupling.preGridStage B (m+1) := by
  change _ = stage B 1 (cutoff t 1 m)
  ext x
  rw [(motion B).mem_widthCutoff_iff, stage_eq_union]
  have hr (w : List (HighLabel t)) :
      (highRules t).index (highAddress w) < cutoff t 1 m ↔
        resetOctadicSide m ≤ (motion B).siteWidth () w := by
    rw [cutoff_spec, width_eq_octadicScale, resetSide_eq_scale, scale_le_iff]
    rw [show exponent t 1 ((highRules t).index (highAddress w)) = level (highAddress w).val
      from ((layout (NodeHeight t) 1).site_metrics (highAddress w)).1]
  simp only [show (motion B).base = upperHalfSpace 2 from rfl, mem_union, mem_iUnion, mem_ofPred_eq]
  apply or_congr_right
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨_, (hr w).mpr hw, cap_at_index B w ▸ hx⟩
  · rintro ⟨j,hj,hx⟩
    obtain ⟨w,hw⟩ := highAddress_surjective ((highRules t).enumeration j)
    have he : (highRules t).index (highAddress w) = j := by rw [hw, Rules.index_enumeration]
    refine ⟨w, (hr w).mp (he.symm ▸ hj), ?_⟩
    rwa [← cap_at_index, he]

theorem finite_outward_models (B : GeneratorBounds t) (k : ℕ) :
    OutwardPhaseModels 2 8 4096 (64*smallError) (stage B 1 k) := by
  have hupper : upperHalfSpace 2 ⊆ stage B 1 k := subset_union_left
  refine ⟨⟨⟨horizontalLayer 1 0,hupper (by norm_num [upperHalfSpace, planarHeight])⟩,
    fluidStage_preconnected 1 (positiveProfile B) (tree t 1).site (actual_stage_flat B 1) k⟩,
    hupper, ?_, ?_⟩
  · exact ⟨-(1/10:ℝ),horizontalRoot_bounded_below
      (graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
        (facetIncidence B 1).inside_root k)⟩
  · intro z hz r hr
    have hr' : 0 < 64*r := by positivity
    obtain ⟨M⟩ :=
      finite_stage_bilateral_graph B 1 (profileSlope_of_generatorBounds B 1) k hz hr'
    have hc := M.uniformEpigraph_compare hr'
    have hb : ball z (4096*r) ⊆ ball z (80*(64*r)) := ball_subset_ball (by linarith)
    have he : smallError*(64*r) = (64*smallError)*r := by ring
    rw [he] at hc
    exact ⟨signedModel M.graph 1,M.graph.uniformEpigraph,
      ⟨fun x hx => hc.fluid x (hb hx),fun x hx => hc.fluid_rev x (hb hx),
        fun x hx => hc.solid x (hb hx),fun x hx => hc.solid_rev x (hb hx)⟩⟩

theorem low_part_in_thin_root (B : GeneratorBounds t) :
    (motion B).fluid () \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 (1/10) := by
  intro x hx
  have hz : x.ofLp 2 ≤ 0 := le_of_not_gt hx.2
  have hU := hx.1
  rw [fluid_eq_highGraft, ← suffixRoot_zero_eq_mixedRoot B 1] at hU
  have hg : x ∈ MixedPrefixGeometry.suffixGraft B 1 0 := hU.resolve_left hx.2
  have hthin := MixedPrefixGeometry.suffix_graft_negative_halfPyramid B 1 0 hg hz
  intro j
  have h := hthin j
  change |x.ofLp 2| < (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|) at h
  constructor
  · simp only [pyramidWallGap, PiLp.zero_apply, sub_zero]
    change 0 ≤ (1/2:ℝ)-|x.ofLp j.castSucc|
    linarith [abs_nonneg (x.ofLp 2)]
  · simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero]
    change |x.ofLp 2| ≤ (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|)
    exact h.le

theorem wall_depth (B : GeneratorBounds t) :
    ∀ x ∈ (motion B).fluid (), -(1/10)*infDist (dropLast x) (sweepUnitBase 2)ᶜ ≤ planarHeight x := by
  intro x hx
  by_cases hz : x ∈ upperHalfSpace 2
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) infDist_nonneg).trans
      (show 0 < planarHeight x from hz).le
  · exact depth_of_mem_closedThinPyramid_unit (by decide) (by norm_num)
      (low_part_in_thin_root B ⟨hx,hz⟩)

theorem compact_perturbation (B : GeneratorBounds t) :
    IsCompact (closure ((motion B).fluid () \ upperHalfSpace 2)) := by
  have h := (low_part_in_thin_root B).trans
    (closedThinPyramid_subset_ball (o := (0 : Ambient 3)) (by decide) (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) ≤ 1/10))
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_ball.subset h).closure

/-- The actual pure-high old fluid and all of its exact finite width
cutoffs provide a common uniform first-macrocell predecessor. -/
theorem exists_sweepPredecessorGeometry (B : GeneratorBounds t) :
    ∃ K ≥ (3:ℝ), SweepPredecessorGeometry (motion B) () K (1/10) := by
  obtain ⟨K,hK,hUniform⟩ := uniformPhaseModel_of_outward_models 2
    phase_constants.1 phase_constants.2.1 phase_constants.2.2.1 phase_constants.2.2.2
  refine ⟨max 3 K, le_max_left _ _, ⟨subset_rfl, wall_depth B, ?_⟩⟩
  intro m
  have hPhase := finite_outward_models B (cutoff t 1 m)
  have hStage : IsOpen (stage B 1 (cutoff t 1 m)) :=
    fluidStage_open 1 (positiveProfile B) (tree t 1).site _
  rw [widthCutoff_eq_preGridStage]
  change UniformPhaseModel (stage B 1 (cutoff t 1 m)) (max 3 K)
  exact UniformPhaseModel.mono_constant (zero_lt_one.trans_le hK) (le_max_right _ _) (hUniform hStage hPhase)

end
end ABG5.HighSeedReference
