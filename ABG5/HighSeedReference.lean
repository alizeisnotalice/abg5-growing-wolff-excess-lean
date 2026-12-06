module

public import ABG4.MixedPhaseGeometry
public import ABG5.ResetMotionGeometry

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.OrganizedSites ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.RoundedGenerator
open ABG4.SixFaces Harmonic Filter Metric Set
open scoped Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

abbrev NodeHeight (t : Ambient 2 → ℝ) := roundedNodeHeight t

/-- The physical marks on the tilted high facets. The separate flat
catalog does not contain children of a pure-high address. -/
abbrev HighLabel (t : Ambient 2 → ℝ) :=
  {a : Label (count (NodeHeight t)) // (mark (NodeHeight t) a).high}

abbrev highRules (t : Ambient 2 → ℝ) := rules (NodeHeight t) 1

theorem high_allowed (w : Word (count (NodeHeight t))) (a : Label (count (NodeHeight t))) :
    (highRules t).allowed w a ↔ (mark (NodeHeight t) a).high := by
  change ((mark (NodeHeight t) a).high ↔ highLabel 1 w.length) ↔ _
  simp only [MixedPhaseGeometry.highLabel_one, iff_true]

theorem high_valid (w : Word (count (NodeHeight t))) :
    Valid (highRules t).allowed w ↔ ∀ a ∈ w, (mark (NodeHeight t) a).high := by
  induction w using List.reverseRecOn with
  | nil => simp [show Valid (highRules t).allowed [] from .root]
  | append_singleton w a ih =>
    rw [Valid.append_singleton_iff, ih, high_allowed]
    constructor
    · rintro ⟨hw,ha⟩ b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hw b hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ha
    · intro h
      exact ⟨fun b hb => h b (List.mem_append_left _ hb), h a (by simp)⟩

/-- Pure-high physical addresses and ordinary finite high-label words
are the same index set, including the empty root address. -/
def highAddress (w : List (HighLabel t)) : (highRules t).Address :=
  ⟨w.map Subtype.val, (high_valid _).mpr (by
    rintro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact a.property)⟩

theorem highAddress_surjective : Function.Surjective (highAddress (t := t)) := by
  intro w
  let h := (high_valid w.val).mp w.property
  refine ⟨w.val.attachWith _ h, Subtype.ext ?_⟩
  exact List.attachWith_map_subtype_val h

def addressEquiv : List (HighLabel t) ≃ (highRules t).Address :=
  Equiv.ofBijective highAddress ⟨fun _a _b e => List.map_injective_iff.mpr Subtype.val_injective
    (congrArg Subtype.val e), highAddress_surjective⟩

abbrev localPlacement (a : HighLabel t) := (mark (NodeHeight t) a.val).placement (NodeHeight t)

theorem profile_one (B : GeneratorBounds t) (j : ℕ) :
    profileAt 1 (positiveProfile B) j = positiveProfile B := by
  rw [profileAt, ite_eq_left (MixedPhaseGeometry.highLabel_one j)]

def localFacet (B : GeneratorBounds t) (a : HighLabel t) :
    LocalFacetGeometry (positiveProfile B) (localPlacement a) :=
  (profile_one B 0) ▸ (geometry B 1).facets (highRules t).root a.val
    ((high_allowed [] a.val).mpr a.property)

theorem pyramid_norm_le {x : Ambient 3} (hx : x ∈ horizontalPyramid) : ‖x‖ ≤ 2 := by
  have ha := hx (0 : Fin 2)
  have hb := hx (1 : Fin 2)
  change |x.ofLp 2| < (1/5)*(1/2-|x.ofLp 0|) at ha
  change |x.ofLp 2| < (1/5)*(1/2-|x.ofLp 1|) at hb
  have h0 : |x.ofLp 0| ≤ 1 := by linarith [abs_nonneg (x.ofLp 2)]
  have h1 : |x.ofLp 1| ≤ 1 := by linarith [abs_nonneg (x.ofLp 2)]
  have h2 : |x.ofLp 2| ≤ 1 := by linarith [abs_nonneg (x.ofLp 0)]
  have e0 := (sq_le_sq₀ (abs_nonneg (x.ofLp 0)) (by norm_num : (0:ℝ) ≤ 1)).mpr h0
  have e1 := (sq_le_sq₀ (abs_nonneg (x.ofLp 1)) (by norm_num : (0:ℝ) ≤ 1)).mpr h1
  have e2 := (sq_le_sq₀ (abs_nonneg (x.ofLp 2)) (by norm_num : (0:ℝ) ≤ 1)).mpr h2
  simp only [sq_abs] at e0 e1 e2
  have he : ‖x‖ ^ 2 = (x.ofLp 0)^2 + (x.ofLp 1)^2 + (x.ofLp 2)^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  nlinarith [norm_nonneg x]

private theorem zero_pyramid : (0 : Ambient 3) ∈ horizontalPyramid := by
  intro j
  norm_num

theorem placement_center_pyramid (B : GeneratorBounds t) (a : HighLabel t) :
    (localPlacement a).center ∈ horizontalPyramid := by
  apply (localFacet B a).nested
  refine ⟨0, zero_pyramid, ?_⟩
  change (localPlacement a).place 0 = _
  simp [OctadicPlacement.place]

theorem large_high_labels (u : ℝ) (hu : 0 < u) :
    {a : HighLabel t | u ≤ octadicScale (localPlacement a).exponent}.Finite := by
  have hpow : Tendsto (fun n : ℕ => octadicScale n) atTop (𝓝 0) := by
    simpa only [octadicScale, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8⁻¹) (by norm_num : (8:ℝ)⁻¹ < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hu))
  apply ((finite_words_bounded_level (count (NodeHeight t)) N).preimage
    (f := fun a : HighLabel t => [a.val]) (fun _ _ _ _ e => Subtype.ext (List.singleton_inj.mp e))).subset
  intro a ha
  have he : (localPlacement a).exponent = a.val.1+1 :=
    ((mark (NodeHeight t) a.val).placement_level _).trans (mark_level _ _)
  have hlt : (localPlacement a).exponent < N :=
    lt_of_not_ge fun h => (not_lt_of_ge ha) (hN _ h)
  simpa only [mem_ofPred_eq, mem_preimage, level_singleton, he] using hlt.le

def mountPoint : Ambient 3 := horizontalLayer (1/20) (0 : Ambient 2)

theorem mountPoint_oldFluid : mountPoint ∈ oldFluid := by
  constructor
  · intro j
    change |(horizontalLayer (1/20) (0 : Ambient 2)).ofLp (Fin.last 2)| <
      (1/5)*(1/2-|(horizontalLayer (1/20) (0 : Ambient 2)).ofLp j.castSucc|)
    rw [horizontalLayer_height]
    simp [horizontalLayer, Fin.snoc_castSucc, WithLp.ofLp_toLp]
    norm_num
  · change (0:ℝ) < 1/20
    norm_num

/-- The literal pure-high reset motion at its full amplitude, with
the original tilts, centers, widths and finished triangulated cap. -/
def motion (B : GeneratorBounds t) : ResetMotion 3 Unit (HighLabel t) where
  base := upperHalfSpace 2
  open_base := isOpen_upperHalfSpace _
  base_nonempty := ⟨mountPoint, mountPoint_oldFluid.2⟩
  prototype := graphCap (positiveProfile B)
  open_prototype := graphCap_open _
  amplitude := fun _ => 1
  continuous_amplitude := continuous_const
  amplitude_bounds := fun _ => ⟨zero_le_one, le_rfl⟩
  offset := fun _ a => (localPlacement a).center
  continuous_offset := fun _ => continuous_const
  turn := fun a => (localPlacement a).frame
  ratio := fun _ a => octadicScale (localPlacement a).exponent
  continuous_ratio := fun _ => continuous_const
  contraction := 1/8
  contraction_nonneg := by norm_num
  contraction_lt_one := by norm_num
  ratio_bounds := by
    intro _ a
    refine ⟨(octadicScale_pos _).le,?_⟩
    have he : (localPlacement a).exponent = a.val.1+1 :=
      ((mark (NodeHeight t) a.val).placement_level _).trans (mark_level _ _)
    rw [he, octadicScale_add]
    have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 8⁻¹) (by norm_num : (8:ℝ)⁻¹ ≤ 1) (n := a.val.1)
    have he : octadicScale 1 = (1:ℝ)/8 := by norm_num [octadicScale]
    rw [he]
    apply mul_le_of_le_one_left (by norm_num)
    simpa only [octadicScale, inv_pow] using h
  finite_large_labels := by
    intro u hu
    exact (large_high_labels (t := t) u hu).subset (fun _ ha => ha.choose_spec)
  offsetBound := 2
  offsetBound_nonneg := by norm_num
  offset_bound := fun _ a => pyramid_norm_le (placement_center_pyramid B a)
  prototypeRadius := 2
  prototypeRadius_nonneg := by norm_num
  prototype_bound := fun _ hx => pyramid_norm_le hx.1
  foot := fun _ => mountPoint
  heightBound := 4
  heightBound_nonneg := by norm_num
  foot_bound := by
    intro x hx
    calc
      dist x mountPoint ≤ dist x 0 + dist 0 mountPoint := dist_triangle _ _ _
      _ ≤ 2 + 2 := by
        simpa only [dist_zero_right, dist_zero_left] using
          (add_le_add (pyramid_norm_le hx.1) (pyramid_norm_le mountPoint_oldFluid.1))
      _ = 4 := by norm_num

theorem wordMap_eq_placement (B : GeneratorBounds t) (w : List (HighLabel t)) (x : Ambient 3) :
    (motion B).wordMap () w x = (wordPlacement (NodeHeight t) (highAddress w).val).place x := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    exact (OctadicPlacement.unit_chart_apply x).symm
  | append_singleton w a ih =>
    rw [ResetMotion.wordMap_append, ih]
    change _ = (wordPlacement (NodeHeight t) ((w ++ [a]).map Subtype.val)).place x
    rw [List.map_append, List.map_singleton, wordPlacement_extend, OctadicPlacement.child_place]
    rfl

theorem width_eq_octadicScale (B : GeneratorBounds t) (w : List (HighLabel t)) :
    (motion B).siteWidth () w = octadicScale (level (highAddress w).val) := by
  induction w using List.reverseRecOn with
  | nil => norm_num [octadicScale, highAddress]
  | append_singleton w a ih =>
    rw [ResetMotion.siteWidth_append, ih]
    change _ = octadicScale (level ((w ++ [a]).map Subtype.val))
    rw [List.map_append, List.map_singleton, level_append, level_singleton, octadicScale_add]
    congr 1
    simp only [ResetMotion.siteWidth_cons, ResetMotion.siteWidth_nil, mul_one]
    change octadicScale (localPlacement a).exponent = _
    rw [((mark (NodeHeight t) a.val).placement_level _).trans (mark_level _ _)]

theorem piece_eq_chart (B : GeneratorBounds t) (w : List (HighLabel t)) :
    (motion B).piece () w =
      (wordPlacement (NodeHeight t) (highAddress w).val).chart '' graphCap (positiveProfile B) := by
  ext x
  rw [ResetMotion.mem_piece_iff]
  have hpos : 0 < (motion B).physicalWidth () w := by
    simpa only [ResetMotion.physicalWidth, show (motion B).amplitude () = 1 from rfl, mul_one,
      width_eq_octadicScale] using octadicScale_pos (level (highAddress w).val)
  simp only [hpos, true_and, show (motion B).amplitude () = 1 from rfl, one_smul,
    wordMap_eq_placement, mem_image]
  rfl

theorem motion_mounted (B : GeneratorBounds t) : (motion B).Mounted := by
  intro u w z _ _
  cases u
  apply subset_closure
  change (motion B).wordMap () w ((1:ℝ) • mountPoint) ∈ (motion B).ancestorFluid () w
  rw [one_smul]
  cases w using List.reverseRecOn with
  | nil => exact Or.inl mountPoint_oldFluid.2
  | append_singleton w a =>
    rw [ResetMotion.wordMap_append]
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨w,mem_iUnion.mpr ⟨⟨[a],by simp,rfl⟩,?_⟩⟩
    rw [wordMap_eq_placement, piece_eq_chart]
    refine ⟨(localPlacement a).place mountPoint, ?_, rfl⟩
    let F := localFacet B a
    have h := graphCap_inter_chart_of_affineFacet _ _ F.cell F.nested F.projected F.center
      F.normalScale_pos F.normal
    have hm : (localPlacement a).place mountPoint ∈ (localPlacement a).chart '' oldFluid :=
      ⟨mountPoint,mountPoint_oldFluid,rfl⟩
    exact (show (localPlacement a).place mountPoint ∈
      graphCap (positiveProfile B) ∩ ((localPlacement a).chart '' horizontalPyramid) from h ▸ hm).1

theorem fluid_eq_highGraft (B : GeneratorBounds t) :
    (motion B).fluid () = horizontalRoot (mixedGraft B 1) := by
  rw [ResetMotion.fluid_eq_motionDomain, mixedGraft_eq_address_union]
  change (motion B).base ∪ (⋃ w, (motion B).piece () w) = upperHalfSpace 2 ∪ _
  simp only [piece_eq_chart, profile_one]
  congr 1
  exact (highAddress_surjective (t := t)).iUnion_comp
    (fun w => (wordPlacement (NodeHeight t) w.val).chart '' graphCap (positiveProfile B))

end
end ABG5.HighSeedReference
