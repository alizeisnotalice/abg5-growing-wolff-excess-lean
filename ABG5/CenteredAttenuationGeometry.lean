module

public import ABG5.AttenuationActiveCutoff
public import ABG5.OctadicMarkedTerminal

/-! Physical mounting and common frozen phase models in centered coordinates. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric Filter
open scoped Pointwise Topology

noncomputable section

variable {d : ℕ} {X I : Type*} [TopologicalSpace X]

private theorem resetFrameFoot_smul (a : ℝ) (x : Ambient (d+1)) :
    resetFrameFoot (a • x) = a • resetFrameFoot x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [resetFrameFoot_height, PiLp.smul_apply, resetFrameFoot_height, smul_zero]
  · change (dropLast (resetFrameFoot (a • x))) j = a * (dropLast (resetFrameFoot x)) j
    rw [resetFrameFoot_drop, resetFrameFoot_drop]
    rfl

private theorem resetFrameFoot_mem_closed_upperHalfSpace (x : Ambient (d+1)) :
    resetFrameFoot x ∈ closure (upperHalfSpace d) := by
  rw [Metric.mem_closure_iff]
  intro r hr
  let y := down (resetFrameFoot x) (-(r/2))
  refine ⟨y, ?_, ?_⟩
  · change 0 < y (Fin.last d)
    rw [show y (Fin.last d) = r/2 by
      simp only [y,down_last,resetFrameFoot_height,zero_sub,neg_neg]]
    positivity
  · rw [dist_comm, show y = down (resetFrameFoot x) (-(r/2)) from rfl,
      resetFrame_normal_dist, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr

private theorem resetFrameFoot_mem_aperture {Q : Set (Ambient d)} {b : ℝ} {x : Ambient (d+1)}
    (hx : x ∈ resetDoublePyramid Q b) : resetFrameFoot x ∈ resetDoublePyramid Q b := by
  change |resetFrameFoot x (Fin.last d)| < b*resetWall Q (resetFrameFoot x)
  rw [resetFrameFoot_height, abs_zero, resetWall, resetFrameFoot_drop]
  exact (abs_nonneg _).trans_lt hx

/-- Exact first-level flat fit already mounts the scaled feet at every
positive word, since the transported inward phase belongs to the strict
ancestors throughout that word aperture. -/
theorem ResetMotion.mounted_at_of_normalized_flat_sites
    (G : ResetMotion (d+1) X I) (t : X)
    (h : ∀ i, 0 < G.ratio t i) (hBase : G.base = upperHalfSpace d)
    (hFoot : G.foot = resetFrameFoot) (Q : Set (Ambient d)) (b : ℝ)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid Q b)
    (hInside : ∀ i, G.placedWord t h [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b)
    (hDis : Pairwise (fun i j => Disjoint
      (G.placedWord t h [i] '' resetDoublePyramid Q b)
      (G.placedWord t h [j] '' resetDoublePyramid Q b)))
    (hFlat : ∀ i x, x ∈ resetDoublePyramid Q b →
      (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)) :
    ∀ w z, z ∈ G.prototype → 0 < G.physicalWidth t w →
      G.wordMap t w (G.amplitude t • G.foot z) ∈ closure (G.ancestorFluid t w) := by
  let P := resetDoublePyramid Q b
  let L := G.markedCutoffLayout_of_normalized_sites t h P hPiece hInside hDis hFlat
  have hOpen : IsOpen P := isOpen_resetDoublePyramid _ _
  have hInward (w : List I) : G.placedWord t h w '' (G.base ∩ P) ⊆ G.ancestorFluid t w := by
    rintro y ⟨x,⟨hxB,hxP⟩,rfl⟩
    cases w using List.reverseRecOn with
    | nil =>
        have h0 : G.placedWord t h [] x = x := by rw [ResetMotion.placedWord,G.wordSimilarity_apply]; rfl
        rw [h0]
        exact Or.inl hxB
    | append_singleton w i =>
        have hChild : G.placedWord t h (w++[i]) x ∈ L.support (w++[i]) := by
          have hSupp : L.support (w++[i]) = G.placedWord t h (w++[i]) '' P := by
            cases w <;> rfl
          rw [hSupp]
          exact mem_image_of_mem _ hxP
        have hParent := L.nested w i hChild
        have hIn : G.placedWord t h (w++[i]) x ∈ L.frozen w := by
          change G.placedWord t h (w++[i]) x ∈
            G.placedWord t h w '' (G.base ∪ G.piece t [])
          rw [G.placedWord_append, (G.placedWord t h w).injective.mem_set_image]
          exact (hFlat i x hxP).mpr hxB
        exact (G.mem_ancestorFluid_snoc t w i _).mpr ((L.frozen_iff_ancestors hParent).mp hIn)
  intro w z hz hp
  have ha : 0 < G.amplitude t := pos_of_mul_pos_right hp (G.siteWidth_bounds t w).1
  have hz' : G.amplitude t • z ∈ G.piece t [] := by
    refine (G.mem_piece_iff t [] _).mpr ⟨?_, z,hz,rfl⟩
    simpa [ResetMotion.physicalWidth] using ha
  let y := resetFrameFoot (G.amplitude t • z)
  have hy : y ∈ closure (G.base ∩ P) := hOpen.closure_inter
    ⟨by rw [hBase]; exact resetFrameFoot_mem_closed_upperHalfSpace _, resetFrameFoot_mem_aperture (hPiece hz')⟩
  have hMap := image_closure_subset_closure_image ((G.placedWord t h w).continuous)
    (mem_image_of_mem (G.placedWord t h w) hy)
  change G.placedWord t h w y ∈ closure (G.placedWord t h w '' (G.base ∩ P)) at hMap
  have hMem := closure_mono (hInward w) hMap
  rw [ResetMotion.placedWord,G.wordSimilarity_apply] at hMem
  rw [hFoot,← resetFrameFoot_smul]
  exact hMem

/-- The positive centered homothety preserves both phases of the frozen
prototype. At zero the actual frozen domain is the upper half-space. -/
theorem ResetMotion.uniform_frozen_of_centered_prototype
    (G : ResetMotion (d+1) X I) (hBase : G.base = upperHalfSpace d) {K : ℝ}
    (hK : 3 ≤ K) (hProto : UniformPhaseModel (upperHalfSpace d ∪ G.prototype) K)
    (t : X) : UniformPhaseModel (G.base ∪ G.piece t []) K := by
  rcases (G.amplitude_bounds t).1.eq_or_lt with h0 | ha
  · have hEmpty : G.piece t [] = ∅ := by
      simp [ResetMotion.piece, ResetMotion.physicalWidth, h0.symm, motionPiece]
    simpa [hBase,hEmpty] using (uniformPhaseModel_upperHalfSpace d).mono_constant (by norm_num) hK
  · let f := exitSimilarity 0 ha (LinearIsometryEquiv.refl ℝ (Ambient (d+1)))
    have hMap (z : Ambient (d+1)) : f z = G.amplitude t • z := by
      simp [f,exitSimilarity_apply]
    have hB : f '' upperHalfSpace d = upperHalfSpace d := by
      ext y
      obtain ⟨z,rfl⟩ := f.surjective y
      rw [f.injective.mem_set_image,hMap]
      change 0 < z (Fin.last d) ↔ 0 < (G.amplitude t • z) (Fin.last d)
      rw [PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left ha]
    have hP : f '' G.prototype = G.piece t [] := by
      ext y
      rw [G.mem_piece_iff]
      have hp : 0 < G.physicalWidth t [] := by simpa [ResetMotion.physicalWidth] using ha
      simp only [mem_image,hMap,hp,true_and,ResetMotion.wordMap]
    have hUniform := hProto.exitSimilarity_image 0 ha (LinearIsometryEquiv.refl ℝ _)
    change UniformPhaseModel (f '' (upperHalfSpace d ∪ G.prototype)) K at hUniform
    rwa [image_union,hB,hP,← hBase] at hUniform


/-- Exact first-generation layout at every parameter gives one
phase comparison and width-cutoff constant for the varying motion. -/
theorem ResetMotion.centered_attenuation_geometry_of_active_layout
    (G : ResetMotion (d+1) X I) (hd : 0 < d)
    (hBase : G.base = upperHalfSpace d) (hFoot : G.foot = resetFrameFoot)
    {K b η M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hProto : UniformPhaseModel (upperHalfSpace d ∪ G.prototype) K)
    (hLayout : ∀ t, let F := G.activeMotion t
      let hp := G.activeMotion_ratio_pos t
      let W := resetDoublePyramid (sweepUnitBase d) b
      (F.piece () [] ⊆ W) ∧
      (F.piece () [] \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η) ∧
      (∀ i, F.placedWord () hp [i] '' W ⊆ W) ∧
      Pairwise (fun i j ↦ Disjoint (F.placedWord () hp [i] '' W) (F.placedWord () hp [j] '' W)) ∧
      (∀ i u, u ∈ W → (F.placedWord () hp [i] u ∈ F.base ∪ F.piece () [] ↔ u ∈ F.base)) ∧
      (∀ i, F.placedWord () hp [i] '' W ⊆ closedThinPyramid 0 1 η)) :
    G.Mounted ∧
      (∀ t, G.fluid t \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η) ∧
      (∀ t, IsCompact (closure (G.fluid t \ upperHalfSpace d))) ∧
      (∀ t, OutwardPhaseModels d K M ε (G.fluid t)) ∧
      ∃ U : ℝ, 3 ≤ U ∧ ∀ t, SweepPredecessorGeometry G t U η := by
  have hK₁ : 1 ≤ K := by linarith
  have hM₀ : 0 < M :=
    (mul_pos (by linarith : 0 < K+3) (by linarith : 0 < 32*K)).trans_le hM
  have hb : 0 < b := by linarith
  obtain ⟨U,hU,hUniform⟩ := uniformPhaseModel_of_local_models
    (E := Ambient (d+1)) hK₁ hM hε hεK
  have hAt (t : X) :
      (G.activeMotion t).Mounted ∧
      (G.fluid t \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η) ∧
      IsCompact (closure (G.fluid t \ upperHalfSpace d)) ∧
      OutwardPhaseModels d K M ε (G.fluid t) ∧
      SweepPredecessorGeometry G t (max U 3) η := by
    let F := G.activeMotion t
    have hF : UniformPhaseModel (F.base ∪ F.piece () []) K := by
      rw [G.activeMotion_piece t]
      exact G.uniform_frozen_of_centered_prototype hBase hK hProto t
    have hp := G.activeMotion_ratio_pos t
    obtain ⟨hP,hG,hInside,hDis,hFlat,hFirst⟩ := hLayout t
    let H := F.markedCutoffHierarchy_of_unit_sites () hd hBase hp hη.le hP hInside hDis hFlat hG hFirst
    have hMount : F.Mounted := by
      intro a
      cases a
      exact F.mounted_at_of_normalized_flat_sites () hp hBase hFoot _ b hP hInside hDis hFlat
    have hThin := H.toMarkedCutoffLayout.nonpositive_fluid_subset_thin_root hBase hG hFirst
    have hCompact := H.actual_fluid_compact_perturbation hd hBase hη.le hG hFirst
    have hFloor := H.actual_fluid_floor hd hBase hη.le hG hFirst
    have hDepth := H.actual_fluid_depth hd hBase hη.le hG hFirst
    obtain ⟨B,hB,hdiam⟩ := F.placedSupport_diameter_unit () hp hd hb
    have hPhase (z : Ambient (d+1)) (r : ℝ) (_ : 0 < r) :
        ∃ V : Set (Ambient (d+1)), UniformPhaseModel V K ∧
          BilateralPhaseComparison (F.base ∪ F.piece () []) V (ball z r) (0*r) := by
      refine ⟨_,hF,?_⟩
      constructor <;> intro x _ hx <;> exact ⟨x,hx,by rw [dist_self,zero_mul]⟩
    have hModels := fun w z r hr ↦ F.placedFrozen_localModels () hp hPhase w z (r := r) hr
    have hNe : (F.base ∪ F.piece () []).Nonempty := F.base_nonempty.mono subset_union_left
    have hNonempty := fun w ↦ hNe.image (F.placedWord () hp w)
    have hFrozenSmall : 2*(0:ℝ) ≤ 1 := by norm_num
    have hSmall : (4*η*(1+b)/(b-η)+0)*(2*M) ≤ ε := by simpa using hsmall
    have hFull := H.full_fluid_localModels hB F.contraction_nonneg F.contraction_lt_one hη hηb
      hM₀ hResetSmall hFrozenSmall hSmall hdiam hModels hNonempty
    have hUp : upperHalfSpace d ⊆ F.fluid () := by
      intro x hx
      rw [F.fluid_eq_motionDomain]
      exact Or.inl (hBase.symm ▸ hx)
    have hOut := outwardPhaseModels_of_localModels (F.open_fluid ()) hUp ⟨_,hFloor⟩
      hK₁ hM hε hεK hFull
    have hActiveEq : F.fluid () = G.fluid t := G.activeMotion_fluid t
    refine ⟨hMount,hActiveEq ▸ hThin,hActiveEq ▸ hCompact,hActiveEq ▸ hOut,?_⟩
    apply G.sweepPredecessorGeometry_of_activeMotion t
    refine ⟨hBase.ge,hDepth,?_⟩
    intro m
    have hLocal := H.widthCutoff_localModels hB F.contraction_nonneg F.contraction_lt_one
      hη hηb hM₀ hResetSmall hFrozenSmall hSmall hdiam hModels hNonempty m
    let D := F.widthCutoff () m
    have hIn : D.Nonempty := F.base_nonempty.mono subset_union_left
    have hLower : closure D ⊆ {x | -(η/2) ≤ planarHeight x} :=
      closure_minimal (fun x hx ↦ hFloor x (F.widthCutoff_subset_fluid () m hx))
        (isClosed_le continuous_const continuous_planarHeight)
    have hExterior : (closure D)ᶜ.Nonempty := by
      refine ⟨horizontalLayer (-(η/2)-1) 0, fun hx ↦ ?_⟩
      have he := hLower hx
      change -(η/2) ≤ (horizontalLayer (-(η/2)-1) (0 : Ambient d)) (Fin.last d) at he
      rw [horizontalLayer_height] at he
      linarith
    exact (hUniform (F.isOpen_widthCutoff () m) hIn hExterior hLocal).mono_constant
      (zero_lt_one.trans_le hU) (le_max_left _ _)
  exact ⟨G.mounted_of_activeMotion (fun t ↦ (hAt t).1), fun t ↦ (hAt t).2.1,
    fun t ↦ (hAt t).2.2.1, fun t ↦ (hAt t).2.2.2.1,
    max U 3, le_max_right _ _, fun t ↦ (hAt t).2.2.2.2⟩


/-- Signed first-generation markings at each positive clock site carry a
single phase comparison through the entire varying family. The same
uniformity constant works for every parameter and width cutoff; zero
calls remain in the physical family and are discarded only in the chart
proof. -/
theorem ResetMotion.centered_attenuation_geometry_of_active_marks
    (G : ResetMotion (d+1) X I) (hd : 0 < d)
    (hBase : G.base = upperHalfSpace d) (hFoot : G.foot = resetFrameFoot)
    {A clearance K b η₀ η M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hη₀ : η₀ < η) (hFit : b ≤ ((η-η₀)/(1+η))*A)
    (hDisk : (1+2*K)*(2*b) ≤ clearance)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hProto : UniformPhaseModel (upperHalfSpace d ∪ G.prototype) K)
    (hPiece : ∀ t, G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase d) b)
    (hGen : ∀ t, G.piece t [] \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η)
    (marks : ∀ t i, UnitResetSiteMarking (G.activeMotion t) () i A clearance b η₀)
    (hFeet : ∀ t (i j : G.ActiveSite t), i ≠ j → ∀ u v,
      dropLast u ∈ (G.activeMotion t).siteWidth () [i] • sweepUnitBase d →
      dropLast v ∈ (G.activeMotion t).siteWidth () [j] • sweepUnitBase d →
      (G.activeMotion t).placedWordPose () [i] (resetFrameFoot u) ≠
        (G.activeMotion t).placedWordPose () [j] (resetFrameFoot v)) :
    G.Mounted ∧
      (∀ t, G.fluid t \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η) ∧
      (∀ t, IsCompact (closure (G.fluid t \ upperHalfSpace d))) ∧
      (∀ t, OutwardPhaseModels d K M ε (G.fluid t)) ∧
      ∃ U : ℝ, 3 ≤ U ∧ ∀ t, SweepPredecessorGeometry G t U η := by
  refine G.centered_attenuation_geometry_of_active_layout hd hBase hFoot hη hηb hK hM hε hεK
    hResetSmall hsmall hProto ?_
  intro t
  let F := G.activeMotion t
  have hF : UniformPhaseModel (F.base ∪ F.piece () []) K := by
    rw [G.activeMotion_piece t]
    exact G.uniform_frozen_of_centered_prototype hBase hK hProto t
  have hP : F.piece () [] ⊆ resetDoublePyramid (sweepUnitBase d) b := by
    rw [G.activeMotion_piece t]
    exact hPiece t
  have hG : F.piece () [] \ upperHalfSpace d ⊆ closedThinPyramid 0 1 η := by
    rw [G.activeMotion_piece t]
    exact hGen t
  obtain ⟨hInside,hDis,hFlat,hFirst⟩ := F.firstLevel_unitSites_of_marks () hBase
    (G.activeMotion_ratio_pos t) (by linarith) hη (by linarith) hη₀ hFit hDisk (by linarith)
    hF (marks t) (hFeet t)
  exact ⟨hP,hG,hInside,hDis,hFlat,hFirst⟩

end

end ABG5
