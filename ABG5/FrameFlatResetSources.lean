module

public import ABG5.FrameCutPlanarFlux

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

variable {d : ℕ}

/-- Intersecting a recursive call with an emitted cube certifies that the
emission belongs to that call's subtree. -/
theorem frameCubeAt_eq_descendant_of_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (v w : FrameWord ι) {p : ι → ℝ}
    (hv : p ∈ frameInterior (frameCubeAt b v)) (hw : p ∈ frameInterior (frameBoxAt b w)) :
    ∃ u : FrameWord ι, frameCubeAt b v = frameCubeAt (frameBoxAt b w) u := by
  induction w generalizing b v with
  | nil => exact ⟨v, rfl⟩
  | cons j w ih =>
    have hjWidth (i : ι) : 0 ≤ (subdivide b j.val).width i := le_max_left _ _
    have hj := frameInterior_boxAt_subset hjWidth w hw
    have hs : 0 < pitch b :=
      (Finset.lt_inf'_iff _).2 fun i _ =>
        by linarith [(frameInterior_subdivide_subset hb j.val hj i).1,
          (frameInterior_subdivide_subset hb j.val hj i).2]
    cases v with
    | nil =>
      rw [frameCubeAt_nil_eq_zero_cell hb] at hv
      exact (Set.disjoint_left.mp (framePositiveChildren_pairwise_disjoint hs j.property) hj hv).elim
    | cons k v =>
      have hkWidth (i : ι) : 0 ≤ (subdivide b k.val).width i := le_max_left _ _
      have hk := frameInterior_cube_subset hkWidth v hv
      have he : j = k := by
        by_contra hne
        exact Set.disjoint_left.mp
          (framePositiveChildren_pairwise_disjoint hs (fun h => hne (Subtype.ext h))) hj hk
      subst k
      exact ih hjWidth v hv hw

theorem dropLast_mem_of_frameResetPyramid {P : Set (Ambient d)} {a : ℝ}
    {z : Ambient (d+1)} (hz : z ∈ resetDoublePyramid P a) : dropLast z ∈ P := by
  by_contra h
  have hw : resetWall P z = 0 := infDist_zero_of_mem (show dropLast z ∈ Pᶜ from h)
  change |z (Fin.last d)| < a * resetWall P z at hz
  rw [hw, mul_zero] at hz
  exact (abs_nonneg _).not_gt hz

/-- Aligned insertions confined in disjoint flat support pyramids supply the
placed thin reset sources of every recursive call they meet. The family may
contain additional insertions outside the root frame box, including the
central prototype's resets. -/
theorem frameThinResetSources_of_flat_insertions [NeZero d] {J : Type*}
    {F : Set (Ambient (d+1))} {b : Box (Fin d)} (hb : ∀ i, 0 ≤ b.width i)
    (hFlat : ∀ z ∈ frameCylinder b, z ∈ F ↔ 0 < planarHeight z)
    (P : J → Set (Ambient d)) (inserted : J → Set (Ambient (d+1))) {a η : ℝ}
    (hDisjoint : Pairwise (fun j k => Disjoint (P j) (P k)))
    (hSupport : ∀ j, inserted j ⊆ resetDoublePyramid (P j) a)
    (hThin : ∀ j z, z ∈ inserted j → -(η * resetWall (P j) z) ≤ planarHeight z)
    (hBase : ∀ j, (∃ p ∈ P j, p.ofLp ∈ frameInterior b) →
      ∃ v : FrameWord (Fin d), P j ⊆ {p | p.ofLp ∈ frameInterior (frameCubeAt b v)})
    (w : FrameWord (Fin d)) :
    FrameThinResetSources F (F ∪ ⋃ j, inserted j) η (frameBoxAt b w) := by
  intro z hz hNeg
  have hzRoot : z ∈ frameCylinder b := frameInterior_boxAt_subset hb w hz.2
  have hzF : z ∉ F := fun h => hNeg.not_gt ((hFlat z hzRoot).mp h)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hz.1.resolve_left hzF)
  have hzSupport := hSupport j hj
  have hzBase := dropLast_mem_of_frameResetPyramid hzSupport
  obtain ⟨v, hv⟩ := hBase j ⟨dropLast z, hzBase, hzRoot⟩
  obtain ⟨u, hu⟩ := frameCubeAt_eq_descendant_of_mem hb v w (hv hzBase) hz.2
  let chart : ThinOutwardResetChart F (F ∪ ⋃ k, inserted k)
      (resetDoublePyramid (P j) a) a η := {
    base := P j
    pose := IsometryEquiv.refl _
    support_eq := by change _ = id '' _; rw [image_id]
    flat := by
      intro y hy
      exact hFlat y (frameInterior_cube_subset hb v (hv (dropLast_mem_of_frameResetPyramid hy)))
    thin := by
      intro y hy hyD hyF
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hyD.resolve_left hyF)
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisjoint hne)
          (dropLast_mem_of_frameResetPyramid (hSupport k hk))
          (dropLast_mem_of_frameResetPyramid hy)
      subst k
      exact hThin j y hk }
  refine ⟨hzF, u, resetDoublePyramid (P j) a, a, chart, hzSupport, (fun _ => rfl), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  change p ∈ P j at hp
  change (dropLast (horizontalLayer 0 p)).ofLp ∈ frameInterior (frameCubeAt (frameBoxAt b w) u)
  have hProj : dropLast (horizontalLayer 0 p) = p := dropLast_horizontalLayer 0 p
  rw [← hu]
  exact hProj.symm ▸ hv hp

/-- The geometric height envelope is available on every positive recursive
call of the flat insertion domain. -/
theorem frameHeightEnvelope_of_flat_insertions [NeZero d] {J : Type*}
    {F : Set (Ambient (d+1))} {b : Box (Fin d)} (hb : ∀ i, 0 ≤ b.width i)
    (hFlat : ∀ z ∈ frameCylinder b, z ∈ F ↔ 0 < planarHeight z)
    (P : J → Set (Ambient d)) (inserted : J → Set (Ambient (d+1))) {a η : ℝ}
    (hη : 0 ≤ η)
    (hDisjoint : Pairwise (fun j k => Disjoint (P j) (P k)))
    (hSupport : ∀ j, inserted j ⊆ resetDoublePyramid (P j) a)
    (hThin : ∀ j z, z ∈ inserted j → -(η * resetWall (P j) z) ≤ planarHeight z)
    (hBase : ∀ j, (∃ p ∈ P j, p.ofLp ∈ frameInterior b) →
      ∃ v : FrameWord (Fin d), P j ⊆ {p | p.ofLp ∈ frameInterior (frameCubeAt b v)})
    (hOpen : IsOpen (F ∪ ⋃ j, inserted j)) (hUpper : upperHalfSpace d ⊆ F)
    (w : FrameWord (Fin d)) (hw : 0 < pitch (frameBoxAt b w)) :
    FrameHeightEnvelope (F ∪ ⋃ j, inserted j) η (frameBoxAt b w) :=
  frameHeightEnvelope_of_placed_thin_reset_charts hOpen (hUpper.trans subset_union_left)
    hη _ hw (frameThinResetSources_of_flat_insertions hb hFlat P inserted hDisjoint
      hSupport hThin hBase w)

end

end ABG5
