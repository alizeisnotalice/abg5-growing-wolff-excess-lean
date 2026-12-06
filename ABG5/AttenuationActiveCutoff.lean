module

public import ABG5.OctadicMarkedCutoff

/-! Exact active-word restrictions for the physical domains at zero and clipping ties. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric Filter
open scoped Pointwise Topology

noncomputable section

namespace ResetMotion

variable {d : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion d X I) (t : X)

/-- Keep the original label of each site that has positive physical width
at the chosen parameter. The ambient family still retains the zero labels. -/
def ActiveSite := {i : I // 0 < G.ratio t i}

/-- The fixed-parameter motion on the active global labels. -/
def activeMotion : ResetMotion d Unit (G.ActiveSite t) where
  base := G.base
  open_base := G.open_base
  base_nonempty := G.base_nonempty
  prototype := G.prototype
  open_prototype := G.open_prototype
  amplitude := fun _ ↦ G.amplitude t
  continuous_amplitude := continuous_const
  amplitude_bounds := fun _ ↦ G.amplitude_bounds t
  offset := fun _ i ↦ G.offset t i.val
  continuous_offset := fun _ ↦ continuous_const
  turn := fun i ↦ G.turn i.val
  ratio := fun _ i ↦ G.ratio t i.val
  continuous_ratio := fun _ ↦ continuous_const
  contraction := G.contraction
  contraction_nonneg := G.contraction_nonneg
  contraction_lt_one := G.contraction_lt_one
  ratio_bounds := fun _ i ↦ G.ratio_bounds t i.val
  finite_large_labels := by
    intro u hu
    refine ((G.finite_large_labels u hu).preimage_embedding
      (Function.Embedding.subtype _)).subset ?_
    rintro i ⟨_,hi⟩
    exact ⟨t,hi⟩
  offsetBound := G.offsetBound
  offsetBound_nonneg := G.offsetBound_nonneg
  offset_bound := fun _ i ↦ G.offset_bound t i.val
  prototypeRadius := G.prototypeRadius
  prototypeRadius_nonneg := G.prototypeRadius_nonneg
  prototype_bound := G.prototype_bound
  foot := G.foot
  heightBound := G.heightBound
  heightBound_nonneg := G.heightBound_nonneg
  foot_bound := G.foot_bound

def ActiveSite.forget {G : ResetMotion d X I} {t : X} (i : G.ActiveSite t) : I := i.val

theorem activeMotion_ratio_pos (i : G.ActiveSite t) :
    0 < (G.activeMotion t).ratio () i := i.property

theorem activeMotion_siteWidth (w : List (G.ActiveSite t)) :
    (G.activeMotion t).siteWidth () w = G.siteWidth t (w.map ActiveSite.forget) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      rw [siteWidth_cons, List.map_cons, siteWidth_cons, ih]
      rfl

theorem activeMotion_wordMap (w : List (G.ActiveSite t)) (z : Ambient d) :
    (G.activeMotion t).wordMap () w z = G.wordMap t (w.map ActiveSite.forget) z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [wordMap, List.map_cons, ih]
      rfl

theorem activeMotion_physicalWidth (w : List (G.ActiveSite t)) :
    (G.activeMotion t).physicalWidth () w = G.physicalWidth t (w.map ActiveSite.forget) := by
  rw [physicalWidth, physicalWidth, activeMotion_siteWidth]
  rfl

theorem activeMotion_piece (w : List (G.ActiveSite t)) :
    (G.activeMotion t).piece () w = G.piece t (w.map ActiveSite.forget) := by
  ext x
  simp only [mem_piece_iff, activeMotion_wordMap, activeMotion_physicalWidth]
  rfl

/-- Positive words are exactly the words in the active-site alphabet. -/
theorem exists_active_word_of_width_pos (w : List I) (hw : 0 < G.siteWidth t w) :
    ∃ v : List (G.ActiveSite t), v.map ActiveSite.forget = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
      rw [siteWidth_cons] at hw
      have hi : 0 < G.ratio t i := pos_of_mul_pos_left hw (G.siteWidth_bounds t w).1
      have hw' : 0 < G.siteWidth t w := pos_of_mul_pos_right hw (G.ratio_bounds t i).1
      obtain ⟨v,rfl⟩ := ih hw'
      exact ⟨⟨i,hi⟩::v,rfl⟩

theorem piece_width_pos_of_mem (w : List I) {x : Ambient d} (hx : x ∈ G.piece t w) :
    0 < G.siteWidth t w :=
  pos_of_mul_pos_left ((G.mem_piece_iff t w x).mp hx).1 (G.amplitude_bounds t).1

/-- No physical piece is changed by restriction to active labels,
even when the root insertion amplitude vanishes. -/
theorem activeMotion_fluid : (G.activeMotion t).fluid () = G.fluid t := by
  ext x
  rw [fluid_eq_motionDomain, fluid_eq_motionDomain, motionDomain, motionDomain]
  change x ∈ G.base ∪ (⋃ w, (G.activeMotion t).piece () w) ↔ x ∈ G.base ∪ (⋃ w, G.piece t w)
  simp only [mem_union, mem_iUnion]
  apply or_congr_right
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.map ActiveSite.forget, G.activeMotion_piece t w ▸ hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := G.exists_active_word_of_width_pos t w (G.piece_width_pos_of_mem t w hw)
    exact ⟨v,(G.activeMotion_piece t v).symm ▸ hw⟩

/-- Global physical width cutoffs do not depend on whether the literal
zero-width labels are carried into the selected chart alphabet. -/
theorem activeMotion_widthCutoff (m : ℕ) :
    (G.activeMotion t).widthCutoff () m = G.widthCutoff t m := by
  ext x
  simp only [widthCutoff, mem_union, mem_iUnion, mem_setOf_eq, exists_prop, activeMotion_siteWidth, activeMotion_piece]
  change (x ∈ G.base ∨ ∃ w : List (G.ActiveSite t),
      resetOctadicSide m ≤ G.siteWidth t (w.map ActiveSite.forget) ∧
      x ∈ G.piece t (w.map ActiveSite.forget)) ↔ _
  apply or_congr_right
  constructor
  · rintro ⟨w,hw,hx⟩
    exact ⟨w.map ActiveSite.forget,hw,hx⟩
  · rintro ⟨w,hw,hx⟩
    obtain ⟨v,rfl⟩ := G.exists_active_word_of_width_pos t w ((resetOctadicSide_pos m).trans_le hw)
    exact ⟨v,hw,hx⟩


private theorem strictResetPrefix_map {V W : Type*} {f : V → W} {v w : List V}
    (h : StrictResetPrefix v w) : StrictResetPrefix (v.map f) (w.map f) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s.map f,fun hn ↦ hs (List.map_eq_nil_iff.mp hn),List.map_append .. |>.symm⟩

private theorem strictResetPrefix_map_elim {V W : Type*} {f : V → W} {v : List W} {w : List V}
    (h : StrictResetPrefix v (w.map f)) :
    ∃ p : List V, StrictResetPrefix p w ∧ p.map f = v := by
  obtain ⟨s,hs,hw⟩ := h
  obtain ⟨p,hp,hv⟩ := List.prefix_map_iff.mp (show v <+: w.map f from ⟨s,hw⟩)
  obtain ⟨q,hq⟩ := hp
  have hq' : q ≠ [] := by
    intro he
    rw [he,List.append_nil] at hq
    have hvw : v = w.map f := hv.trans (congrArg (List.map f) hq)
    rw [hvw] at hw
    have hLen := congrArg List.length hw
    simp only [List.length_append] at hLen
    exact hs (List.length_eq_zero_iff.mp (by omega))
  exact ⟨p,⟨q,hq',hq⟩,hv.symm⟩

/-- A word sees the same already mounted ancestors in the active motion
as in the full fixed-label family. -/
theorem activeMotion_ancestorFluid (w : List (G.ActiveSite t)) :
    (G.activeMotion t).ancestorFluid () w = G.ancestorFluid t (w.map ActiveSite.forget) := by
  ext x
  simp only [ancestorFluid,mem_union,mem_iUnion,mem_setOf_eq,exists_prop,activeMotion_piece]
  change (x ∈ G.base ∨ _) ↔ _
  apply or_congr_right
  constructor
  · rintro ⟨v,hv,hx⟩
    exact ⟨v.map ActiveSite.forget,strictResetPrefix_map hv,hx⟩
  · rintro ⟨v,hv,hx⟩
    obtain ⟨p,hp,rfl⟩ := strictResetPrefix_map_elim hv
    exact ⟨p,hp,hx⟩

/-- The family retains a uniform geometric cutoff certificate whenever
all the active words have it with the same constant. -/
theorem sweepPredecessorGeometry_of_activeMotion {n : ℕ} (G : ResetMotion (n+1) X I) (t : X)
    {K b : ℝ} (h : SweepPredecessorGeometry (G.activeMotion t) () K b) :
    SweepPredecessorGeometry G t K b := by
  refine ⟨h.upper_base,?_,?_⟩
  · rw [← G.activeMotion_fluid t]
    exact h.depth
  · intro m
    rw [← G.activeMotion_widthCutoff t m]
    exact h.uniform_cutoff m

/-- The local mounting certificates on all positive-width alphabets
cover the whole varying family, including zero amplitude. -/
theorem mounted_of_activeMotion (h : ∀ t, (G.activeMotion t).Mounted) :
    G.Mounted := by
  intro t w z hz hp
  have hw : 0 < G.siteWidth t w := pos_of_mul_pos_left hp (G.amplitude_bounds t).1
  obtain ⟨v,rfl⟩ := G.exists_active_word_of_width_pos t w hw
  have hp' : 0 < (G.activeMotion t).physicalWidth () v := by
    rwa [G.activeMotion_physicalWidth t]
  have hz' : z ∈ (G.activeMotion t).prototype := hz
  have hv := h t () v z hz' hp'
  rw [G.activeMotion_wordMap t, G.activeMotion_ancestorFluid t] at hv
  exact hv


end ResetMotion

end

end ABG5
