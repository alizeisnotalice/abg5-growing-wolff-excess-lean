module

public import ABG5.G26NativeSweepAffineTest
public import ABG5.PhysicalTerminalTail

/-! Relative boundary of the exact swept native facet patches. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- The literal transported patch before switching the last two coordinates. -/
def nativeSweptPatchMap {d : ℕ} (c : Ambient (d+1)) (l : ℝ) (p : ℝ → ℝ)
    (old : Ambient d → Ambient (d+1)) (z : Ambient d × ℝ) : Ambient (d+1+1) :=
  horizontalLayer z.2 (c+(l*p z.2) • old z.1)

/-- Any relative boundary point of the actual swept native patch comes
from the actual old relative frontier or one transverse endpoint. This
also covers the collapsed zero-amplitude end and uses no remote cuts. -/
theorem nativeSweptPatch_closure_diff_subset {d : ℕ}
    (c : Ambient (d+1)) (l : ℝ) (p : ℝ → ℝ) (hp : Continuous p)
    (old : Ambient d → Ambient (d+1)) (hOld : Continuous old)
    {P : Set (Ambient d)} (hP : IsOpen P) (hCompact : IsCompact (closure P))
    (lo hi : ℝ) :
    let sweep := nativeSweptPatchMap c l p old
    let F := sweep '' (P ×ˢ Ioo lo hi)
    closure F \ F ⊆
      (sweep '' (frontier P ×ˢ Icc lo hi)) ∪ (sweep '' (closure P ×ˢ ({lo,hi} : Set ℝ))) := by
  intro sweep F x hx
  have hCont : Continuous sweep := continuous_horizontalLayer.comp
    (continuous_snd.prodMk (continuous_const.add
      ((continuous_const.mul (hp.comp continuous_snd)).smul (hOld.comp continuous_fst))))
  have hCompact' : IsCompact (sweep '' (closure P ×ˢ Icc lo hi)) :=
    (hCompact.prod isCompact_Icc).image hCont
  have hSub : F ⊆ sweep '' (closure P ×ˢ Icc lo hi) :=
    image_mono (prod_mono subset_closure Ioo_subset_Icc_self)
  obtain ⟨⟨v,y⟩,⟨hv,hy⟩,rfl⟩ := closure_minimal hSub hCompact'.isClosed hx.1
  by_cases hV : v ∈ P
  · right
    have hBand : y ∉ Ioo lo hi := fun h ↦ hx.2 ⟨(v,y),⟨hV,h⟩,rfl⟩
    have hEnds : y = lo ∨ y = hi := by
      rcases hy.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hy.2 (le_of_not_gt (fun h' ↦ hBand ⟨h,h'⟩)))
    exact ⟨(v,y),⟨hv,by simpa using hEnds⟩,rfl⟩
  · left
    exact ⟨(v,y),⟨⟨hv,by rwa [hP.interior_eq]⟩,hy⟩,rfl⟩

/-- Any extra boundary introduced by an open local clipping window lies
on the fixed window boundary. -/
theorem nativeSweptPatch_clipping_boundary {d : ℕ}
    {F W : Set (Ambient (d+1+1))} (hW : IsOpen W) :
    closure (F ∩ W) \ (F ∩ W) ⊆ (closure F \ F) ∪ (closure F ∩ frontier W) := by
  intro x hx
  have hF := closure_mono (inter_subset_left : F ∩ W ⊆ F) hx.1
  by_cases h : x ∈ F
  · right
    have hC := closure_mono (inter_subset_right : F ∩ W ⊆ W) hx.1
    exact ⟨hF,hC,fun hInt ↦ hx.2 ⟨h,hW.interior_eq ▸ hInt⟩⟩
  · exact Or.inl ⟨hF,h⟩

/-- The relative boundary of a clipped swept patch has only the native
predecessor frontier, branch endpoints, and actual window-boundary terms. -/
theorem nativeSweptPatch_clipped_closure_diff_subset {d : ℕ}
    (c : Ambient (d+1)) (l : ℝ) (p : ℝ → ℝ) (hp : Continuous p)
    (old : Ambient d → Ambient (d+1)) (hOld : Continuous old)
    {P : Set (Ambient d)} (hP : IsOpen P) (hCompact : IsCompact (closure P))
    (lo hi : ℝ) {W : Set (Ambient (d+1+1))} (hW : IsOpen W) :
    let sweep := nativeSweptPatchMap c l p old
    let F := sweep '' (P ×ˢ Ioo lo hi)
    closure (F ∩ W) \ (F ∩ W) ⊆
      (sweep '' (frontier P ×ˢ Icc lo hi)) ∪
      (sweep '' (closure P ×ˢ ({lo,hi} : Set ℝ))) ∪ (closure F ∩ frontier W) :=
  (nativeSweptPatch_clipping_boundary hW).trans (union_subset_union
    (nativeSweptPatch_closure_diff_subset c l p hp old hOld hP hCompact lo hi)
    Subset.rfl)

/-- At zero amplitude the transported patch is on the actual tip plane. -/
theorem nativeSweptPatch_tip_plane {d : ℕ}
    (c : Ambient (d+1)) (l : ℝ) (p : ℝ → ℝ) (old : Ambient d → Ambient (d+1))
    (v : Ambient d) (tip : ℝ) (hP : p tip = 0) (hc : c (Fin.last d) = 0) :
    nativeSweptPatchMap c l p old (v,tip) ∈ terminalCapTipPlane tip := by
  unfold nativeSweptPatchMap
  simp only [hP,mul_zero,zero_smul,add_zero]
  rw [terminalCapTipPlane,mem_pyramidWallEdge_iff]
  simp [horizontalLayer,Fin.snoc_castSucc,Fin.snoc_last,hc]

end

end ABG5
