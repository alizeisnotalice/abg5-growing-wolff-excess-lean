module

public import ABG5.OutwardReferenceScore

@[expose] public section

namespace ABG5

open Harmonic Set

noncomputable section

universe u

/-- Relabeling the vertical coordinate preserves the actual finite-pole
Brownian score. -/
theorem wolff_outwardVerticalSwap_preimage {k : ℕ} (j : Fin (k+3))
    {D : Set (Space k)} (hD : IsOpen D) (p : Space k) :
    wolff (outwardVerticalSwap j ⁻¹' D) ((outwardVerticalSwap j).symm p) = wolff D p := by
  let e := outwardVerticalSwap j
  have hMap := outward_exit_map j (e.symm p) hD
  change (harmonicMeasure (e ⁻¹' D) (e.symm p)).map e = harmonicMeasure D (e (e.symm p)) at hMap
  rw [e.apply_symm_apply] at hMap
  change (upperHausdorffDimension (harmonicMeasure (e ⁻¹' D) (e.symm p))).toReal - (k+2 : ℕ) = _
  rw [wolff_eq_dimension_sub, ← hMap, upperHausdorffDimension_map_isometry_eq]

/-- Install a reference with last-coordinate height in the inherited
vertical coordinate of the exact-section recursion. -/
def OutwardReference.withVertical {k : ℕ} (r : OutwardReference k (Fin.last (k+2)))
    (j : Fin (k+3)) : OutwardReference k j := by
  let e := outwardVerticalSwap j
  let D (t : ℝ) := e ⁻¹' r.domain t
  let p (t : ℝ) := e.symm (r.pole t)
  have hH : e ⁻¹' gluingHalfSpace (Fin.last (k+2)) = gluingHalfSpace j := by
    ext x
    change (0 < (outwardVerticalSwap j x).ofLp (Fin.last (k+2))) ↔ 0 < x.ofLp j
    rw [outwardVerticalSwap_last]
  have hScore (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : wolff (D t) (p t) = r.score t :=
    wolff_outwardVerticalSwap_preimage j (r.geometry t ht).1 _
  refine ⟨D,p,?_,r.continuous_score.congr (fun t ht => hScore t ht),?_⟩
  · intro t ht
    obtain ⟨ho,hc,hh,hK,hp⟩ := r.geometry t ht
    refine ⟨ho.preimage e.continuous,?_,?_,?_,?_⟩
    · rw [show D t = e.symm '' r.domain t from (congrFun e.toHomeomorph.image_symm _).symm]
      exact hc.image e.symm e.symm.continuous.continuousOn
    · rw [← hH]
      exact preimage_mono hh
    · change IsCompact (closure ((e ⁻¹' r.domain t) \ gluingHalfSpace j))
      rw [← hH, ← preimage_sdiff]
      change IsCompact (closure (e.toHomeomorph ⁻¹' (r.domain t \ gluingHalfSpace (Fin.last (k+2)))))
      rw [← e.toHomeomorph.preimage_closure]
      exact e.toHomeomorph.isCompact_preimage.mpr hK
    · rw [← hH, mem_preimage]
      change e (e.symm (r.pole t)) ∈ _
      rwa [e.apply_symm_apply]
  · exact (hScore 0 (by simp)).trans r.score_zero

theorem OutwardReference.withVertical_score {k : ℕ} (r : OutwardReference k (Fin.last (k+2)))
    (j : Fin (k+3)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (r.withVertical j).score t = r.score t :=
  wolff_outwardVerticalSwap_preimage j (r.geometry t ht).1 _

/-- A family of references constructed with the last coordinate vertical
gives a physical rule with the original three-dimensional vertical axis
retained at every exact zero section. -/
def MarkedPhysicalRule.ofLastVertical
    (Ref : ℕ → Type u) (family : {k : ℕ} → Ref k → OutwardReference k (Fin.last (k+2)))
    (seed : Ref 0) (seed_pos : 0 < (family seed).score 1)
    (raise : {k : ℕ} → Ref k → ℝ → Ref (k+1))
    (raise_bound : ∀ {k : ℕ} (r : Ref k) {ε : ℝ}, 0 < ε →
      (family r).score 1-ε ≤ (family (raise r ε)).score 1) : MarkedPhysicalRule where
  vertical k := ⟨2, by omega⟩
  vertical_succ _ := Fin.ext rfl
  Ref := Ref
  family r := (family r).withVertical ⟨2, by omega⟩
  seed := seed
  seed_pos := by
    simpa only [OutwardReference.withVertical_score _ _ (show (1:ℝ) ∈ Icc 0 1 by simp)] using seed_pos
  raise := raise
  raise_bound := by
    intro k r ε h
    simpa only [OutwardReference.withVertical_score _ _ (show (1:ℝ) ∈ Icc 0 1 by simp)] using raise_bound r h

/-- Choose a successor among the actual references supplied for each
positive loss. The marked recursion uses exactly those certified losses. -/
def MarkedPhysicalRule.ofLastVerticalExists
    (Ref : ℕ → Type u) (family : {k : ℕ} → Ref k → OutwardReference k (Fin.last (k+2)))
    (seed : Ref 0) (seed_pos : 0 < (family seed).score 1)
    (raise_exists : ∀ {k : ℕ} (r : Ref k) {ε : ℝ}, 0 < ε →
      ∃ s : Ref (k+1), (family r).score 1-ε ≤ (family s).score 1) : MarkedPhysicalRule := by
  classical
  let raise {k : ℕ} (r : Ref k) (ε : ℝ) : Ref (k+1) :=
    if h : 0 < ε then Classical.choose (raise_exists r h)
    else Classical.choose (raise_exists r (zero_lt_one : (0:ℝ) < 1))
  apply ofLastVertical Ref family seed seed_pos raise
  intro k r ε h
  simpa only [raise, dite_eq_left h] using Classical.choose_spec (raise_exists r h)

end

end ABG5
