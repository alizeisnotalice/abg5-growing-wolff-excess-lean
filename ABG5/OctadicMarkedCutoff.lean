module

public import ABG5.OctadicFrozenLayout
public import ABG5.ResetAddressCharts
public import ABG5.PhaseUniformization

/-! Hereditary geometry of an actual marked predecessor at a fixed amplitude. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Pointwise

noncomputable section

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]

/-- Root and one-step local equalities for the marked support hierarchy.
The child equality refers to the frozen domain before the child and the
actual added generator piece, both in the physical coordinates. -/
structure MarkedCutoffLayout (G : ResetMotion (n+1) X I) (t : X) where
  support : List I → Set (Ambient (n+1))
  frozen : List I → Set (Ambient (n+1))
  root_support : support [] = univ
  root_frozen : frozen [] = G.base ∪ G.piece t []
  nested : ∀ w i, support (w ++ [i]) ⊆ support w
  disjoint : ∀ v w, ¬ v <+: w → ¬ w <+: v → Disjoint (support v) (support w)
  piece_supported : ∀ w, G.piece t w ⊆ support w
  child_frozen : ∀ w i x, x ∈ support (w ++ [i]) →
    (x ∈ frozen (w ++ [i]) ↔ x ∈ frozen w ∨ x ∈ G.piece t (w ++ [i]))

structure MarkedCutoffHierarchy (G : ResetMotion (n+1) X I) (t : X) (b η : ℝ)
    extends MarkedCutoffLayout G t where
  chart : ∀ w i, ThinOutwardResetChart (frozen w) (G.fluid t) (support (w ++ [i])) b η

/-- In a marked carry-over chart the literal local model is the new
prototype with its inward half-space. The old flat chart supplies the
one-step union equality used by the hierarchy. -/
theorem ThinOutwardResetChart.child_frozen_eq {F D S V P : Set (Ambient (n+1))}
    {b η : ℝ} (C : ThinOutwardResetChart F D S b η)
    (hV : V = C.pose '' upperHalfSpace n ∪ P)
    {x : Ambient (n+1)} (hx : x ∈ S) :
    x ∈ V ↔ x ∈ F ∨ x ∈ P := by
  rw [C.support_eq] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [hV, mem_union, C.pose.injective.mem_set_image, C.flat z hz]
  rfl

theorem ResetMotion.width_le_of_prefix (G : ResetMotion (n+1) X I) (t : X)
    {v w : List I} (h : v <+: w) : G.siteWidth t w ≤ G.siteWidth t v := by
  obtain ⟨s,rfl⟩ := h
  rw [G.siteWidth_append]
  exact mul_le_of_le_one_right (G.siteWidth_bounds t v).1 (G.siteWidth_le_one t s)

theorem ResetMotion.mem_widthCutoff_iff (G : ResetMotion (n+1) X I) (t : X) (m : ℕ)
    (x : Ambient (n+1)) : x ∈ G.widthCutoff t m ↔
    x ∈ G.base ∨ ∃ w, resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ G.piece t w := by
  simp [ResetMotion.widthCutoff]

private theorem prefixes_snoc {w v : List I} {i : I} (h : v <+: w ++ [i]) :
    v = w ++ [i] ∨ v <+: w := by
  by_cases he : v = w ++ [i]
  · exact Or.inl he
  obtain ⟨s, hs⟩ := h
  have hne : s ≠ [] := by
    intro hn
    simp [hn] at hs
    exact he hs
  have hlen : v.length ≤ w.length := by
    have hlen := congrArg List.length hs
    simp only [List.length_append, List.length_singleton] at hlen
    have hspos := List.length_pos_iff.mpr hne
    omega
  have hpre : w <+: w ++ [i] := ⟨[i],rfl⟩
  exact Or.inr (List.prefix_of_prefix_length_le (show v <+: w ++ [i] from ⟨s,hs⟩) hpre hlen)

namespace MarkedCutoffLayout

variable {G : ResetMotion (n+1) X I} {t : X}
    (H : MarkedCutoffLayout G t)

/-- Support inclusion along any ancestor follows from the immediate
parent containment. -/
theorem support_mono_prefix {v w : List I} (h : v <+: w) : H.support w ⊆ H.support v := by
  obtain ⟨s,rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s i ih =>
      rw [← List.append_assoc]
      exact (H.nested (v ++ s) i).trans ih

/-- Within one marked support, the local frozen model agrees exactly with
the union of the activated generator and its ancestors. -/
theorem frozen_iff_ancestors {w : List I} {x : Ambient (n+1)} (hx : x ∈ H.support w) :
    x ∈ H.frozen w ↔ x ∈ G.base ∨ ∃ v, v <+: w ∧ x ∈ G.piece t v := by
  induction w using List.reverseRecOn with
  | nil =>
      rw [H.root_frozen, mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨[],List.prefix_rfl,h⟩
      · rintro (h | ⟨v,hv,h⟩)
        · exact Or.inl h
        · obtain ⟨s,hs⟩ := hv
          have hv' : v = [] := (List.append_eq_nil_iff.mp hs).1
          exact Or.inr (hv' ▸ h)
  | append_singleton w i ih =>
      rw [H.child_frozen w i x hx, ih (H.nested w i hx)]
      constructor
      · rintro ((h | ⟨v,hv,h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨v,hv.trans ⟨[i],rfl⟩,h⟩
        · exact Or.inr ⟨w++[i],List.prefix_rfl,h⟩
      · rintro (h | ⟨v,hv,h⟩)
        · exact Or.inl (Or.inl h)
        · rcases prefixes_snoc hv with he | hp
          · exact Or.inr (he ▸ h)
          · exact Or.inl (Or.inr ⟨v,hp,h⟩)

end MarkedCutoffLayout

namespace MarkedCutoffHierarchy

variable {G : ResetMotion (n+1) X I} {t : X} {b η : ℝ}
    (H : MarkedCutoffHierarchy G t b η)

/-- Prune the support hierarchy at the actual physical width used in the
predecessor cutoff. Every discarded support is represented by the empty
set, so it contributes no child chart or clipping constraint. -/
def activeSupport (m : ℕ) (w : List I) : Set (Ambient (n+1)) :=
  if resetOctadicSide m ≤ G.siteWidth t w then H.support w else ∅

private theorem activeWidth_ancestor {m : ℕ} {v w : List I} (h : v <+: w)
    (hw : resetOctadicSide m ≤ G.siteWidth t w) : resetOctadicSide m ≤ G.siteWidth t v :=
  hw.trans (G.width_le_of_prefix t h)

private theorem mem_activeSupport_iff {m : ℕ} {w : List I} {x : Ambient (n+1)} :
    x ∈ H.activeSupport m w ↔ resetOctadicSide m ≤ G.siteWidth t w ∧ x ∈ H.support w := by
  classical
  by_cases h : resetOctadicSide m ≤ G.siteWidth t w <;> simp [activeSupport,h]

private theorem activeSupport_root (m : ℕ) : H.activeSupport m [] = univ := by
  have hh : resetOctadicSide m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp [activeSupport, H.root_support, hh]

private theorem activeSupport_frozen_subset (m : ℕ) (w : List I) {x : Ambient (n+1)}
    (hx : x ∈ H.activeSupport m w) (hf : x ∈ H.frozen w) : x ∈ G.widthCutoff t m := by
  obtain ⟨hw,hS⟩ := H.mem_activeSupport_iff.mp hx
  rw [G.mem_widthCutoff_iff]
  rcases (H.toMarkedCutoffLayout.frozen_iff_ancestors hS).mp hf with h | ⟨v,hv,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,activeWidth_ancestor hv hw,h⟩

private theorem activeSupport_child_cover (m : ℕ) (w : List I) {x : Ambient (n+1)}
    (hx : x ∈ H.activeSupport m w) (hD : x ∈ G.widthCutoff t m) (hf : x ∉ H.frozen w) :
    ∃ i, x ∈ H.activeSupport m (w ++ [i]) := by
  obtain ⟨_,hS⟩ := H.mem_activeSupport_iff.mp hx
  obtain hb | ⟨v,hv,hpiece⟩ := (G.mem_widthCutoff_iff t m x).mp hD
  · exact (hf ((H.toMarkedCutoffLayout.frozen_iff_ancestors hS).mpr (Or.inl hb))).elim
  by_cases hpre : v <+: w
  · exact (hf ((H.toMarkedCutoffLayout.frozen_iff_ancestors hS).mpr (Or.inr ⟨v,hpre,hpiece⟩))).elim
  have hvS := H.piece_supported v hpiece
  have hwv : w <+: v := by
    by_contra h
    exact Set.disjoint_left.mp (H.disjoint w v h hpre) hS hvS
  obtain ⟨s,rfl⟩ := hwv
  cases s with
  | nil => exact (hpre (by simp)).elim
  | cons i s =>
      have hp : w ++ [i] <+: w ++ i :: s := ⟨s,by simp [List.append_assoc]⟩
      exact ⟨i,H.mem_activeSupport_iff.mpr ⟨activeWidth_ancestor hp hv,
        H.toMarkedCutoffLayout.support_mono_prefix hp hvS⟩⟩

theorem resetDoublePyramid_empty (b : ℝ) : resetDoublePyramid (∅ : Set (Ambient n)) b = ∅ := by
  ext x
  have hh : resetWall (∅ : Set (Ambient n)) x = 0 := by
    unfold resetWall
    exact infDist_zero_of_mem (by simp)
  simp only [resetDoublePyramid, hh, mul_zero, mem_ofPred_eq, Set.mem_empty_iff_false]
  exact iff_false_intro (not_lt.mpr (abs_nonneg (x (Fin.last n))))

def emptyThinResetChart (F D : Set (Ambient (n+1))) :
    ThinOutwardResetChart F D ∅ b η where
  base := ∅
  pose := IsometryEquiv.refl _
  support_eq := by rw [resetDoublePyramid_empty, image_empty]
  flat := by rw [resetDoublePyramid_empty]; simp
  thin := by rw [resetDoublePyramid_empty]; simp

/-- The same actual chart works for the pruned domain. Only the added
fluid shrinks; the fixed local model and its flat side are unchanged. -/
def activeSupport_chart (m : ℕ) (w : List I) (i : I) :
    ThinOutwardResetChart (H.frozen w) (G.widthCutoff t m) (H.activeSupport m (w++[i])) b η := by
  classical
  by_cases h : resetOctadicSide m ≤ G.siteWidth t (w++[i])
  · have C := H.chart w i
    exact {
      base := C.base
      pose := C.pose
      support_eq := by simpa [activeSupport,h] using C.support_eq
      flat := C.flat
      thin := fun z hz hDz hzF ↦ C.thin z hz (G.widthCutoff_subset_fluid t m hDz) hzF }
  · rw [activeSupport, ite_eq_right h]
    exact emptyThinResetChart ..

/-- The actual physical-width cutoffs inherit the same clipped local
models. No uniform phase-model premise on the cutoffs is needed. -/
theorem widthCutoff_localModels
    {B q K M ε σ : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hη : 0 < η) (hηb : 2*η < b) (hM : 0 < M)
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1) (hFrozenSmall : 2*σ ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η)+σ)*(2*M) ≤ ε)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ H.support w, ∀ y ∈ H.support w, dist x y ≤ B*q^w.length)
    (hmodels : ∀ w z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (H.frozen w) V (ball z r) (σ*r))
    (hne : ∀ w, (H.frozen w).Nonempty) (m : ℕ) :
    ∀ z ∈ frontier (G.widthCutoff t m), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison (G.widthCutoff t m) V (ball z (M*r)) (ε*r) :=
  reset_local_models_of_nested_thin_charts_and_frozen_models (H.activeSupport m) H.frozen
    (H.activeSupport_root m) hB hq hq₁ hη hηb hM hResetSmall hFrozenSmall hsmall
    (fun w hw x hx y hy ↦ hdiam w hw x (H.mem_activeSupport_iff.mp hx).2
      y (H.mem_activeSupport_iff.mp hy).2)
    hmodels hne (fun w _ hx hf ↦ H.activeSupport_frozen_subset m w hx hf)
    (fun w _ hx hd hf ↦ H.activeSupport_child_cover m w hx hd hf)
    (H.activeSupport_chart m)


/-- The same comparison works for the full fluid by keeping every
physical support. -/
theorem full_fluid_localModels
    {B q K M ε σ : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hη : 0 < η) (hηb : 2*η < b) (hM : 0 < M)
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1) (hFrozenSmall : 2*σ ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η)+σ)*(2*M) ≤ ε)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ H.support w, ∀ y ∈ H.support w, dist x y ≤ B*q^w.length)
    (hmodels : ∀ w z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (H.frozen w) V (ball z r) (σ*r))
    (hne : ∀ w, (H.frozen w).Nonempty) :
    ∀ z ∈ frontier (G.fluid t), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison (G.fluid t) V (ball z (M*r)) (ε*r) := by
  have hFluid (x : Ambient (n+1)) : x ∈ G.fluid t ↔ x ∈ G.base ∨ ∃ w, x ∈ G.piece t w := by
    rw [G.fluid_eq_motionDomain]
    simp only [motionDomain, mem_union, mem_iUnion, ResetMotion.piece]
  refine reset_local_models_of_nested_thin_charts_and_frozen_models H.support H.frozen
    H.root_support hB hq hq₁ hη hηb hM hResetSmall hFrozenSmall hsmall hdiam hmodels hne
    (fun w x hx hf ↦ (hFluid x).mpr ?_) (fun w x hx hd hf ↦ ?_) H.chart
  · rcases (H.toMarkedCutoffLayout.frozen_iff_ancestors hx).mp hf with h | ⟨v,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨v,h⟩
  obtain hb | ⟨v,hv⟩ := (hFluid x).mp hd
  · exact (hf ((H.toMarkedCutoffLayout.frozen_iff_ancestors hx).mpr (Or.inl hb))).elim
  by_cases hp : v <+: w
  · exact (hf ((H.toMarkedCutoffLayout.frozen_iff_ancestors hx).mpr (Or.inr ⟨v,hp,hv⟩))).elim
  have hwv : w <+: v := by
    by_contra h
    exact Set.disjoint_left.mp (H.disjoint w v h hp) hx (H.piece_supported v hv)
  obtain ⟨s,rfl⟩ := hwv
  cases s with
  | nil => exact (hp (by simp)).elim
  | cons i s => exact ⟨i,H.toMarkedCutoffLayout.support_mono_prefix (show w ++ [i] <+: w ++ i::s from
      ⟨s,by simp [List.append_assoc]⟩) (H.piece_supported _ hv)⟩

end MarkedCutoffHierarchy

namespace MarkedCutoffLayout

variable {G : ResetMotion (n+1) X I} {t : X} (H : MarkedCutoffLayout G t)

/-- If the marked generator and its first-level supports fit the same
thin closed root, all nonpositive fluid points do. -/
theorem nonpositive_fluid_subset_thin_root
    (hBase : G.base = upperHalfSpace n) {c : ℝ}
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c) :
    G.fluid t \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c := by
  rintro x ⟨hx,hlow⟩
  rw [G.fluid_eq_motionDomain] at hx
  rcases hx with h | h
  · exact (hlow (hBase ▸ h)).elim
  obtain ⟨w,hw⟩ := mem_iUnion.mp h
  change x ∈ G.piece t w at hw
  cases w with
  | nil => exact hGen ⟨hw,hlow⟩
  | cons i v => exact hFirst i (H.support_mono_prefix (show [i] <+: i::v from
      ⟨v,rfl⟩) (H.piece_supported _ hw))

end MarkedCutoffLayout

/-- The thin unit double pyramid enforces the actual wall-distance
envelope rather than merely a uniform height bound. -/
theorem depth_of_mem_closedThinPyramid_unit {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) {x : Ambient (n+1)}
    (hx : x ∈ closedThinPyramid 0 1 c) :
    -c*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x := by
  have hHt : pyramidHeight 0 x = |planarHeight x| := by
    simp only [pyramidHeight, planarHeight, PiLp.zero_apply, sub_zero]
  rcases hc.eq_or_lt with he | hc'
  · subst c
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
    have h := (hx i).2
    rw [hHt, zero_mul] at h
    have ht := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    simp [ht]
  have hQ : (sweepUnitBase n)ᶜ.Nonempty := by
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
    refine ⟨WithLp.toLp 2 (fun _ ↦ (1:ℝ)), ?_⟩
    intro hh
    have h : |(1:ℝ)| < 1/2 := hh i
    norm_num at h
  have hD : |planarHeight x|/c ≤ infDist (dropLast x) (sweepUnitBase n)ᶜ := by
    apply (le_infDist hQ).mpr
    intro y hy
    have hwall : ∃ i : Fin n, 1/2 ≤ |y i| := by
      by_contra! h
      exact hy h
    obtain ⟨i,hi⟩ := hwall
    have ht := (hx i).2
    rw [hHt] at ht
    have hCoord : |y i-(dropLast x) i| ≤ dist (dropLast x) y := by
      rw [dist_comm]
      simpa only [Real.dist_eq] using PiLp.dist_apply_le y (dropLast x) i
    have hAbs := abs_sub_abs_le_abs_sub (y i) ((dropLast x) i)
    have hFit : pyramidWallGap 0 1 i x ≤ dist (dropLast x) y := by
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero]
      change |y i|-|x i.castSucc| ≤ |y i-x i.castSucc| at hAbs
      change |y i-x i.castSucc| ≤ _ at hCoord
      linarith
    exact ((div_le_iff₀ hc').mpr (by simpa only [mul_comm c] using ht)).trans hFit
  have h := (div_le_iff₀ hc').mp hD
  linarith [neg_abs_le (planarHeight x)]

namespace MarkedCutoffHierarchy

variable {G : ResetMotion (n+1) X I} {t : X} {b η : ℝ}
    (H : MarkedCutoffHierarchy G t b η)

/-- The predecessor carries the wall-depth hypothesis of the physical
sweep by the first-level nested-support geometry. -/
theorem actual_fluid_depth (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c : ℝ} (hc : 0 ≤ c)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c) :
    ∀ x ∈ G.fluid t, -c*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x := by
  intro x hx
  by_cases hp : x ∈ upperHalfSpace n
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) infDist_nonneg).trans
      (show 0 < planarHeight x from hp).le
  exact depth_of_mem_closedThinPyramid_unit hn hc (H.toMarkedCutoffLayout.nonpositive_fluid_subset_thin_root hBase
    hGen hFirst ⟨hx,hp⟩)

/-- The actual nonpositive perturbation is compactly carried by the same
root. -/
theorem actual_fluid_compact_perturbation (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c : ℝ} (hc : 0 ≤ c)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c) :
    IsCompact (closure (G.fluid t \ upperHalfSpace n)) := by
  have h := H.toMarkedCutoffLayout.nonpositive_fluid_subset_thin_root hBase hGen hFirst
  have hsub : closedThinPyramid (0 : Ambient (n+1)) 1 c ⊆
      ball 0 (((n:ℝ)+2)*((1+c)*1)) := closedThinPyramid_subset_ball hn (by norm_num) hc
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_ball.subset (h.trans hsub)).closure


theorem actual_fluid_floor (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c : ℝ} (hc : 0 ≤ c)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c) :
    ∀ x ∈ G.fluid t, -(c/2) ≤ planarHeight x := by
  intro x hx
  by_cases hp : x ∈ upperHalfSpace n
  · have hh : 0 < planarHeight x := hp
    linarith
  have ht := H.toMarkedCutoffLayout.nonpositive_fluid_subset_thin_root hBase hGen hFirst ⟨hx,hp⟩
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
  have he : pyramidHeight 0 x = |planarHeight x| := by
    simp only [pyramidHeight, planarHeight, PiLp.zero_apply, sub_zero]
  have hL := (ht i).2
  rw [he] at hL
  have hg : pyramidWallGap 0 1 i x ≤ 1/2 := by
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, one_div]
    linarith [abs_nonneg (x i.castSucc)]
  linarith [mul_le_mul_of_nonneg_left hg hc, neg_abs_le (planarHeight x)]

/-- The same root classifies the whole actual frontier. Outside the
aperture every frontier point lies on the original horizontal plane. -/
theorem actual_fluid_aperture_carrier (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c bA : ℝ} (hc : 0 ≤ c) (hA : c < bA)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c) :
    frontier (G.fluid t) ⊆ rootDoublePyramid 0 1 bA ∪ {x | planarHeight x = 0} := by
  intro x hx
  by_cases h0 : planarHeight x = 0
  · exact Or.inr h0
  have hUp : upperHalfSpace n ⊆ G.fluid t := hBase ▸ (show G.base ⊆ G.fluid t from
    fun _ h ↦ (mem_repeatedResetFluid_iff ..).mpr (Or.inl h))
  have hN : planarHeight x < 0 := by
    refine (le_of_not_gt (fun h ↦ hx.2 ?_)).lt_of_ne h0
    rw [(G.open_fluid t).interior_eq]
    exact hUp h
  have hD := H.actual_fluid_depth hn hBase hc hGen hFirst
  have hcont : Continuous fun x : Ambient (n+1) ↦ infDist (dropLast x) (sweepUnitBase n)ᶜ :=
    (continuous_infDist_pt ..).comp (continuous_dropLast n)
  have he : G.fluid t ⊆ {z | -c*infDist (dropLast z) (sweepUnitBase n)ᶜ ≤ planarHeight z} :=
    fun _ hz ↦ hD _ hz
  have hh := closure_minimal he (isClosed_le (continuous_const.mul hcont) continuous_planarHeight)
    (frontier_subset_closure hx)
  have hQ : dropLast x ∈ sweepUnitBase n := by
    by_contra hn'
    have hd : infDist (dropLast x) (sweepUnitBase n)ᶜ = 0 := infDist_zero_of_mem hn'
    change -c*infDist (dropLast x) (sweepUnitBase n)ᶜ ≤ planarHeight x at hh
    rw [hd, mul_zero] at hh
    exact hN.not_ge hh
  exact Or.inl (sweep_frontier_over_unitBase_in_root (G.open_fluid t) hUp hc hA hD ⟨hQ,hx⟩)

/-- The full rooted aperture has positive entrance flux, and hence
positive mass from every positive-height pole. The hypotheses use the
actual thin root and the bilateral model after resetting. -/
theorem actual_fluid_aperture_mass
    (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c bA K M ε : ℝ} (hc : 0 ≤ c) (hbA : 0 < bA) (hShallow : c/2 ≤ bA/8)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hModels : ∀ z ∈ frontier (G.fluid t), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison (G.fluid t) V (ball z (M*r)) (ε*r))
    {p : Ambient (n+1)} (hp : p ∈ upperHalfSpace n) :
    harmonicMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA) ≠ 0 := by
  have hUp : upperHalfSpace n ⊆ G.fluid t := hBase ▸ (show G.base ⊆ G.fluid t from
    fun _ h ↦ (mem_repeatedResetFluid_iff ..).mpr (Or.inl h))
  have hFloor := H.actual_fluid_floor hn hBase hc hGen hFirst
  have hOpen := G.open_fluid t
  have hPhase := outwardPhaseModels_of_localModels hOpen hUp (⟨_,hFloor⟩)
    hK hM hε hεK hModels
  obtain ⟨x,hx,_,hBall⟩ := centeredDoublePyramid_anchor_of_floor hOpen hUp hbA hShallow hFloor
  obtain ⟨C,hC,hFlux⟩ := planarEntranceMeasure_doubling_of_bilateral_phase_models n hK hM hε hεK
  have hR : 0 < bA/(8*(1+bA)) := by positivity
  have hpFlux : 0 < planarEntranceMeasure hOpen (rootDoublePyramid 0 1 bA) :=
    (hFlux hOpen hPhase.connected hUp hFloor hModels x hx _ hR).1.trans_le (measure_mono hBall)
  have hEq := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous hOpen hUp hFloor hp
  exact fun hNull ↦ hpFlux.ne' (hEq.2 hNull)

/-- A coded physical predecessor has an exact local exponent for its
finite-pole Brownian aperture law, with mass positivity derived from the
actual root geometry. -/
theorem actual_fluid_aperture_rate
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (hn : 0 < n) (hBase : G.base = upperHalfSpace n)
    {c bA K M ε : ℝ} (hc : 0 ≤ c) (hbA : 0 < bA) (hShallow : c/2 ≤ bA/8)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hModels : ∀ z ∈ frontier (G.fluid t), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
      UniformPhaseModel V K ∧ BilateralPhaseComparison (G.fluid t) V (ball z (M*r)) (ε*r))
    {p : Ambient (n+1)} (hp : p ∈ upperHalfSpace n) (root : Measure (ℕ → I))
    [IsProbabilityMeasure root]
    (C : AddressMetricCoding root (harmonicApertureMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA)))
    {L a q : ℝ} {side : I → ℝ} (hL : 0 < L) (ha : 0 < a) (hq : q < 1)
    (hSide : ∀ i, 0 < side i ∧ side i ≤ q) (hPower : AddressPowerComparison root root L a)
    (hMoments : AddressMarginalMoments root L a side) (hTrap : AddressBallTrap C side) :
    ∃ ν : Measure (ℕ → I), IsProbabilityMeasure ν ∧ Ergodic (addressShift 1) ν ∧
      let h := ∫ x, addressInfiniteConditionalInformation ν x ∂ν
      let χ := ∫ x, addressLogContraction side x ∂ν
      0 ≤ h ∧ 0 < χ ∧
      ∀ᵐ x ∂harmonicApertureMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA),
        Tendsto (localDimensionQuotient
          (harmonicApertureMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA)) x)
          (𝓝[>] 0) (𝓝 (h/χ)) := by
  obtain ⟨ν,hν,hErg,_,_,_,hh,hχ,hd⟩ := ae_harmonicAperture_localDimension
    (G.fluid t) p (rootDoublePyramid 0 1 bA)
    (H.actual_fluid_aperture_mass hn hBase hc hbA hShallow hGen hFirst hK hM hε hεK hModels hp)
    root C hL ha hq hSide hPower hMoments hTrap
  exact ⟨ν,hν,hErg,hh,hχ,hd⟩


/-- Inherited, clipped model comparisons give one global phase constant
for every actual physical width cutoff. This constructs the geometric
input of the literal frozen sweep. -/
theorem exists_sweepPredecessorGeometry
    (hn : 0 < n) (hBase : G.base = upperHalfSpace n) {c : ℝ} (hc : 0 ≤ c)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 c)
    (hFirst : ∀ i, H.support [i] ⊆ closedThinPyramid 0 1 c)
    {B q K M ε σ : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hη : 0 < η) (hηb : 2*η < b)
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1) (hFrozenSmall : 2*σ ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η)+σ)*(2*M) ≤ ε)
    (hdiam : ∀ w, w ≠ [] → ∀ x ∈ H.support w, ∀ y ∈ H.support w, dist x y ≤ B*q^w.length)
    (hmodels : ∀ w z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (H.frozen w) V (ball z r) (σ*r))
    (hne : ∀ w, (H.frozen w).Nonempty) :
    ∃ L : ℝ, 3 ≤ L ∧ SweepPredecessorGeometry G t L c := by
  have hM₀ : 0 < M :=
    (mul_pos (by linarith : 0 < K+3) (by linarith : 0 < 32*K)).trans_le hM
  have hUp : upperHalfSpace n ⊆ G.base := hBase.ge
  have hFloor := H.actual_fluid_floor hn hBase hc hGen hFirst
  obtain ⟨L, hL, hUniform⟩ := uniformPhaseModel_of_local_models (E := Ambient (n+1)) hK hM hε hεK
  refine ⟨max L 3, le_max_right _ _, hUp, H.actual_fluid_depth hn hBase hc hGen hFirst, ?_⟩
  intro m
  let D := G.widthCutoff t m
  have hOpen := G.isOpen_widthCutoff t m
  have hDUp : upperHalfSpace n ⊆ D := hUp.trans subset_union_left
  have hIn : D.Nonempty := ⟨horizontalLayer 1 0, hDUp (by
    change 0 < (horizontalLayer 1 (0 : Ambient n)).ofLp (Fin.last n)
    simp)⟩
  have hDL : ∀ y ∈ D, -(c/2) ≤ planarHeight y :=
    fun y hy ↦ hFloor y (G.widthCutoff_subset_fluid t m hy)
  have hBox : closure D ⊆ {y | -(c/2) ≤ planarHeight y} :=
    closure_minimal (fun _ hy ↦ hDL _ hy) (isClosed_le continuous_const continuous_planarHeight)
  have hOut : (closure D)ᶜ.Nonempty := by
    refine ⟨horizontalLayer (-(c/2)-1) 0, fun hy ↦ ?_⟩
    have hh := hBox hy
    change -(c/2) ≤ planarHeight (horizontalLayer (-(c/2)-1) (0 : Ambient n)) at hh
    have he : planarHeight (horizontalLayer (-(c/2)-1) (0 : Ambient n)) = -(c/2)-1 :=
      horizontalLayer_height ..
    rw [he] at hh
    linarith
  have hLoc := H.widthCutoff_localModels hB hq hq₁ hη hηb hM₀
    hResetSmall hFrozenSmall hsmall hdiam hmodels hne m
  exact (hUniform hOpen hIn hOut hLoc).mono_constant (zero_lt_one.trans_le hL) (le_max_left _ _)

end MarkedCutoffHierarchy


theorem resetWall_smul_positive (Q : Set (Ambient n)) {l : ℝ} (hl : 0 < l)
    (x : Ambient (n+1)) : resetWall (l • Q) (l • x) = l*resetWall Q x := by
  have hC : (l • Q)ᶜ = l • Qᶜ := by
    ext y
    simp only [mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  have hD : dropLast (l • x) = l • dropLast x := rfl
  rw [resetWall, resetWall, hC, hD, infDist_smul₀, Real.norm_of_nonneg hl.le]

theorem resetDoublePyramid_smul_positive (Q : Set (Ambient n)) {l b : ℝ} (hl : 0 < l) :
    l • resetDoublePyramid Q b = resetDoublePyramid (l • Q) b := by
  ext y
  obtain ⟨x,rfl⟩ := (Homeomorph.smulOfNeZero l hl.ne' : Ambient (n+1) ≃ₜ Ambient (n+1)).surjective y
  change l • x ∈ l • resetDoublePyramid Q b ↔ l • x ∈ resetDoublePyramid (l • Q) b
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne', smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  change |x (Fin.last n)| < b*resetWall Q x ↔ |(l • x) (Fin.last n)| < b*resetWall (l • Q) (l • x)
  rw [resetWall_smul_positive Q hl]
  have he : |(l • x) (Fin.last n)| = l*|x (Fin.last n)| := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl]
  rw [he, mul_left_comm b l, mul_lt_mul_iff_of_pos_left hl]

/-- Transport a marked flat thin chart by a physical similarity. Its
new frame is an isometry and its basal set carries the physical scale. -/
def ThinOutwardResetChart.exitSimilarity_image {F D S : Set (Ambient (n+1))} {b η : ℝ}
    (C : ThinOutwardResetChart F D S b η) (a : Ambient (n+1)) {l : ℝ} (hl : 0 < l)
    (O : Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    let e := exitSimilarity a hl O
    ThinOutwardResetChart (e '' F) (e '' D) (e '' S) b η := by
  let e := exitSimilarity a hl O
  let L := C.pose.toRealAffineIsometryEquiv.linearIsometryEquiv
  let p : Ambient (n+1) ≃ᵢ Ambient (n+1) :=
    (L.trans O).toIsometryEquiv.trans (IsometryEquiv.addLeft (e (C.pose 0)))
  have hPose (z : Ambient (n+1)) : p (l • z) = e (C.pose z) := by
    have hh := C.pose.toRealAffineIsometryEquiv.map_vadd (0 : Ambient (n+1)) z
    change C.pose (z+0) = L z + C.pose 0 at hh
    rw [add_zero] at hh
    change e (C.pose 0)+O (L (l • z)) = e (C.pose z)
    rw [hh]
    change (a+l • O (C.pose 0))+O (L (l • z)) = a+l • O (L z+C.pose 0)
    simp only [LinearIsometryEquiv.map_smul, map_add, smul_add]
    abel
  refine {
    base := l • C.base
    pose := p
    support_eq := ?_
    flat := ?_
    thin := ?_
  }
  · rw [← resetDoublePyramid_smul_positive C.base hl]
    refine (congrArg (fun A ↦ e '' A) C.support_eq).trans ?_
    rw [image_image]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨l • z,⟨z,hz,rfl⟩,hPose z⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,(hPose z).symm⟩
  · intro y hy
    rw [← resetDoublePyramid_smul_positive C.base hl] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [hPose, e.injective.mem_set_image, C.flat z hz, PiLp.smul_apply, smul_eq_mul,
      mul_pos_iff_of_pos_left hl]
  · intro y hy hyD hyF
    rw [← resetDoublePyramid_smul_positive C.base hl] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [hPose, e.injective.mem_set_image] at hyD hyF
    rw [resetWall_smul_positive C.base hl, PiLp.smul_apply, smul_eq_mul]
    convert mul_le_mul_of_nonneg_left (C.thin z hz hyD hyF) hl.le using 1
    ring


namespace ResetMotion

variable (G : ResetMotion (n+1) X I) (t : X)

/-- Every word has positive width at the selected nondegenerate
amplitude. -/
theorem positive_word_width (h : ∀ i, 0 < G.ratio t i) (w : List I) :
    0 < G.siteWidth t w := by
  induction w with
  | nil => simp
  | cons i w ih => rw [siteWidth_cons]; exact mul_pos (h i) ih

/-- The true word homeomorphism at the selected positive amplitude. -/
def placedWord (h : ∀ i, 0 < G.ratio t i) (w : List I) : Ambient (n+1) ≃ₜ Ambient (n+1) :=
  G.wordSimilarity t w (G.positive_word_width t h w)

theorem placedWord_append (h : ∀ i, 0 < G.ratio t i) (v w : List I) (x : Ambient (n+1)) :
    G.placedWord t h (v ++ w) x = G.placedWord t h v (G.placedWord t h w x) := by
  simp only [placedWord, wordSimilarity_apply, wordMap_append]

theorem placedWord_image_append (h : ∀ i, 0 < G.ratio t i) (v w : List I)
    (P : Set (Ambient (n+1))) :
    G.placedWord t h (v ++ w) '' P = G.placedWord t h v '' (G.placedWord t h w '' P) := by
  rw [image_image]
  exact congrArg (fun f : Ambient (n+1) → Ambient (n+1) ↦ f '' P)
    (funext (G.placedWord_append t h v w))

/-- The word support is the actual transported common physical aperture,
except for the synthetic unbounded root chart. -/
def placedSupport (h : ∀ i, 0 < G.ratio t i) (P : Set (Ambient (n+1))) :
    List I → Set (Ambient (n+1))
  | [] => univ
  | i::w => G.placedWord t h (i::w) '' P

/-- The local frozen domain in the actual word coordinates. -/
def placedFrozen (h : ∀ i, 0 < G.ratio t i) (w : List I) : Set (Ambient (n+1)) :=
  G.placedWord t h w '' (G.base ∪ G.piece t [])

/-- First-generation normalized placement determines all support
containments, disjoint incomparable supports, and local frozen union
equalities for the full recursive word tree. -/
def markedCutoffLayout_of_normalized_sites
    (h : ∀ i, 0 < G.ratio t i) (P : Set (Ambient (n+1)))
    (hPiece : G.piece t [] ⊆ P)
    (hInside : ∀ i, G.placedWord t h [i] '' P ⊆ P)
    (hDis : Pairwise (fun i j => Disjoint (G.placedWord t h [i] '' P) (G.placedWord t h [j] '' P)))
    (hFlat : ∀ i x, x ∈ P → (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)) :
    MarkedCutoffLayout G t := by
  let S := G.placedSupport t h P
  let F := G.placedFrozen t h
  have hNest (w : List I) (i : I) : S (w++[i]) ⊆ S w := by
    cases w with
    | nil => exact subset_univ _
    | cons j w =>
        change G.placedWord t h ((j::w)++[i]) '' P ⊆ G.placedWord t h (j::w) '' P
        rw [G.placedWord_image_append]
        exact image_mono (hInside i)
  have hPref {v w : List I} (hv : v <+: w) : S w ⊆ S v := by
    obtain ⟨s,rfl⟩ := hv
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s i ih =>
        rw [← List.append_assoc]
        exact (hNest _ _).trans ih
  have hDisj (v w : List I) (hv : ¬v <+: w) (hw : ¬w <+: v) : Disjoint (S v) (S w) := by
    induction v generalizing w with
    | nil => exact (hv (List.nil_prefix)).elim
    | cons i v ih =>
        cases w with
        | nil => exact (hw (List.nil_prefix)).elim
        | cons j w =>
            by_cases he : i = j
            · subst j
              have hn₁ : v ≠ [] := by
                intro he
                subst v
                exact hv ⟨w,rfl⟩
              have hn₂ : w ≠ [] := by
                intro he
                subst w
                exact hw ⟨v,rfl⟩
              have hv' : ¬ v <+: w := fun ⟨s,hs⟩ ↦ hv ⟨s,by simp only [List.cons_append, hs]⟩
              have hw' : ¬ w <+: v := fun ⟨s,hs⟩ ↦ hw ⟨s,by simp only [List.cons_append, hs]⟩
              have hE (v : List I) (hn : v ≠ []) :
                  S (i::v) = G.placedWord t h [i] '' S v := by
                cases v with
                | nil => exact (hn rfl).elim
                | cons j s =>
                    exact G.placedWord_image_append t h [i] (j::s) P
              rw [hE v hn₁, hE w hn₂]
              exact (ih _ hv' hw').image (G.placedWord t h [i]).injective.injOn (subset_univ _) (subset_univ _)
            · have hSep : Disjoint (S [i]) (S [j]) := hDis he
              exact hSep.mono (hPref (show [i] <+: i::v from ⟨v,rfl⟩))
                (hPref (show [j] <+: j::w from ⟨w,rfl⟩))
  refine {
    support := S
    frozen := F
    root_support := rfl
    root_frozen := ?_
    nested := hNest
    disjoint := hDisj
    piece_supported := ?_
    child_frozen := ?_
  }
  · have hId : ⇑(G.placedWord t h []) = id := by
      funext z
      rw [placedWord, G.wordSimilarity_apply]
      rfl
    simp only [F, placedFrozen, hId, image_id]
  · intro w
    cases w with
    | nil => exact subset_univ _
    | cons i w =>
        change G.piece t (i::w) ⊆ G.placedWord t h (i::w) '' P
        rw [← List.append_nil (i::w), ← G.image_piece_wordSimilarity t (i::w) []
          (G.positive_word_width t h (i::w)), List.append_nil]
        exact image_mono hPiece
  · intro w i x hx
    have hS : S (w++[i]) = G.placedWord t h (w++[i]) '' P := by
      cases w <;> rfl
    rw [hS] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hE := G.placedWord_append t h w [i] y
    have hP : G.piece t (w++[i]) = G.placedWord t h (w++[i]) '' G.piece t [] := by
      simpa only [List.append_nil, placedWord] using (G.image_piece_wordSimilarity t (w++[i]) []
        (G.positive_word_width t h (w++[i]))).symm
    change G.placedWord t h (w++[i]) y ∈ G.placedWord t h (w++[i]) '' (G.base ∪ G.piece t []) ↔
      G.placedWord t h (w++[i]) y ∈ F w ∨ G.placedWord t h (w++[i]) y ∈ G.piece t (w++[i])
    have h' : G.placedWord t h (w++[i]) y ∈ F w ↔ y ∈ G.base := by
      rw [hE]
      change G.placedWord t h w (G.placedWord t h [i] y) ∈
        G.placedWord t h w '' (G.base ∪ G.piece t []) ↔ _
      rw [(G.placedWord t h w).injective.mem_set_image, hFlat i y hy]
    rw [hP, h', (G.placedWord t h (w++[i])).injective.mem_set_image,
      (G.placedWord t h (w++[i])).injective.mem_set_image, mem_union]


private theorem strictAncestor_snoc_iff (v w : List I) (i : I) :
    StrictResetPrefix v (w++[i]) ↔ v <+: w := by
  constructor
  · rintro ⟨s,hs,h⟩
    rcases prefixes_snoc (show v <+: w++[i] from ⟨s,h⟩) with he | hv
    · have hn := congrArg List.length h
      simp only [he, List.length_append] at hn
      have hz : s.length = 0 := by omega
      exact (hs (List.length_eq_zero_iff.mp hz)).elim
    · exact hv
  · rintro ⟨s,rfl⟩
    exact ⟨s++[i],by simp,by rw [List.append_assoc]⟩

theorem mem_ancestorFluid_snoc (w : List I) (i : I) (x : Ambient (n+1)) :
    x ∈ G.ancestorFluid t (w++[i]) ↔ x ∈ G.base ∨ ∃ v, v <+: w ∧ x ∈ G.piece t v := by
  simp [ancestorFluid, strictAncestor_snoc_iff]

/-- First-level flat markings give the exact old-fluid match in every
literal word window. Descendant and unrelated pieces are handled by the
actual word placement, so the full-fluid relation also holds. -/
theorem normalized_sites_fluid_agreement
    (h : ∀ i, 0 < G.ratio t i) (P : Set (Ambient (n+1)))
    (hPiece : G.piece t [] ⊆ P)
    (hInside : ∀ i, G.placedWord t h [i] '' P ⊆ P)
    (hDis : Pairwise (fun i j => Disjoint (G.placedWord t h [i] '' P) (G.placedWord t h [j] '' P)))
    (hFlat : ∀ i x, x ∈ P → (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base))
    (w : List I) :
    (G.placedWord t h w) ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P := by
  let L := G.markedCutoffLayout_of_normalized_sites t h P hPiece hInside hDis hFlat
  have hS (v : List I) (hv : v ≠ []) : L.support v = G.placedWord t h v '' P := by
    cases v with
    | nil => exact (hv rfl).elim
    | cons i u => rfl
  cases w using List.reverseRecOn with
  | nil =>
      have he : ⇑(G.placedWord t h []) = id := by
        funext z
        rw [placedWord, G.wordSimilarity_apply]
        rfl
      rw [he, preimage_id]
  | append_singleton v i =>
      let f := G.placedWord t h (v++[i])
      change f ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P
      have hOld : f ⁻¹' G.ancestorFluid t (v++[i]) ∩ P = G.base ∩ P := by
        ext x
        by_cases hx : x ∈ P
        · have hChild : f x ∈ L.support (v++[i]) := by
            rw [hS _ (by simp)]
            exact mem_image_of_mem f hx
          have hPar := L.nested v i hChild
          have hEq : f x ∈ L.frozen v ↔ x ∈ G.base := by
            change G.placedWord t h (v++[i]) x ∈
              G.placedWord t h v '' (G.base ∪ G.piece t []) ↔ _
            rw [G.placedWord_append, (G.placedWord t h v).injective.mem_set_image, hFlat i x hx]
          simp only [mem_inter_iff, mem_preimage, hx, and_true, G.mem_ancestorFluid_snoc,
            ← L.frozen_iff_ancestors hPar]
          exact hEq
        · simp [hx]
      have hAway (w : List I) (hA : ¬StrictResetPrefix w (v++[i]))
          (hD : ¬∃ s, w = (v++[i])++s) :
          Disjoint (G.piece t w) (f '' P) := by
        have hvw : ¬ v++[i] <+: w := fun ⟨s,h⟩ ↦ hD ⟨s,h.symm⟩
        have hwv : ¬ w <+: v++[i] := by
          rintro ⟨s,hs⟩
          by_cases he : s = []
          · exact hD ⟨[], by simpa [he] using hs⟩
          · exact hA ⟨s,he,hs⟩
        rw [← hS _ (by simp)]
        exact (L.disjoint w (v++[i]) hwv hvw).mono (L.piece_supported _) Subset.rfl
      exact G.fluid_agrees_of_oldFluid_and_unrelated_caps t (v++[i])
        (G.positive_word_width t h _) P hOld hAway


end ResetMotion

/-- A thin chart depends only on the two phases inside its own support. -/
def ThinOutwardResetChart.of_local_agreement {F D S V U T : Set (Ambient (n+1))}
    {b η : ℝ} (C : ThinOutwardResetChart F D S b η) (hS : T = S)
    (hF : ∀ x ∈ S, x ∈ V ↔ x ∈ F) (hU : ∀ x ∈ S, x ∈ U → x ∈ D) :
    ThinOutwardResetChart V U T b η where
  base := C.base
  pose := C.pose
  support_eq := hS.trans C.support_eq
  flat := by
    intro z hz
    have hs : C.pose z ∈ S :=
      Eq.mpr (congrArg (fun A : Set (Ambient (n+1)) ↦ C.pose z ∈ A) C.support_eq)
        (mem_image_of_mem C.pose hz)
    exact (hF _ hs).trans (C.flat z hz)
  thin := by
    intro z hz hzU hzV
    have hs : C.pose z ∈ S :=
      Eq.mpr (congrArg (fun A : Set (Ambient (n+1)) ↦ C.pose z ∈ A) C.support_eq)
        (mem_image_of_mem C.pose hz)
    exact C.thin z hz (hU _ hs hzU) (fun hf ↦ hzV ((hF _ hs).mpr hf))

/-- Construct the hierarchy of physical thin charts from the normalized
first-level flat markings. The full-fluid side of each chart follows
from exact old/descendant agreement, not from a cutoff assumption. -/
def ResetMotion.markedCutoffHierarchy_of_unit_sites
    (G : ResetMotion (n+1) X I) (t : X) (hn : 0 < n)
    (hBase : G.base = upperHalfSpace n) (h : ∀ i, 0 < G.ratio t i) {b η : ℝ} (hη : 0 ≤ η)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase n) b)
    (hInside : ∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      resetDoublePyramid (sweepUnitBase n) b)
    (hDis : Pairwise (fun i j => Disjoint
      (G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b)
      (G.placedWord t h [j] '' resetDoublePyramid (sweepUnitBase n) b)))
    (hFlat : ∀ i x, x ∈ resetDoublePyramid (sweepUnitBase n) b →
      (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base))
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 η)
    (hFirst : ∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      closedThinPyramid 0 1 η) :
    MarkedCutoffHierarchy G t b η := by
  let P := resetDoublePyramid (sweepUnitBase n) b
  let L := G.markedCutoffLayout_of_normalized_sites t h P hPiece hInside hDis hFlat
  have hThin := L.nonpositive_fluid_subset_thin_root hBase hGen hFirst
  let C : ThinOutwardResetChart G.base (G.fluid t) P b η :=
    { base := sweepUnitBase n
      pose := IsometryEquiv.refl _
      support_eq := by change P = id '' P; rw [image_id]
      flat := fun z _ ↦ by
        change z ∈ G.base ↔ _
        rw [hBase]
        rfl
      thin := fun z _ hU hF ↦ by
        have hF' : z ∉ upperHalfSpace n := by rw [← hBase]; exact hF
        have hzU : z ∈ G.fluid t := hU
        have hd := depth_of_mem_closedThinPyramid_unit hn hη (hThin ⟨hzU,hF'⟩)
        simpa only [resetWall, planarHeight, neg_mul] using hd }
  refine { toMarkedCutoffLayout := L, chart := ?_ }
  intro w i
  let v := w++[i]
  let f := G.placedWord t h v
  have hh : 0 < G.siteWidth t v := G.positive_word_width t h v
  let C' : ThinOutwardResetChart (f '' G.base) (f '' G.fluid t) (f '' P) b η :=
    C.exitSimilarity_image (G.wordMap t v 0) hh (G.wordTurn v)
  have hSupp : L.support v = f '' P := by
    cases w <;> rfl
  have hAgree := G.normalized_sites_fluid_agreement t h P hPiece hInside hDis hFlat v
  exact C'.of_local_agreement hSupp (fun x hx ↦ by
    obtain ⟨y,hy,rfl⟩ := hx
    change f y ∈ G.placedWord t h w '' (G.base ∪ G.piece t []) ↔ f y ∈ f '' G.base
    rw [f.injective.mem_set_image]
    have hf : f y = G.placedWord t h w (G.placedWord t h [i] y) :=
      G.placedWord_append t h w [i] y
    rw [hf, (G.placedWord t h w).injective.mem_set_image]
    exact hFlat i y hy) (fun x hx hxU ↦ by
    obtain ⟨y,hy,rfl⟩ := hx
    have hy' : y ∈ f ⁻¹' G.fluid t ∩ P := ⟨hxU,hy⟩
    rw [hAgree] at hy'
    exact ⟨y, hy'.1,rfl⟩)

/-- Word-local two-phase models are the affine transports of a single
frozen prototype model family. -/
theorem ResetMotion.placedFrozen_localModels
    (G : ResetMotion (n+1) X I) (t : X) (h : ∀ i, 0 < G.ratio t i)
    {K σ : ℝ}
    (hProto : ∀ z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (G.base ∪ G.piece t []) V (ball z r) (σ*r))
    (w : List I) (z : Ambient (n+1)) {r : ℝ} (hr : 0 < r) :
    ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (G.placedFrozen t h w) V (ball z r) (σ*r) := by
  apply localUniformModels_similarity_image (G.placedWord t h w) (G.positive_word_width t h w) _ hProto z r hr
  intro x y
  rw [placedWord, G.wordSimilarity_apply, G.wordSimilarity_apply, G.wordMap_dist]


/-- The normalized physical reset aperture fits the corresponding closed
unit pyramid, with the same slope. -/
theorem unitResetDoublePyramid_subset_closedThin {b : ℝ} (hb : 0 < b) :
    resetDoublePyramid (sweepUnitBase n) b ⊆ closedThinPyramid 0 1 b := by
  intro x hx
  have hBase : dropLast x ∈ sweepUnitBase n := by
    by_contra hn
    have hz : resetWall (sweepUnitBase n) x = 0 := infDist_zero_of_mem hn
    have hh : |x (Fin.last n)| < b*resetWall (sweepUnitBase n) x := hx
    rw [hz, mul_zero] at hh
    exact (not_lt_of_ge (abs_nonneg _)) hh
  intro i
  have hi : |x i.castSucc| < 1/2 := hBase i
  have hGap : 0 ≤ pyramidWallGap 0 1 i x := by
    simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, one_div]
    linarith
  refine ⟨hGap,?_⟩
  have hCell : ∀ j : Fin n, |(dropLast x) j -
      sweepLatticeCenter (g26LatticeOrigin n) 1 (fun _ ↦ 0) j| ≤ (1:ℝ)/2 := by
    have h : dropLast x ∈ sweepMicrocell (g26LatticeOrigin n) 1 (fun _ ↦ 0) := by
      rwa [← sweepUnitBase_eq_microcell]
    exact fun j ↦ (h j).le
  have hWall : resetWall (sweepUnitBase n) x ≤ pyramidWallGap 0 1 i x := by
    rw [resetWall, sweepUnitBase_eq_microcell]
    simpa [pyramidWallGap, sweepLatticeCenter, g26LatticeOrigin, dropLast] using
      sweepMicrocell_depth_le_gap (g26LatticeOrigin n) (zero_lt_one' ℝ) (fun _ ↦ 0) hCell i
  have hAbs : |x (Fin.last n)| < b*resetWall (sweepUnitBase n) x := hx
  simpa only [pyramidHeight, PiLp.zero_apply, sub_zero] using
    hAbs.le.trans (mul_le_mul_of_nonneg_left hWall hb.le)

/-- Diameters of the physical word apertures have the actual width decay,
with a single dimension-dependent bound for the normalized aperture. -/
theorem ResetMotion.placedSupport_diameter_unit
    (G : ResetMotion (n+1) X I) (t : X) (h : ∀ i, 0 < G.ratio t i)
    (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : List I, w ≠ [] →
      ∀ x ∈ G.placedSupport t h (resetDoublePyramid (sweepUnitBase n) b) w,
      ∀ y ∈ G.placedSupport t h (resetDoublePyramid (sweepUnitBase n) b) w,
        dist x y ≤ B*G.contraction^w.length := by
  let R := ((n:ℝ)+2)*(1+b)
  have hR : 0 < R := by dsimp [R]; positivity
  have hBall : resetDoublePyramid (sweepUnitBase n) b ⊆ ball 0 R :=
    (unitResetDoublePyramid_subset_closedThin hb).trans (by
      simpa only [R, mul_one] using closedThinPyramid_subset_ball hn (zero_lt_one' ℝ) hb.le)
  refine ⟨2*R, by positivity, ?_⟩
  intro w hw x hx y hy
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w =>
      change x ∈ G.placedWord t h (i::w) '' _ at hx
      change y ∈ G.placedWord t h (i::w) '' _ at hy
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      have hUV : dist u v ≤ 2*R := by
        have huR : dist u 0 < R := hBall hu
        have hvR : dist v 0 < R := hBall hv
        rw [dist_comm v 0] at hvR
        linarith [dist_triangle u 0 v]
      rw [ResetMotion.placedWord, G.wordSimilarity_apply, G.wordSimilarity_apply, G.wordMap_dist]
      rw [mul_comm (2*R)]
      exact mul_le_mul (G.siteWidth_bounds t (i::w)).2 hUV dist_nonneg
        (pow_nonneg G.contraction_nonneg _)



/-- The physical isometry at a word, after taking its exact site width
out of the normalized coordinates. -/
def ResetMotion.placedWordPose (G : ResetMotion (n+1) X I) (t : X) (w : List I) :
    Ambient (n+1) ≃ᵢ Ambient (n+1) :=
  (G.wordTurn w).toIsometryEquiv.trans (IsometryEquiv.addLeft (G.wordMap t w 0))

theorem ResetMotion.placedWordPose_smul (G : ResetMotion (n+1) X I) (t : X)
    (h : ∀ i, 0 < G.ratio t i) (w : List I) (x : Ambient (n+1)) :
    G.placedWordPose t w (G.siteWidth t w • x) = G.placedWord t h w x := by
  rw [ResetMotion.placedWord, G.wordSimilarity_apply, G.wordMap_eq]
  change G.wordMap t w 0 + G.wordTurn w (G.siteWidth t w • x) =
    G.wordMap t w 0 + G.siteWidth t w • G.wordTurn w x
  rw [LinearIsometryEquiv.map_smul]

theorem ResetMotion.placedWord_unitSupport_eq (G : ResetMotion (n+1) X I) (t : X)
    (h : ∀ i, 0 < G.ratio t i) (w : List I) (b : ℝ) :
    G.placedWord t h w '' resetDoublePyramid (sweepUnitBase n) b =
      G.placedWordPose t w '' resetDoublePyramid (G.siteWidth t w • sweepUnitBase n) b := by
  rw [← resetDoublePyramid_smul_positive _ (G.positive_word_width t h w)]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨G.siteWidth t w • x, ⟨x,hx,rfl⟩, G.placedWordPose_smul t h w x⟩
  · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(G.placedWordPose_smul t h w x).symm⟩

/-- A first-generation marked site consists of a boundary disk, an inward
side sample and a clearance bound for the foot in the parent aperture.
The coordinate map is the actual word pose, with the actual site width. -/
structure UnitResetSiteMarking (G : ResetMotion (n+1) X I) (t : X) (i : I)
    (A clearance b η₀ : ℝ) : Prop where
  disk : MarkedResetFace (G.base ∪ G.piece t [])
    (G.siteWidth t [i] • sweepUnitBase n) (G.placedWordPose t [i])
    (G.siteWidth t [i]) clearance
  side : ∀ u, dropLast u ∈ G.siteWidth t [i] • sweepUnitBase n →
    ∃ x ∈ ball (G.placedWordPose t [i] (resetFrameFoot u)) (2*b*G.siteWidth t [i]),
      x ∈ G.base ∪ G.piece t [] ∧ 0 < resetFrameHeight (G.placedWordPose t [i]) x
  parent_clearance : ∀ u, dropLast u ∈ G.siteWidth t [i] • sweepUnitBase n →
    let v := G.placedWordPose t [i] (resetFrameFoot u)
    |v (Fin.last n)| ≤ η₀*resetWall (sweepUnitBase n) v ∧
      A*G.siteWidth t [i] ≤ resetWall (sweepUnitBase n) v

/-- Literal first-level boundary disks and parent-foot clearances produce
the nested, disjoint supports with their signed flat-side agreements. -/
theorem ResetMotion.firstLevel_unitSites_of_marks
    (G : ResetMotion (n+1) X I) (t : X)
    (hBase : G.base = upperHalfSpace n) (h : ∀ i, 0 < G.ratio t i)
    {A clearance K b η₀ η : ℝ} (hb : 0 < b)
    (hη : 0 < η) (hηb : η < b) (hη₀ : η₀ < η)
    (hFit : b ≤ ((η-η₀)/(1+η))*A) (hDisk : (1+2*K)*(2*b) ≤ clearance)
    (hK : 0 < K) (hF : UniformPhaseModel (G.base ∪ G.piece t []) K)
    (marks : ∀ i, UnitResetSiteMarking G t i A clearance b η₀)
    (hFeet : ∀ i j, i ≠ j → ∀ u v,
      dropLast u ∈ G.siteWidth t [i] • sweepUnitBase n →
      dropLast v ∈ G.siteWidth t [j] • sweepUnitBase n →
      G.placedWordPose t [i] (resetFrameFoot u) ≠ G.placedWordPose t [j] (resetFrameFoot v)) :
    (∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      resetDoublePyramid (sweepUnitBase n) b) ∧
    Pairwise (fun i j => Disjoint
      (G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b)
      (G.placedWord t h [j] '' resetDoublePyramid (sweepUnitBase n) b)) ∧
    (∀ i x, x ∈ resetDoublePyramid (sweepUnitBase n) b →
      (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)) ∧
    (∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      closedThinPyramid 0 1 η) := by
  have hSmall (i : I) :
      G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
        resetDoublePyramid (sweepUnitBase n) η := by
    rw [G.placedWord_unitSupport_eq t h [i] b]
    have hm := (marks i).disk.pyramid_subset_parent (parent := IsometryEquiv.refl _)
      hb hη.le hη₀ hFit (marks i).parent_clearance
    change _ ⊆ id '' resetDoublePyramid (sweepUnitBase n) η at hm
    rwa [image_id] at hm
  have hWide : resetDoublePyramid (sweepUnitBase n) η ⊆
      resetDoublePyramid (sweepUnitBase n) b := by
    intro x hx
    have ht : |x (Fin.last n)| < η*resetWall (sweepUnitBase n) x := hx
    exact ht.trans_le (mul_le_mul_of_nonneg_right hηb.le infDist_nonneg)
  refine ⟨fun i ↦ (hSmall i).trans hWide, ?_, ?_,
    fun i ↦ (hSmall i).trans (unitResetDoublePyramid_subset_closedThin hη)⟩
  · intro i j hij
    rw [G.placedWord_unitSupport_eq t h [i] b, G.placedWord_unitSupport_eq t h [j] b]
    exact (marks i).disk.pyramid_disjoint (marks j).disk hF hK hb hDisk (hFeet i j hij)
  · intro i x hx
    let s := G.siteWidth t [i]
    have hs : 0 < s := G.positive_word_width t h [i]
    have hbr : b*s ≤ 2*b*s := by nlinarith [mul_pos hb hs]
    have hR : (1+2*K)*(2*b*s) ≤ clearance*s := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hDisk hs.le
    have hLoc : s • x ∈ resetDoublePyramid (s • sweepUnitBase n) b := by
      rw [← resetDoublePyramid_smul_positive _ hs]
      exact ⟨x,hx,rfl⟩
    rw [← G.placedWordPose_smul t h [i] x,
      (marks i).disk.pyramid_flat hF hK hb hbr hR (marks i).side _ hLoc,
      PiLp.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs, hBase]
    rfl



/-- The actual marked reset geometry admits one uniformity constant for
all octadic physical width cutoffs. Bounding word diameters and furnishing
the word-local model families are consequences of normalized placement. -/
theorem ResetMotion.exists_sweepPredecessorGeometry_of_unit_sites
    (G : ResetMotion (n+1) X I) (t : X) (hn : 0 < n)
    (hBase : G.base = upperHalfSpace n) (h : ∀ i, 0 < G.ratio t i)
    {b η K M ε σ : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1) (hFrozenSmall : 2*σ ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η)+σ)*(2*M) ≤ ε)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase n) b)
    (hInside : ∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      resetDoublePyramid (sweepUnitBase n) b)
    (hDis : Pairwise (fun i j => Disjoint
      (G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b)
      (G.placedWord t h [j] '' resetDoublePyramid (sweepUnitBase n) b)))
    (hFlat : ∀ i x, x ∈ resetDoublePyramid (sweepUnitBase n) b →
      (G.placedWord t h [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base))
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 η)
    (hFirst : ∀ i, G.placedWord t h [i] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      closedThinPyramid 0 1 η)
    (hProto : ∀ z r, 0 < r → ∃ V : Set (Ambient (n+1)), UniformPhaseModel V K ∧
      BilateralPhaseComparison (G.base ∪ G.piece t []) V (ball z r) (σ*r)) :
    ∃ L : ℝ, 3 ≤ L ∧ SweepPredecessorGeometry G t L η ∧
      (∀ z ∈ frontier (G.fluid t), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
        UniformPhaseModel V K ∧ BilateralPhaseComparison (G.fluid t) V (ball z (M*r)) (ε*r)) ∧
      IsCompact (closure (G.fluid t \ upperHalfSpace n)) ∧
      (∀ bA : ℝ, 0 < bA → η/2 ≤ bA/8 → ∀ p ∈ upperHalfSpace n,
        harmonicMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA) ≠ 0) := by
  let H := G.markedCutoffHierarchy_of_unit_sites t hn hBase h hη.le hPiece hInside hDis hFlat hGen hFirst
  have hb : 0 < b := by linarith
  obtain ⟨B,hB,hdiam⟩ := G.placedSupport_diameter_unit t h hn hb
  have hne : (G.base ∪ G.piece t []).Nonempty := by
    refine ⟨horizontalLayer 1 0, Or.inl ?_⟩
    rw [hBase]
    change 0 < (horizontalLayer 1 (0 : Ambient n)) (Fin.last n)
    rw [horizontalLayer_height]
    norm_num
  have hModels := fun w z r hr ↦ G.placedFrozen_localModels t h hProto w z (r := r) hr
  have hNE := fun w ↦ hne.image (G.placedWord t h w)
  obtain ⟨L,hL,hSweep⟩ := H.exists_sweepPredecessorGeometry hn hBase hη.le hGen hFirst hB
    G.contraction_nonneg G.contraction_lt_one hK hM hε hεK hη hηb
    hResetSmall hFrozenSmall hsmall hdiam hModels hNE
  have hM₀ : 0 < M :=
    (mul_pos (by linarith : 0 < K+3) (by linarith : 0 < 32*K)).trans_le hM
  have hFull := H.full_fluid_localModels hB G.contraction_nonneg G.contraction_lt_one hη hηb hM₀
    hResetSmall hFrozenSmall hsmall hdiam hModels hNE
  refine ⟨L,hL,hSweep,hFull,H.actual_fluid_compact_perturbation hn hBase hη.le hGen hFirst,?_⟩
  intro bA hbA hShallow p hp
  exact H.actual_fluid_aperture_mass hn hBase hη.le hbA hShallow hGen hFirst hK hM hε hεK hFull hp



/-- Physical marked disks for the actual prototype give the common
uniform cutoff constant, full-fluid models, compact perturbation, and
positive finite-pole aperture mass. The normalized frozen prototype is
itself the comparison model at every scale. -/
theorem ResetMotion.exists_sweepPredecessorGeometry_of_unit_marks
    (G : ResetMotion (n+1) X I) (t : X) (hn : 0 < n)
    (hBase : G.base = upperHalfSpace n) (h : ∀ i, 0 < G.ratio t i)
    {A clearance K b η₀ η M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hη₀ : η₀ < η) (hFit : b ≤ ((η-η₀)/(1+η))*A)
    (hDisk : (1+2*K)*(2*b) ≤ clearance)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hF : UniformPhaseModel (G.base ∪ G.piece t []) K)
    (hPiece : G.piece t [] ⊆ resetDoublePyramid (sweepUnitBase n) b)
    (hGen : G.piece t [] \ upperHalfSpace n ⊆ closedThinPyramid 0 1 η)
    (marks : ∀ i, UnitResetSiteMarking G t i A clearance b η₀)
    (hFeet : ∀ i j, i ≠ j → ∀ u v,
      dropLast u ∈ G.siteWidth t [i] • sweepUnitBase n →
      dropLast v ∈ G.siteWidth t [j] • sweepUnitBase n →
      G.placedWordPose t [i] (resetFrameFoot u) ≠ G.placedWordPose t [j] (resetFrameFoot v)) :
    ∃ L : ℝ, 3 ≤ L ∧ SweepPredecessorGeometry G t L η ∧
      (∀ z ∈ frontier (G.fluid t), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
        UniformPhaseModel V K ∧ BilateralPhaseComparison (G.fluid t) V (ball z (M*r)) (ε*r)) ∧
      IsCompact (closure (G.fluid t \ upperHalfSpace n)) ∧
      (∀ bA : ℝ, 0 < bA → η/2 ≤ bA/8 → ∀ p ∈ upperHalfSpace n,
        harmonicMeasure (G.fluid t) p (rootDoublePyramid 0 1 bA) ≠ 0) := by
  have hb : 0 < b := by linarith
  have hηb' : η < b := by linarith
  obtain ⟨hInside,hDis,hFlat,hFirst⟩ := G.firstLevel_unitSites_of_marks t hBase h hb hη hηb'
    hη₀ hFit hDisk (zero_lt_one.trans_le hK) hF marks hFeet
  refine G.exists_sweepPredecessorGeometry_of_unit_sites t hn hBase h hη hηb hK hM hε hεK
    hResetSmall (σ := 0) (by norm_num) (by simpa only [add_zero] using hsmall)
    hPiece hInside hDis hFlat hGen hFirst ?_
  intro z r _
  refine ⟨_,hF,?_⟩
  constructor <;> intro x _ hx <;> exact ⟨x,hx,by rw [dist_self, zero_mul]⟩


end

end ABG5
