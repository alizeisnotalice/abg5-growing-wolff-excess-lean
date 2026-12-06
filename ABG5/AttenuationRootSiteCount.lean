module

public import ABG5.AttenuationSiteCount
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set

noncomputable section

variable {d : ℕ} {Sites Edges Faces : Type*} {L : ℝ}

/-- In the fixed coordinates of each marked face, the prototype terminal
bases are disjoint open cubes contained in a single bounded full cube.
The width of a base is the same terminal side used by the support law. -/
structure FixedTerminalFacePacking (P : FixedTerminalPrototype d Sites Edges L) (Faces : Type*) where
  face : Sites → Faces
  chart : Faces → Ambient d → Ambient (d+1)
  isometry_chart : ∀ f, Isometry (chart f)
  base : Sites → Box (Fin d)
  container : Faces → Box (Fin d)
  extent : Faces → ℝ
  extent_nonneg : ∀ f, 0 ≤ extent f
  container_width : ∀ f j, (container f).width j = extent f
  base_width : ∀ i j, (base i).width j = P.side i
  contained : ∀ i, frameInterior (base i) ⊆ frameInterior (container (face i))
  base_in_support : ∀ i (p : Ambient d), p.ofLp ∈ frameInterior (base i) →
    chart (face i) p ∈ P.support i
  supports_disjoint_on_face : ∀ f, {i | face i = f}.PairwiseDisjoint P.support

theorem FixedTerminalFacePacking.disjoint_on_face {P : FixedTerminalPrototype d Sites Edges L}
    (F : FixedTerminalFacePacking P Faces) (f : Faces) :
    {i | F.face i = f}.PairwiseDisjoint (fun i => frameInterior (F.base i)) := by
  intro i hi j hj hne
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hp' := F.base_in_support i (WithLp.toLp 2 p) hp
  have hq' := F.base_in_support j (WithLp.toLp 2 p) hq
  change F.face i = f at hi
  change F.face j = f at hj
  rw [hi] at hp'
  rw [hj] at hq'
  exact Set.disjoint_left.mp (F.supports_disjoint_on_face f hi hj hne) hp' hq'

def attenuationCentralLargeSites (P : FixedTerminalPrototype d Sites Edges L) (x u : ℝ) : Set Sites :=
  {i | u ≤ x*P.side i}

@[simp] theorem attenuationCentralLargeSites_zero (P : FixedTerminalPrototype d Sites Edges L)
    {u : ℝ} (hu : 0 < u) : attenuationCentralLargeSites P 0 u = ∅ := by
  ext i
  simp [attenuationCentralLargeSites, hu.not_ge]

/-- The marked face boxes supply a fixed volume budget. A positive
amplitude scales that budget by x^d while scaling the terminal widths
by x. At zero amplitude every strictly positive threshold is empty. -/
theorem attenuationCentralLargeSites_finite_and_count
    {P : FixedTerminalPrototype d Sites Edges L} (F : FixedTerminalFacePacking P Faces) [Fintype Faces]
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    (attenuationCentralLargeSites P x u).Finite ∧
      ((attenuationCentralLargeSites P x u).ncard : ℝ) ≤
        (∑ f, (F.extent f)^d)*x^d/u^d := by
  classical
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rw [attenuationCentralLargeSites_zero P hu, Set.ncard_empty, Nat.cast_zero]
    exact ⟨finite_empty, div_nonneg (mul_nonneg
      (Finset.sum_nonneg (fun f _ => pow_nonneg (F.extent_nonneg f) _)) (pow_nonneg le_rfl _))
      (pow_nonneg hu.le _)⟩
  let part (f : Faces) : Set Sites := {i | F.face i = f ∧ u ≤ x*P.side i}
  have hSet : attenuationCentralLargeSites P x u = ⋃ f, part f := by
    ext i
    exact ⟨fun h => mem_iUnion.mpr ⟨F.face i, rfl, h⟩,
      fun h => ((mem_iUnion.mp h).choose_spec).2⟩
  have hPart (f : Faces) : (part f).Finite ∧ ((part f).ncard : ℝ) ≤ (F.extent f)^d/(u/x)^d := by
    apply finite_and_card_le_of_cube_packing (part f) F.base P.side
      (F.extent_nonneg f) (div_pos hu hx') (F.container_width f)
      (fun i _ => F.base_width i)
    · exact fun i hi => (div_le_iff₀ hx').mpr (by simpa only [mul_comm] using hi.2)
    · intro i hi
      simpa only [hi.1] using F.contained i
    · exact fun i hi j hj hij => F.disjoint_on_face f hi.1 hj.1 hij
  refine ⟨hSet ▸ finite_iUnion (fun f => (hPart f).1), ?_⟩
  calc
    _ ≤ ∑ f, ((part f).ncard : ℝ) := by
      rw [hSet, ← Nat.cast_sum]
      exact_mod_cast Set.ncard_iUnion_le_of_fintype part
    _ ≤ ∑ f, (F.extent f)^d/(u/x)^d := Finset.sum_le_sum fun f _ => (hPart f).2
    _ = _ := by
      simp only [div_pow, div_div_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]

theorem finite_uniform_attenuationCentralLargeSites
    {P : FixedTerminalPrototype d Sites Edges L} (F : FixedTerminalFacePacking P Faces) [Fintype Faces]
    {u : ℝ} (hu : 0 < u) :
    {i | ∃ x ∈ Icc (0 : ℝ) 1, i ∈ attenuationCentralLargeSites P x u}.Finite := by
  have hFinite := (attenuationCentralLargeSites_finite_and_count F zero_le_one hu).1
  apply hFinite.subset
  rintro i ⟨x, hx, hi⟩
  have hMul : 0 < x*P.side i := hu.trans_le hi
  have hSide : 0 ≤ P.side i := (pos_of_mul_pos_right hMul hx.1).le
  change u ≤ 1*P.side i
  exact hi.trans (mul_le_mul_of_nonneg_right hx.2 hSide)

def attenuationRootLargeSites [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    (A : ℝ) (minLevel : ℕ) (x u : ℝ) : Set (AttenuationFlatSite d ⊕ Sites) :=
  Sum.inl '' attenuationFlatLargeSites d A minLevel x u ∪ Sum.inr '' attenuationCentralLargeSites P x u

/-- The actual attenuation alphabet has at most C*u^(-d) labels above
each positive side, with C the unit flat volume plus the sum of the
fixed marked face budgets. The same finite label set works for all
amplitudes, including the two endpoints. -/
theorem attenuationRootLargeSites_uniform_count [NeZero d]
    {P : FixedTerminalPrototype d Sites Edges L} (F : FixedTerminalFacePacking P Faces) [Fintype Faces]
    {A u : ℝ} (hA : 0 < A) (hu : 0 < u) (minLevel : ℕ) :
    {i | ∃ x ∈ Icc (0 : ℝ) 1, i ∈ attenuationRootLargeSites P A minLevel x u}.Finite ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ((attenuationRootLargeSites P A minLevel x u).ncard : ℝ) ≤
        (1+∑ f, (F.extent f)^d)/u^d := by
  classical
  constructor
  · apply ((finite_uniform_attenuationFlatLargeSites (d := d) hA hu minLevel).image Sum.inl).union
      ((finite_uniform_attenuationCentralLargeSites F hu).image Sum.inr) |>.subset
    rintro _ ⟨x,hx,hi | hi⟩
    · obtain ⟨i,hi,rfl⟩ := hi
      exact Or.inl ⟨i, ⟨x,hx,hi⟩, rfl⟩
    · obtain ⟨i,hi,rfl⟩ := hi
      exact Or.inr ⟨i, ⟨x,hx,hi⟩, rfl⟩
  · intro x hx
    have hFlat := (attenuationFlatLargeSites_finite_and_count (d := d) hA hx hu minLevel).2
    have hCentral := (attenuationCentralLargeSites_finite_and_count F hx.1 hu).2
    have hVolume : 0 ≤ ∑ f, (F.extent f)^d :=
      Finset.sum_nonneg (fun f _ => pow_nonneg (F.extent_nonneg f) _)
    have hCentral' : ((attenuationCentralLargeSites P x u).ncard : ℝ) ≤
        (∑ f, (F.extent f)^d)/u^d :=
      hCentral.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hVolume (pow_le_one₀ hx.1 hx.2)) (pow_nonneg hu.le _))
    unfold attenuationRootLargeSites
    calc
      _ ≤ ((attenuationFlatLargeSites d A minLevel x u).ncard : ℝ) +
          ((attenuationCentralLargeSites P x u).ncard : ℝ) := by
        let inFlat : AttenuationFlatSite d → AttenuationFlatSite d ⊕ Sites := Sum.inl
        let inCentral : Sites → AttenuationFlatSite d ⊕ Sites := Sum.inr
        have h := ncard_union_le (inFlat '' attenuationFlatLargeSites d A minLevel x u)
          (inCentral '' attenuationCentralLargeSites P x u)
        rw [ncard_image_of_injective _ (show Function.Injective inFlat from Sum.inl_injective),
          ncard_image_of_injective _ (show Function.Injective inCentral from Sum.inr_injective)] at h
        exact_mod_cast h
      _ ≤ 1/u^d + (∑ f, (F.extent f)^d)/u^d := add_le_add hFlat hCentral'
      _ = _ := by rw [add_div]

/-- A label is active only in a positive raw cube or a positive central
copy. The relative maximality test itself is independent of amplitude. -/
def attenuationRootSiteActive [NeZero d] (A : ℝ) (minLevel : ℕ) (x : ℝ) :
    AttenuationFlatSite d ⊕ Sites → Prop
  | .inl i => FrameWhitneyMaximal minLevel i.2.2.1 i.2.2.2 A ∧
      0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1
  | .inr _ => 0 < x

def attenuationRootSiteSide [NeZero d] (P : FixedTerminalPrototype d Sites Edges L) (x : ℝ) :
    AttenuationFlatSite d ⊕ Sites → ℝ
  | .inl i => attenuationFlatSiteSide x i
  | .inr i => x*P.side i

def attenuationRootSiteSupport [NeZero d] (P : FixedTerminalPrototype d Sites Edges L) (x a : ℝ) :
    AttenuationFlatSite d ⊕ Sites → Set (Ambient (d+1))
  | .inl i =>
    let b := initialFrameBox x i.1.val
    resetDoublePyramid (frameWhitneyBase (frameCubeAt b i.2.1).corner
      (frameCubeSide b i.2.1) i.2.2.1 i.2.2.2) a
  | .inr i => centralAttenuationPlacement x '' P.support i

theorem continuous_attenuationRootSiteSide [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    (i : AttenuationFlatSite d ⊕ Sites) : Continuous (fun x => attenuationRootSiteSide P x i) := by
  cases i with
  | inl i => exact continuous_attenuationFlatSiteSide i
  | inr i => exact continuous_id.mul continuous_const

theorem attenuationRootLargeSites_eq_labels [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    {A x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (minLevel : ℕ) :
    attenuationRootLargeSites P A minLevel x u =
      {i | attenuationRootSiteActive A minLevel x i ∧ u ≤ attenuationRootSiteSide P x i} := by
  ext i
  cases i with
  | inl i =>
    have he : (Sum.inl i : AttenuationFlatSite d ⊕ Sites) ∈ attenuationRootLargeSites P A minLevel x u ↔
        i ∈ attenuationFlatLargeSites d A minLevel x u := by
      simp [attenuationRootLargeSites]
    rw [he]
    constructor
    · intro h
      exact ⟨⟨h.1, attenuationFlatRawSide_pos hu h⟩, h.2⟩
    · rintro ⟨⟨h,_⟩, hSide⟩
      exact ⟨h, hSide⟩
  | inr i =>
    have he : (Sum.inr i : AttenuationFlatSite d ⊕ Sites) ∈ attenuationRootLargeSites P A minLevel x u ↔
        i ∈ attenuationCentralLargeSites P x u := by
      simp [attenuationRootLargeSites]
    rw [he]
    constructor
    · intro h
      have hx' : 0 < x := by
        by_contra! hZero
        have e := hx.antisymm hZero
        subst x
        exact (Set.notMem_empty i) (attenuationCentralLargeSites_zero P hu ▸ h)
      exact ⟨hx', h⟩
    · exact And.right

/-- The sets counted above and the physical pieces in the root tail
are indexed by the same active labeled family. -/
theorem attenuationRootSmallSupports_eq_labels
    (P : FixedTerminalPrototype (d+1) Sites Edges L) (x A a : ℝ) (minLevel : ℕ) (u : ℝ) :
    attenuationRootSmallSupports P x A a minLevel u =
      ⋃ i : {i : AttenuationFlatSite (d+1) ⊕ Sites //
        attenuationRootSiteActive A minLevel x i ∧ attenuationRootSiteSide P x i ≤ u},
        attenuationRootSiteSupport P x a i.val := by
  ext z
  constructor
  · rintro (hFlat | hCentral)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hFlat
      obtain ⟨w, hw⟩ := mem_iUnion.mp hm
      obtain ⟨ki, hki⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨Sum.inl (m,w.val,ki.val), ⟨ki.property.1, w.property⟩, ki.property.2⟩, hki⟩
    · by_cases hx : 0 < x
      · rw [centralPrototypeSmallSupports, ite_eq_left hx] at hCentral
        obtain ⟨i, hi⟩ := mem_iUnion.mp hCentral
        exact mem_iUnion.mpr ⟨⟨Sum.inr i.val, hx, i.property⟩, hi⟩
      · rw [centralPrototypeSmallSupports, ite_eq_right hx] at hCentral
        exact hCentral.elim
  · intro hz
    obtain ⟨⟨i, hActive, hSide⟩, hi⟩ := mem_iUnion.mp hz
    cases i with
    | inl j =>
      exact Or.inl (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨⟨j.2.1, hActive.2⟩,
        mem_iUnion.mpr ⟨⟨j.2.2, hActive.1, hSide⟩, hi⟩⟩⟩)
    | inr j =>
      apply Or.inr
      have hx : 0 < x := hActive
      rw [centralPrototypeSmallSupports, ite_eq_left hx]
      exact mem_iUnion.mpr ⟨⟨j,hSide⟩, hi⟩

end

end ABG5
