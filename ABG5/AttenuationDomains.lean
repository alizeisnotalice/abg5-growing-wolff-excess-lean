module

public import ABG5.FrameTiling
public import ABG5.ScoreContinuity
public import ABG5.ReturnPowerComparison
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact-side motion of attenuation domains

Positive homothetic pieces persist on compact interiors. For the exterior
the argument first retains finitely many pieces, then uses a uniform
one-sided bound on the displacement caused by the tail.
-/

open Harmonic MeasureTheory Metric ProbabilityTheory Set Filter
open scoped ENNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

section Motion

variable {n : ℕ}

/-- A homothetic piece is activated only at positive scale. -/
def motionPiece (S : Set (Ambient n)) (center : Ambient n) (scale : ℝ) : Set (Ambient n) :=
  if 0 < scale then (fun y ↦ center + scale • y) '' S else ∅

private def motionHomeomorph (center : Ambient n) (scale : ℝ) (hs : scale ≠ 0) :
    Ambient n ≃ₜ Ambient n where
  toFun := fun y ↦ center + scale • y
  invFun := fun y ↦ scale⁻¹ • (y - center)
  left_inv := by
    intro y
    change scale⁻¹ • (center + scale • y - center) = y
    rw [add_comm center, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs, one_smul]
  right_inv := by
    intro y
    change center + scale • (scale⁻¹ • (y - center)) = y
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul, add_comm center, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem motionPiece_image_pos (S : Set (Ambient n)) (center : Ambient n)
    {scale : ℝ} (hs : 0 < scale) :
    motionPiece S center scale = motionHomeomorph center scale hs.ne' '' S := by
  rw [motionPiece, ite_eq_left hs]
  rfl

private theorem mem_motionPiece_iff_pos {S : Set (Ambient n)} {center y : Ambient n}
    {scale : ℝ} (hs : 0 < scale) :
    y ∈ motionPiece S center scale ↔ scale⁻¹ • (y - center) ∈ S := by
  rw [motionPiece_image_pos S center hs]
  let e := motionHomeomorph center scale hs.ne'
  exact mem_image_iff_of_inverse e.left_inv e.right_inv

theorem isOpen_motionPiece {S : Set (Ambient n)} (hS : IsOpen S)
    (center : Ambient n) (scale : ℝ) : IsOpen (motionPiece S center scale) := by
  by_cases hs : 0 < scale
  · rw [motionPiece_image_pos S center hs]
    exact (motionHomeomorph center scale hs.ne').isOpenMap _ hS
  · simp [motionPiece, hs]

theorem measurableSet_motionPiece {S : Set (Ambient n)} (hS : MeasurableSet S)
    (center : Ambient n) (scale : ℝ) : MeasurableSet (motionPiece S center scale) := by
  by_cases hs : 0 < scale
  · rw [show motionPiece S center scale = (fun y ↦ scale⁻¹ • (y - center)) ⁻¹' S by
      ext y; exact mem_motionPiece_iff_pos hs]
    exact hS.preimage (by fun_prop)
  · simp [motionPiece, hs]

private theorem interior_motionPiece_pos (S : Set (Ambient n)) (center : Ambient n)
    {scale : ℝ} (hs : 0 < scale) :
    interior (motionPiece S center scale) = motionPiece (interior S) center scale := by
  rw [motionPiece_image_pos S center hs, motionPiece_image_pos (interior S) center hs]
  exact ((motionHomeomorph center scale hs.ne').image_interior S).symm

private theorem closure_motionPiece_pos (S : Set (Ambient n)) (center : Ambient n)
    {scale : ℝ} (hs : 0 < scale) :
    closure (motionPiece S center scale) = motionPiece (closure S) center scale := by
  rw [motionPiece_image_pos S center hs, motionPiece_image_pos (closure S) center hs]
  exact ((motionHomeomorph center scale hs.ne').image_closure S).symm

private theorem motionPiece_subset {S T : Set (Ambient n)} (h : S ⊆ T)
    (center : Ambient n) (scale : ℝ) : motionPiece S center scale ⊆ motionPiece T center scale := by
  by_cases hs : 0 < scale
  · rw [motionPiece, ite_eq_left hs, motionPiece, ite_eq_left hs]
    exact image_mono h
  · simp [motionPiece, hs]

private theorem eventually_motionPiece_mem {X : Type*} [TopologicalSpace X]
    {center : X → Ambient n} {scale : X → ℝ} {t₀ : X}
    (hCenter : ContinuousAt center t₀) (hScale : ContinuousAt scale t₀)
    (hs : 0 < scale t₀) {S : Set (Ambient n)} (hS : IsOpen S)
    {y : Ambient n} (hy : y ∈ motionPiece S (center t₀) (scale t₀)) :
    ∀ᶠ p : X × Ambient n in 𝓝 (t₀, y), p.2 ∈ motionPiece S (center p.1) (scale p.1) := by
  have hc : ContinuousAt (fun p : X × Ambient n ↦ center p.1) (t₀, y) :=
    hCenter.comp continuous_fst.continuousAt
  have hr : ContinuousAt (fun p : X × Ambient n ↦ scale p.1) (t₀, y) :=
    hScale.comp continuous_fst.continuousAt
  have hinv : ContinuousAt (fun p : X × Ambient n ↦ (scale p.1)⁻¹ • (p.2 - center p.1))
      (t₀, y) :=
    (hr.inv₀ hs.ne').smul (continuous_snd.continuousAt.sub hc)
  filter_upwards [hr.eventually (lt_mem_nhds hs),
    hinv.eventually (hS.mem_nhds ((mem_motionPiece_iff_pos hs).mp hy))] with p hp hm
  exact (mem_motionPiece_iff_pos hp).mpr hm

/-- A positive moved prototype has convergence of both compact sides. -/
theorem compactSideConvergence_motionPiece {X : Type*} [TopologicalSpace X]
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀))
    {center : X → Ambient n} {scale : X → ℝ}
    (hCenter : ContinuousAt center t₀) (hScale : ContinuousAt scale t₀)
    (hs : 0 < scale t₀) (S : Set (Ambient n)) :
    CompactSideConvergence (fun j ↦ motionPiece S (center (t j)) (scale (t j)))
      (motionPiece S (center t₀) (scale t₀)) := by
  constructor
  · intro K hK hSub
    have hAt y (hy : y ∈ K) :
        ∀ᶠ p : X × Ambient n in 𝓝 (t₀, y), p.2 ∈ motionPiece S (center p.1) (scale p.1) := by
      have hyInt := hSub hy
      rw [interior_motionPiece_pos S _ hs] at hyInt
      exact (eventually_motionPiece_mem hCenter hScale hs isOpen_interior hyInt).mono
        fun p hp ↦ motionPiece_subset interior_subset _ _ hp
    exact ht.eventually (hK.eventually_forall_of_forall_eventually
      (P := fun x y ↦ y ∈ motionPiece S (center x) (scale x)) hAt)
  · intro K hK hSub
    have hAt y (hy : y ∈ K) :
        ∀ᶠ p : X × Ambient n in 𝓝 (t₀, y),
          p.2 ∈ (closure (motionPiece S (center p.1) (scale p.1)))ᶜ := by
      have hOut := hSub hy
      rw [mem_compl_iff, closure_motionPiece_pos S _ hs, mem_motionPiece_iff_pos hs] at hOut
      have hx : y ∈ motionPiece (closure S)ᶜ (center t₀) (scale t₀) :=
        (mem_motionPiece_iff_pos hs).mpr hOut
      have hr : ContinuousAt (fun p : X × Ambient n ↦ scale p.1) (t₀, y) :=
        hScale.comp continuous_fst.continuousAt
      filter_upwards [hr.eventually (lt_mem_nhds hs), eventually_motionPiece_mem hCenter hScale hs
        isClosed_closure.isOpen_compl hx] with p hp hm
      rw [mem_compl_iff, closure_motionPiece_pos S _ hp, mem_motionPiece_iff_pos hp]
      exact (mem_motionPiece_iff_pos hp).mp hm
    exact ht.eventually (hK.eventually_forall_of_forall_eventually
      (P := fun x y ↦ y ∈ (closure (motionPiece S (center x) (scale x)))ᶜ) hAt)

private theorem eventually_closure_motionPiece_subset {X : Type*} [TopologicalSpace X]
    {t₀ : X} {center : X → Ambient n} {scale : X → ℝ}
    (hCenter : ContinuousAt center t₀) (hScale : ContinuousAt scale t₀)
    (hs : 0 < scale t₀) {S : Set (Ambient n)} (hBound : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 t₀, closure (motionPiece S (center x) (scale x)) ⊆
      thickening ε (closure (motionPiece S (center t₀) (scale t₀))) := by
  let C := closure (motionPiece S (center t₀) (scale t₀))
  have hCompact : IsCompact (closure S) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hBound.closure⟩
  have hJoint y (hy : y ∈ closure S) : ∀ᶠ p : X × Ambient n in 𝓝 (t₀, y),
      center p.1 + scale p.1 • p.2 ∈ thickening ε C := by
    have hc : ContinuousAt (fun p : X × Ambient n ↦ center p.1) (t₀, y) :=
      hCenter.comp continuous_fst.continuousAt
    have hr : ContinuousAt (fun p : X × Ambient n ↦ scale p.1) (t₀, y) :=
      hScale.comp continuous_fst.continuousAt
    have hMem : center t₀ + scale t₀ • y ∈ C := by
      change center t₀ + scale t₀ • y ∈ closure (motionPiece S (center t₀) (scale t₀))
      rw [closure_motionPiece_pos S _ hs, motionPiece, ite_eq_left hs]
      exact mem_image_of_mem _ hy
    exact (hc.add (hr.smul continuous_snd.continuousAt)).eventually
      (isOpen_thickening.mem_nhds (self_subset_thickening hε C hMem))
  filter_upwards [hScale.eventually (lt_mem_nhds hs),
    hCompact.eventually_forall_of_forall_eventually
      (P := fun x y ↦ center x + scale x • y ∈ thickening ε C) hJoint] with x hx hp
  rw [closure_motionPiece_pos S _ hx, motionPiece, ite_eq_left hx]
  rintro _ ⟨y, hy, rfl⟩
  exact hp y hy

/-- The open domain obtained by activating all positive pieces. -/
def motionDomain {ι : Type*} (base : Set (Ambient n)) (prototype : ι → Set (Ambient n))
    (center : ι → Ambient n) (side : ι → ℝ) : Set (Ambient n) :=
  base ∪ ⋃ i, motionPiece (prototype i) (center i) (side i)

theorem isOpen_motionDomain {ι : Type*} {base : Set (Ambient n)} (hBase : IsOpen base)
    {prototype : ι → Set (Ambient n)} (hPrototype : ∀ i, IsOpen (prototype i))
    (center : ι → Ambient n) (side : ι → ℝ) :
    IsOpen (motionDomain base prototype center side) :=
  hBase.union (isOpen_iUnion fun i ↦ isOpen_motionPiece (hPrototype i) _ _)

/-- Closed pieces retained at one finite set of labels, together with the
closed fixed phase. -/
def truncatedMotionDomain {ι : Type*} (base : Set (Ambient n)) (prototype : ι → Set (Ambient n))
    (center : ι → Ambient n) (side : ι → ℝ) (labels : Finset ι) : Set (Ambient n) :=
  closure base ∪ ⋃ i ∈ labels, closure (motionPiece (prototype i) (center i) (side i))

/-- Finite retained closures and uniformly small tail displacement imply
compact-side convergence for the full infinite open union. -/
theorem compactSideConvergence_motionDomain {X ι : Type*} [TopologicalSpace X]
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀))
    {base : Set (Ambient n)} (hBase : IsOpen base)
    {prototype : ι → Set (Ambient n)} (hOpen : ∀ i, IsOpen (prototype i))
    (hBound : ∀ i, Bornology.IsBounded (prototype i))
    {center : X → ι → Ambient n} {side : X → ι → ℝ}
    (hCenter : ∀ i, ContinuousAt (fun x ↦ center x i) t₀)
    (hSide : ∀ i, ContinuousAt (fun x ↦ side x i) t₀)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ labels : Finset ι, (∀ i ∈ labels, 0 < side t₀ i) ∧
      ∀ᶠ x in 𝓝 t₀, motionDomain base prototype (center x) (side x) ⊆
        thickening ε (truncatedMotionDomain base prototype (center x) (side x) labels)) :
    CompactSideConvergence (fun j ↦ motionDomain base prototype (center (t j)) (side (t j)))
      (motionDomain base prototype (center t₀) (side t₀)) := by
  let D := fun x ↦ motionDomain base prototype (center x) (side x)
  constructor
  · intro K hK hSub
    have hAt y (hy : y ∈ K) : ∀ᶠ p : X × Ambient n in 𝓝 (t₀, y), p.2 ∈ D p.1 := by
      have hMem := interior_subset (hSub hy)
      rcases hMem with hFixed | hPiece
      · exact (continuous_snd.continuousAt.eventually (hBase.mem_nhds hFixed)).mono
          fun _ h ↦ Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hPiece
        have hPos : 0 < side t₀ i := by
          by_contra h
          simp [motionPiece, h] at hi
        exact (eventually_motionPiece_mem (hCenter i) (hSide i) hPos (hOpen i) hi).mono
          fun _ h ↦ Or.inr (mem_iUnion.mpr ⟨i, h⟩)
    exact ht.eventually (hK.eventually_forall_of_forall_eventually
      (P := fun x y ↦ y ∈ D x) hAt)
  · intro K hK hSub
    have hd : Disjoint K (closure (D t₀)) := by
      simpa only [compl_compl] using hSub.disjoint_compl_right
    obtain ⟨δ, hδ, hSep⟩ := hd.exists_cthickenings hK isClosed_closure
    obtain ⟨I, hI, hTailI⟩ := hTail (δ / 2) (half_pos hδ)
    have hFin : ∀ᶠ x in 𝓝 t₀, ∀ i ∈ I,
        closure (motionPiece (prototype i) (center x i) (side x i)) ⊆
          thickening (δ / 2) (closure (motionPiece (prototype i) (center t₀ i) (side t₀ i))) :=
      (eventually_all_finset I).mpr fun i hi ↦
        eventually_closure_motionPiece_subset (hCenter i) (hSide i) (hI i hi) (hBound i)
          (half_pos hδ)
    change ∀ᶠ j in atTop, K ⊆ (closure (D (t j)))ᶜ
    apply ht.eventually (p := fun x ↦ K ⊆ (closure (D x))ᶜ)
    filter_upwards [hTailI, hFin] with x hx hFinx
    have hTrunc : truncatedMotionDomain base prototype (center x) (side x) I ⊆
        thickening (δ / 2) (closure (D t₀)) := by
      intro y hy
      rcases hy with hyBase | hySite
      · have h := closure_mono (show base ⊆ D t₀ from subset_union_left) hyBase
        exact self_subset_thickening (half_pos hδ) _ h
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hySite
        obtain ⟨hiI, hyi⟩ := mem_iUnion.mp hi
        have hSubi : closure (motionPiece (prototype i) (center t₀ i) (side t₀ i)) ⊆
            closure (D t₀) := closure_mono fun _ h ↦ Or.inr (mem_iUnion.mpr ⟨i, h⟩)
        exact thickening_subset_of_subset _ hSubi (hFinx i hiI hyi)
    have hFull : D x ⊆ thickening δ (closure (D t₀)) := by
      have h := hx.trans ((thickening_subset_of_subset _ hTrunc).trans
        (thickening_thickening_subset (δ / 2) (δ / 2) (closure (D t₀))))
      simpa only [add_halves] using h
    have hCl : closure (D x) ⊆ cthickening δ (closure (D t₀)) :=
      (closure_mono hFull).trans (closure_thickening_subset_cthickening _ _)
    exact fun y hy hIn ↦ (disjoint_left.mp hSep) (self_subset_cthickening (δ := δ) K hy) (hCl hIn)

/-- A width threshold avoiding the limiting widths of the finitely many
possible labels retains exactly the same labels near the limit. -/
theorem eventually_widthCut_eq {X ι : Type*} [TopologicalSpace X]
    {t₀ : X} {side : X → ι → ℝ} (depth : ι → ℕ) (k : ℕ) (u : ℝ)
    (labels : Finset ι) (hAll : ∀ x i, u ≤ side x i → i ∈ labels)
    (hNoTie : ∀ i ∈ labels, side t₀ i ≠ u)
    (hSide : ∀ i, ContinuousAt (fun x ↦ side x i) t₀) :
    ∀ᶠ x in 𝓝 t₀, {i | depth i ≤ k ∧ u ≤ side x i} =
      {i | depth i ≤ k ∧ u ≤ side t₀ i} := by
  have hEvent i (hi : i ∈ labels) : ∀ᶠ x in 𝓝 t₀, u ≤ side x i ↔ u ≤ side t₀ i := by
    rcases lt_or_gt_of_ne (hNoTie i hi) with hLt | hGt
    · filter_upwards [(hSide i).eventually (gt_mem_nhds hLt)] with x hx
      exact iff_of_false (not_le_of_gt hx) (not_le_of_gt hLt)
    · filter_upwards [(hSide i).eventually (lt_mem_nhds hGt)] with x hx
      exact iff_of_true hx.le hGt.le
  filter_upwards [(eventually_all_finset labels).mpr hEvent] with x hx
  ext i
  constructor
  · rintro ⟨hd, hw⟩
    exact ⟨hd, (hx i (hAll x i hw)).mp hw⟩
  · rintro ⟨hd, hw⟩
    exact ⟨hd, (hx i (hAll t₀ i hw)).mpr hw⟩

/-- The closure of the fixed phase together with the closed activated
pieces above a width threshold and below a depth cutoff. -/
def depthWidthTruncation {ι : Type*} (base : Set (Ambient n)) (prototype : ι → Set (Ambient n))
    (center : ι → Ambient n) (side : ι → ℝ) (depth : ι → ℕ) (k : ℕ) (u : ℝ) :
    Set (Ambient n) :=
  closure base ∪ ⋃ i ∈ {i | depth i ≤ k ∧ u ≤ side i},
    closure (motionPiece (prototype i) (center i) (side i))

/-- A depth and width displacement bound implies compact-side motion.
Thresholds are chosen off a finite set of limiting widths, so vanishing
labels remain in the discarded tail. -/
theorem compactSideConvergence_motionDomain_of_depthWidth {X ι : Type*} [TopologicalSpace X]
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀))
    {base : Set (Ambient n)} (hBase : IsOpen base)
    {prototype : ι → Set (Ambient n)} (hOpen : ∀ i, IsOpen (prototype i))
    (hBound : ∀ i, Bornology.IsBounded (prototype i))
    {center : X → ι → Ambient n} {side : X → ι → ℝ} (depth : ι → ℕ)
    (hCenter : ∀ i, ContinuousAt (fun x ↦ center x i) t₀)
    (hSide : ∀ i, ContinuousAt (fun x ↦ side x i) t₀)
    (hFinite : ∀ u : ℝ, 0 < u → {i | ∃ x, u ≤ side x i}.Finite)
    {C θ : ℝ} (hC : 0 < C) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hTail : ∀ (k : ℕ) (u : ℝ), 0 < u → ∀ x,
      motionDomain base prototype (center x) (side x) ⊆
        thickening (C * (θ ^ k + u))
          (depthWidthTruncation base prototype (center x) (side x) depth k u)) :
    CompactSideConvergence (fun j ↦ motionDomain base prototype (center (t j)) (side (t j)))
      (motionDomain base prototype (center t₀) (side t₀)) := by
  classical
  apply compactSideConvergence_motionDomain ht hBase hOpen hBound hCenter hSide
  intro ε hε
  let u₀ := ε / (4 * C)
  have hu₀ : 0 < u₀ := div_pos hε (by positivity)
  let S := {i | ∃ x, u₀ ≤ side x i}
  have hS : S.Finite := hFinite u₀ hu₀
  let I := hS.toFinset
  have hInf : (Ioo u₀ (2 * u₀)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨u, hu, huAvoid⟩ := hInf.exists_notMem_finite (hS.image (side t₀))
  have hUNonneg : 0 < u := hu₀.trans hu.1
  have hNoTie (i : ι) (hi : i ∈ I) : side t₀ i ≠ u :=
    fun h ↦ huAvoid ⟨i, hS.mem_toFinset.mp hi, h⟩
  have hAll (x : X) (i : ι) (hi : u ≤ side x i) : i ∈ I :=
    hS.mem_toFinset.mpr ⟨x, hu.1.le.trans hi⟩
  have hBig : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁
  obtain ⟨k, hk⟩ := (hBig.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * u₀ from by positivity))).exists
  let J := I.filter (fun i ↦ depth i ≤ k ∧ u ≤ side t₀ i)
  have hEqJ : (J : Set ι) = {i | depth i ≤ k ∧ u ≤ side t₀ i} := by
    ext i
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2
    · rintro ⟨hd, hw⟩
      exact Finset.mem_filter.mpr ⟨hAll t₀ i hw, hd, hw⟩
  have hSmall : C * (θ ^ k + u) ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hk.le hu.2.le) hC.le
    have he : C * (2 * u₀ + 2 * u₀) = ε := by
      dsimp [u₀]
      field_simp
      norm_num
    exact hm.trans_eq he
  refine ⟨J, fun i hi ↦ hUNonneg.trans_le (Finset.mem_filter.mp hi).2.2, ?_⟩
  filter_upwards [eventually_widthCut_eq depth k u I hAll hNoTie hSide] with x hx
  have hEq : depthWidthTruncation base prototype (center x) (side x) depth k u =
      truncatedMotionDomain base prototype (center x) (side x) J := by
    unfold depthWidthTruncation truncatedMotionDomain
    rw [hx, ← hEqJ]
    rfl
  rw [← hEq]
  exact (hTail k u hUNonneg x).trans (thickening_mono hSmall _)

/-- The finite possible-label premise of depth-width truncation holds for
the moving raw frame cubes whenever the initial box widths stay bounded. -/
theorem finite_movingFrame_labels {X ι : Type*} [Fintype ι] [Nonempty ι]
    (box : X → Box ι) {R u : ℝ} (hu : 0 < u)
    (hBox : ∀ x i, 0 ≤ (box x).width i ∧ (box x).width i ≤ R) :
    {w : FrameWord ι | ∃ x, u ≤ frameCubeSide (box x) w}.Finite := by
  apply (finite_uniform_frameCube_labels R u hu).subset
  rintro w ⟨x, hx⟩
  exact ⟨box x, hBox x, hx⟩

end Motion

section PlanarMotion

variable {n : ℕ}

/-- The common geometric assumptions for one converging sequence of
outward domains and its limiting planar experiment. -/
structure PlanarMotionAlong (domains : ℕ → Set (Ambient (n + 1))) (D : Set (Ambient (n + 1))) where
  open_stages : ∀ j, IsOpen (domains j)
  open_limit : IsOpen D
  sides : CompactSideConvergence domains D
  corkscrews : HasExteriorCorkscrews D
  floor : ℝ
  lower_stages : ∀ j, ∀ z ∈ domains j, floor ≤ z.ofLp (Fin.last n)
  lower_limit : ∀ z ∈ D, floor ≤ z.ofLp (Fin.last n)
  footprint : Set (Ambient n)
  compact_footprint : IsCompact footprint
  exterior_stages : ∀ j, ∀ x ∉ footprint, planeEmbed x ∉ domains j
  exterior_limit : ∀ x ∉ footprint, planeEmbed x ∉ D

namespace PlanarMotionAlong

variable {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}

def stageFlux (m : PlanarMotionAlong domains D) (j : ℕ) : Measure (Ambient (n + 1)) :=
  planarEntranceMeasure (m.open_stages j)

def limitFlux (m : PlanarMotionAlong domains D) : Measure (Ambient (n + 1)) :=
  planarEntranceMeasure m.open_limit

end PlanarMotionAlong

/-- The patch itself moves on both compact sides. Its limiting wall is
null for the limiting planar entrance measure. -/
structure PlanarPatchMotion {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}
    (m : PlanarMotionAlong domains D) (patches : ℕ → Set (Ambient (n + 1)))
    (P : Set (Ambient (n + 1))) where
  measurable_stages : ∀ j, MeasurableSet (patches j)
  measurable_limit : MeasurableSet P
  sides : CompactSideConvergence patches P
  exterior_stages : ∀ j, ∀ x ∉ m.footprint, planeEmbed x ∉ patches j
  exterior_limit : ∀ x ∉ m.footprint, planeEmbed x ∉ P
  null_wall : m.limitFlux (frontier P) = 0

namespace PlanarPatchMotion

variable {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}
    {m : PlanarMotionAlong domains D}

/-- A positive moving homothetic support has the patch motion required for
cylinder continuity, provided its limit wall is exit-null. -/
theorem of_motionPiece {X : Type*} [TopologicalSpace X]
    {t : ℕ → X} {t₀ : X} (ht : Tendsto t atTop (𝓝 t₀))
    {center : X → Ambient (n + 1)} {scale : X → ℝ}
    (hCenter : ContinuousAt center t₀) (hScale : ContinuousAt scale t₀)
    (hs : 0 < scale t₀) {S : Set (Ambient (n + 1))} (hS : MeasurableSet S)
    (hOut : ∀ j, ∀ x ∉ m.footprint, planeEmbed x ∉ motionPiece S (center (t j)) (scale (t j)))
    (hOutLim : ∀ x ∉ m.footprint, planeEmbed x ∉ motionPiece S (center t₀) (scale t₀))
    (hNull : m.limitFlux (frontier (motionPiece S (center t₀) (scale t₀))) = 0) :
    PlanarPatchMotion m (fun j ↦ motionPiece S (center (t j)) (scale (t j)))
      (motionPiece S (center t₀) (scale t₀)) where
  measurable_stages _ := measurableSet_motionPiece hS _ _
  measurable_limit := measurableSet_motionPiece hS _ _
  sides := compactSideConvergence_motionPiece ht hCenter hScale hs S
  exterior_stages := hOut
  exterior_limit := hOutLim
  null_wall := hNull

/-- Continuity of the actual planar mass of a moving patch. -/
theorem tendsto_mass {patches : ℕ → Set (Ambient (n + 1))} {P : Set (Ambient (n + 1))}
    (p : PlanarPatchMotion m patches P) :
    Tendsto (fun j ↦ (m.stageFlux j).real (patches j)) atTop (𝓝 (m.limitFlux.real P)) :=
  tendsto_planarEntranceMeasure_real_varyingPatches m.open_stages m.open_limit m.sides
    m.corkscrews m.lower_limit m.lower_stages m.compact_footprint m.exterior_limit m.exterior_stages
    p.measurable_stages p.measurable_limit p.sides p.exterior_limit p.exterior_stages p.null_wall

end PlanarPatchMotion

private theorem normalizeOn_real_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E P : Set X} (hE : MeasurableSet E) (hSub : E ⊆ P) :
    (normalizeOn μ P).real E = μ.real E / μ.real P := by
  rw [measureReal_def, normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply hE,
    inter_eq_left.mpr hSub, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
  rfl

/-- Actual normalized root-cylinder mass is continuous when the cylinder
and the root move with null limiting walls and the root has positive mass. -/
theorem tendsto_normalized_planar_cylinder {domains : ℕ → Set (Ambient (n + 1))}
    {D : Set (Ambient (n + 1))} {m : PlanarMotionAlong domains D}
    {roots cylinders : ℕ → Set (Ambient (n + 1))} {R P : Set (Ambient (n + 1))}
    (root : PlanarPatchMotion m roots R) (cylinder : PlanarPatchMotion m cylinders P)
    (hSub : ∀ j, cylinders j ⊆ roots j) (hSubLim : P ⊆ R) (hRoot : 0 < m.limitFlux.real R) :
    Tendsto (fun j ↦ (normalizeOn (m.stageFlux j) (roots j)).real (cylinders j)) atTop
      (𝓝 ((normalizeOn m.limitFlux R).real P)) := by
  simpa only [Pi.div_def, normalizeOn_real_of_subset _ (cylinder.measurable_stages _) (hSub _),
    normalizeOn_real_of_subset _ cylinder.measurable_limit hSubLim] using
    cylinder.tendsto_mass.div root.tendsto_mass hRoot.ne'

/-- A uniform primal small-side bound controls a disappearing cylinder,
including the endpoint where the physical piece is empty. -/
theorem tendsto_normalized_planar_disappearing_cylinder
    {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}
    {m : PlanarMotionAlong domains D}
    {roots cylinders : ℕ → Set (Ambient (n + 1))} {R : Set (Ambient (n + 1))}
    (root : PlanarPatchMotion m roots R)
    (hMeas : ∀ j, MeasurableSet (cylinders j)) (hSub : ∀ j, cylinders j ⊆ roots j)
    (hRoot : 0 < m.limitFlux.real R) {width : ℕ → ℝ} (hWidth : Tendsto width atTop (𝓝 0))
    {C β : ℝ} (hβ : 0 < β) (hTail : ∀ j, (m.stageFlux j).real (cylinders j) ≤ C * width j ^ β) :
    Tendsto (fun j ↦ (normalizeOn (m.stageFlux j) (roots j)).real (cylinders j)) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun j ↦ C * width j ^ β) atTop (𝓝 0) := by
    have hPow := (Real.continuous_rpow_const hβ.le).continuousAt.tendsto.comp hWidth
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne', mul_zero] using hPow.const_mul C
  have hFlux : Tendsto (fun j ↦ (m.stageFlux j).real (cylinders j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ ↦ ENNReal.toReal_nonneg) hTail
  simpa only [Pi.div_def, normalizeOn_real_of_subset _ (hMeas _) (hSub _), zero_div] using
    hFlux.div root.tendsto_mass hRoot.ne'

end PlanarMotion

section PhysicalScores

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace ι] {n : ℕ}

/-- A family of physical root cylinders representing a rooted address law.
Along each converging parameter sequence the root patch has null-wall motion.
A word either has null-wall motion or disappears with a primal small-side
bound on its unnormalized flux. -/
structure PhysicalRootMotion (n : ℕ) (root : X → ProbabilityMeasure (ℕ → ι)) where
  domain : X → Set (Ambient (n + 1))
  rootPatch : X → Set (Ambient (n + 1))
  cylinder : X → (k : ℕ) → (Fin k → ι) → Set (Ambient (n + 1))
  open_domain : ∀ x, IsOpen (domain x)
  measurable_cylinder : ∀ x k w, MeasurableSet (cylinder x k w)
  cylinder_inside_root : ∀ x k w, cylinder x k w ⊆ rootPatch x
  positive_root : ∀ x, 0 < (planarEntranceMeasure (open_domain x)).real (rootPatch x)
  cylinder_law : ∀ x k w, (root x : Measure (ℕ → ι)).real (addressCylinder w) =
    (normalizeOn (planarEntranceMeasure (open_domain x)) (rootPatch x)).real (cylinder x k w)
  motion : ∀ {t : ℕ → X} {x : X}, Tendsto t atTop (𝓝 x) →
    PlanarMotionAlong (domain ∘ t) (domain x)
  root_motion : ∀ {t : ℕ → X} {x : X} (ht : Tendsto t atTop (𝓝 x)),
    PlanarPatchMotion (motion ht) (rootPatch ∘ t) (rootPatch x)
  cylinder_motion : ∀ {t : ℕ → X} {x : X} (ht : Tendsto t atTop (𝓝 x)) k (w : Fin k → ι),
    PlanarPatchMotion (motion ht) (fun j ↦ cylinder (t j) k w) (cylinder x k w) ∨
      (cylinder x k w = ∅ ∧ ∃ (width : ℕ → ℝ) (C β : ℝ), 0 < β ∧ Tendsto width atTop (𝓝 0) ∧
        ∀ j, ((motion ht).stageFlux j).real (cylinder (t j) k w) ≤ C * width j ^ β)

/-- The physical cylinder conditions imply continuous rooted cylinder
probabilities, including words that disappear at a parameter endpoint. -/
theorem PhysicalRootMotion.continuous_rootCylinder [FirstCountableTopology X]
    {root : X → ProbabilityMeasure (ℕ → ι)} (physical : PhysicalRootMotion n root)
    (k : ℕ) (w : Fin k → ι) :
    Continuous (fun x ↦ (root x : Measure (ℕ → ι)).real (addressCylinder w)) := by
  apply continuous_iff_seqContinuous.mpr
  intro t x ht
  simp only [Function.comp_def, physical.cylinder_law]
  have hRoot := physical.root_motion ht
  have hPos := physical.positive_root x
  have hSub (j : ℕ) := physical.cylinder_inside_root (t j) k w
  rcases physical.cylinder_motion ht k w with hMove | ⟨hEmpty, width, C, β, hβ, hWidth, hTail⟩
  · exact tendsto_normalized_planar_cylinder hRoot hMove hSub
      (physical.cylinder_inside_root x k w) hPos
  · rw [hEmpty, measureReal_empty]
    exact tendsto_normalized_planar_disappearing_cylinder hRoot
      (fun j ↦ physical.measurable_cylinder (t j) k w) hSub hPos hWidth hβ hTail

/-- The stationary attenuation score is continuous for physical cylinder
motion and the stated rooted comparison and one-letter estimates. -/
theorem continuous_stationary_attenuation_score_of_physical_motion
    [FirstCountableTopology X] [Countable ι] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    {root : X → ProbabilityMeasure (ℕ → ι)} (physical : PhysicalRootMotion n root)
    (π : X → ProbabilityMeasure (ℕ → ι)) (side : X → ι → ℝ)
    (hstat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → ι)) (π x : Measure (ℕ → ι)))
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (ha' : a < 1)
    (hpow : ∀ x, AddressPowerComparison (π x : Measure (ℕ → ι)) (root x : Measure (ℕ → ι)) C a)
    (bin : X → ι → ℕ) (smallSites : ℕ → Finset ι) (largeSites : X → ℕ → Finset ι)
    {B ρ A R : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hR : 0 ≤ R)
    (hsmall : ∀ x k i, bin x i < k → i ∉ smallSites k → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0)
    (hlarge : ∀ x j i, bin x i ≤ j → i ∉ largeSites x j → (π x : Measure (ℕ → ι)).real {y | y 0 = i} = 0)
    (htail : ∀ x j, (π x : Measure (ℕ → ι)).real {y | j ≤ bin x (y 0)} ≤ B * ρ ^ j)
    (hcard : ∀ x j, ((largeSites x j).card : ℝ) ≤ A * R ^ j)
    {q K β : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hβ : 0 < β)
    (hside : ∀ x i, side x i ∈ Icc (0 : ℝ) q) (hs : ∀ i, Continuous fun x ↦ side x i)
    (hpowSide : ∀ x i, (π x : Measure (ℕ → ι)).real {y | y 0 = i} ≤ K * side x i ^ β)
    (hlog : ∀ x i, 0 < (π x : Measure (ℕ → ι)).real {y | y 0 = i} →
      -Real.log (side x i) ≤ (bin x i : ℝ) + 1) (d : ℝ) :
    Continuous fun x ↦ max 0
      ((∫ y, addressInfiniteConditionalInformation (π x : Measure (ℕ → ι)) y
          ∂(π x : Measure (ℕ → ι))) /
        (∫ y, addressLogContraction (side x) y ∂(π x : Measure (ℕ → ι))) - d) :=
  continuous_stationary_address_attenuation_score_of_firstLetter_bins root π side
    hstat hC ha ha' hpow physical.continuous_rootCylinder bin smallSites largeSites
    hρ₀ hρ₁ hR hsmall hlarge htail hcard hq₀ hq₁ hβ hside hs hpowSide hlog d

end PhysicalScores

end

end ABG5
