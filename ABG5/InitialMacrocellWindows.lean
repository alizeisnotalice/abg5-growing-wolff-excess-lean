module

public import ABG5.InitialMacrocell
public import ABG5.FrozenSweepPhaseModels

/-! Horizontal mounting and common-window comparison for the first macroblock. -/

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

/-- The three-dimensional macroblock places the old cutoffs directly in
horizontal cells, and adds the already placed witness in the outer collar. -/
def sameDimFrozenArray {ι : Type*} (witness : Set (Ambient 3))
    (cut : ι → Set (Ambient 3)) : Set (Ambient 3) :=
  witness ∪ ⋃ i, cut i

theorem isOpen_sameDimFrozenArray {ι : Type*} {witness : Set (Ambient 3)}
    {cut : ι → Set (Ambient 3)} (hw : IsOpen witness) (hc : ∀ i, IsOpen (cut i)) :
    IsOpen (sameDimFrozenArray witness cut) := hw.union (isOpen_iUnion hc)

/-- A genuine open basal prism sees just its own installed cutoff. The
nonflat part of every other cutoff and the collar witness stay outside it.
The statement concerns the actual ambient domains, including the half-space. -/
theorem sameDimFrozenArray_inter_prism {ι : Type*} {witness : Set (Ambient 3)}
    {cut : ι → Set (Ambient 3)} (Q : ι → Set (Ambient 2)) (collar : Set (Ambient 2))
    (hPair : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hCollar : ∀ i, Disjoint collar (Q i))
    (hOut : ∀ i, upperHalfSpace 2 ⊆ cut i)
    (hSupport : ∀ i, cut i \ upperHalfSpace 2 ⊆ dropLast ⁻¹' Q i)
    (hWitness : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' collar) (i : ι) :
    sameDimFrozenArray witness cut ∩ (dropLast ⁻¹' Q i) = cut i ∩ (dropLast ⁻¹' Q i) := by
  apply Subset.antisymm
  · rintro x ⟨hx,hq⟩
    refine ⟨?_,hq⟩
    by_cases hH : x ∈ upperHalfSpace 2
    · exact hOut i hH
    · rcases hx with hw | hcuts
      · exact (Set.disjoint_left.mp (hCollar i) (hWitness ⟨hw,hH⟩) hq).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hcuts
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact (Set.disjoint_left.mp (hPair hji) (hSupport j ⟨hj,hH⟩) hq).elim
  · rintro x ⟨hx,hq⟩
    exact ⟨Or.inr (mem_iUnion_of_mem i hx),hq⟩

/-- The literal initial array has a common two-sided phase model whenever
its isolated cutoffs and the isolated witness do. The whole collar is one
additional basal cell. The bound is independent of the number of cells. -/
theorem initialMacrocell_outwardPhaseModels {ι : Type*} {witness : Set (Ambient 3)}
    {cut : ι → Set (Ambient 3)} (Q : ι → Set (Ambient 2)) (collar : Set (Ambient 2))
    {K M τ H : ℝ} (hK : 3 ≤ K) (hM : (80*K^2+3)*(32*(80*K^2)) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*(80*K^2)^2))
    (hPair : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hCollar : ∀ i, Disjoint collar (Q i)) (hQ : ∀ i, IsOpen (Q i)) (hC : IsOpen collar)
    (hOut : ∀ i, upperHalfSpace 2 ⊆ cut i) (hWOut : upperHalfSpace 2 ⊆ witness)
    (hSupport : ∀ i, cut i \ upperHalfSpace 2 ⊆ dropLast ⁻¹' Q i)
    (hWitness : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' collar)
    (hDepth : ∀ i x, x ∈ cut i \ upperHalfSpace 2 →
      -(infDist (dropLast x) (Q i)ᶜ/8) ≤ planarHeight x)
    (hWDepth : ∀ x ∈ witness \ upperHalfSpace 2,
      -(infDist (dropLast x) collarᶜ/8) ≤ planarHeight x)
    (hLow : ∀ i x, x ∈ cut i → -H ≤ planarHeight x)
    (hWLow : ∀ x ∈ witness, -H ≤ planarHeight x)
    (hModel : ∀ i, UniformPhaseModel (cut i) K) (hWModel : UniformPhaseModel witness K) :
    OutwardPhaseModels 2 (80*K^2) M τ (sameDimFrozenArray witness cut) := by
  let H₀ := upperHalfSpace 2
  let D : Option ι → Set (Ambient 3) := fun i ↦ i.elim witness cut
  let A : Option ι → Set (Ambient 2) := fun i ↦ i.elim collar Q
  have hU (i : Option ι) : H₀ ⊆ D i := by
    cases i with
    | none => exact hWOut
    | some i => exact hOut i
  have hDis : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hCollar j
    | some i =>
      cases j with
      | none => exact (hCollar i).symm
      | some j => exact hPair (fun h ↦ hij (congrArg some h))
  have hOpen (i : Option ι) : IsOpen (A i) := by
    cases i with
    | none => exact hC
    | some i => exact hQ i
  have hS (i : Option ι) (x : Ambient 3) (hx : x ∈ D i \ H₀) : dropLast x ∈ A i := by
    cases i with
    | none => exact hWitness hx
    | some i => exact hSupport i hx
  have hDepth' (i : Option ι) (x : Ambient 3) (hx : x ∈ D i \ H₀) :
      -(infDist (dropLast x) (A i)ᶜ/8) ≤ x (Fin.last 2) := by
    cases i with
    | none => exact hWDepth x hx
    | some i => exact hDepth i x hx
  have hModels (i : Option ι) : UniformPhaseModel (H₀ ∪ (D i \ H₀)) K := by
    have he : H₀ ∪ (D i \ H₀) = D i := by rw [union_sdiff_self, union_eq_right.mpr (hU i)]
    rw [he]
    cases i with
    | none => exact hWModel
    | some i => exact hModel i
  have hArray := uniformPhaseModel_sliceFluid hK hDis hOpen hS hDepth' hModels
  let F := sameDimFrozenArray witness cut
  have hEq : sliceFluid H₀ (fun i ↦ D i \ H₀) = F := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl (hWOut hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        cases i with
        | none => exact Or.inl hi.1
        | some i => exact Or.inr (mem_iUnion_of_mem i hi.1)
    · intro hx
      by_cases hxH : x ∈ H₀
      · exact Or.inl hxH
      · rcases hx with hx | hx
        · exact Or.inr (mem_iUnion_of_mem none ⟨hx,hxH⟩)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion_of_mem (some i) ⟨hi,hxH⟩)
  rw [hEq] at hArray
  have hFOut : upperHalfSpace 2 ⊆ F := fun _ hx ↦ Or.inl (hWOut hx)
  have hFLow : ∀ x ∈ F, -H ≤ planarHeight x := by
    rintro x (hx | hx)
    · exact hWLow x hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hLow i x hi
  apply outwardPhaseModels_of_localModels hArray.isOpen hFOut ⟨-H,hFLow⟩
    (by nlinarith) hM hτ hτK
  intro x _ r hr
  exact ⟨F,hArray,by
    constructor <;> intro y _ hy <;> exact ⟨y,hy,by simp [mul_nonneg hτ hr.le]⟩⟩

/-- The retained comparison ball sees precisely the isolated cutoff
when the ball lies in one mounted prism. -/
theorem sameDimFrozenArray_inter_window {ι : Type*} {witness : Set (Ambient 3)}
    {cut : ι → Set (Ambient 3)} (Q : ι → Set (Ambient 2)) (collar : Set (Ambient 2))
    (hPair : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hCollar : ∀ i, Disjoint collar (Q i))
    (hOut : ∀ i, upperHalfSpace 2 ⊆ cut i)
    (hSupport : ∀ i, cut i \ upperHalfSpace 2 ⊆ dropLast ⁻¹' Q i)
    (hWitness : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' collar) (i : ι)
    {x : Ambient 3} {r : ℝ} (hBall : ball x r ⊆ dropLast ⁻¹' Q i) :
    sameDimFrozenArray witness cut ∩ ball x r = cut i ∩ ball x r := by
  have h := sameDimFrozenArray_inter_prism Q collar hPair hCollar hOut hSupport hWitness i
  simpa only [inter_assoc, inter_eq_right.mpr hBall] using congrArg (· ∩ ball x r) h

private theorem flux_target_eq_ball {D V : Set (Ambient 3)} (hV : IsOpen V)
    (hOut : upperHalfSpace 2 ⊆ V) {H : ℝ} (hFloor : ∀ z ∈ V, -H ≤ planarHeight z)
    {x : Ambient 3} {r : ℝ} (h : D ∩ ball x r = V ∩ ball x r) :
    planarEntranceMeasure hV (Dᶜ ∩ ball x r) = planarEntranceMeasure hV (ball x r) := by
  apply measure_congr
  filter_upwards [planarEntranceMeasure_ae_frontier hV hOut hFloor] with z hz
  constructor
  · exact fun hz' ↦ hz'.2
  · intro hzB
    refine ⟨?_, hzB⟩
    intro hzD
    have hzV : z ∈ V := (show z ∈ V ∩ ball x r from h ▸ ⟨hzD,hzB⟩).1
    exact hz.2 (by rwa [hV.interior_eq])

/-- Adjacent collars need no product-law comparison. Any same-dimensional
common window of two actual outward domains has uniform unnormalized flux
power domination when the radii and centers remain in fixed bounded ranges. -/
theorem uniform_initialMacrocell_flux_power {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∀ {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {D V : Set (Ambient 3)} (hD : IsOpen D) (hV : IsOpen V),
        OutwardPhaseModels 2 K M τ D → OutwardPhaseModels 2 K M τ V →
        (∀ z ∈ D, -H ≤ planarHeight z) → (∀ z ∈ V, -H ≤ planarHeight z) →
        ∀ x ∈ frontier D, ‖x‖ ≤ R → ∀ r, s ≤ r → r ≤ t →
        D ∩ ball x (Λ*r) = V ∩ ball x (Λ*r) →
        ∀ E : Set (Ambient 3), MeasurableSet E → E ⊆ Dᶜ ∩ ball x (r/2) →
          planarEntranceMeasure hD E ≤ ENNReal.ofReal C * (planarEntranceMeasure hV E)^θ := by
  obtain ⟨Λ,P,θ,hΛ,hP,hθ,hθ',hPower⟩ := uniform_phase_return_power_comparison 2 hK hM hτ hτK
  refine ⟨Λ,hΛ,?_⟩
  intro H R s t hH hR hs hst
  obtain ⟨lo,hlo,hLo⟩ := uniform_phase_planar_ball_mass_lower (n := 1) (R := R)
    hK hM hτ hτK hH (half_pos hs)
  obtain ⟨hi,hHi⟩ := uniform_planar_ball_mass_upper (n := 1) hH.le hR
    (half_pos (hs.trans_le hst))
  let C := (hi : ℝ) * P * ((lo : ℝ)⁻¹)^θ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,θ,hC,hθ,hθ',?_⟩
  intro D V hD hV hDShape hVShape hDLow hVLow x hx hxR r hsr hrt hWindow E hE hSub
  let B := Dᶜ ∩ ball x (r/2)
  let μ := planarEntranceMeasure hD
  let ν := planarEntranceMeasure hV
  have hr : 0 < r := hs.trans_le hsr
  have hBig : 0 < Λ*r := mul_pos (zero_lt_one.trans hΛ) hr
  have hXV : x ∈ frontier V := by
    have h : x ∈ frontier D ∩ ball x (Λ*r) := ⟨hx,mem_ball_self hBig⟩
    rw [← frontier_inter_open_inter isOpen_ball, hWindow, frontier_inter_open_inter isOpen_ball] at h
    exact h.1
  have hSmallSub : ball x (r/2) ⊆ ball x (Λ*r) :=
    ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hΛ hr])
  have hSmall : D ∩ ball x (r/2) = V ∩ ball x (r/2) := by
    simpa only [inter_assoc, inter_eq_right.mpr hSmallSub] using congrArg (· ∩ ball x (r/2)) hWindow
  have hμB : μ B = μ (ball x (r/2)) := flux_target_eq_ball hD hDShape.upper hDLow rfl
  have hνB : ν B = ν (ball x (r/2)) := flux_target_eq_ball hV hVShape.upper hVLow hSmall
  have hBounds {F : Set (Ambient 3)} (hF : IsOpen F) (hFShape : OutwardPhaseModels 2 K M τ F)
      (hFLow : ∀ z ∈ F, -H ≤ planarHeight z) (hXF : x ∈ frontier F) :
      (lo : ENNReal) ≤ planarEntranceMeasure hF (ball x (r/2)) ∧
        planarEntranceMeasure hF (ball x (r/2)) ≤ (hi : ENNReal) :=
    ⟨(hLo hF hFShape hFLow x hXF hxR).trans (measure_mono (ball_subset_ball (by linarith))),
      (measure_mono (ball_subset_ball (by linarith))).trans (hHi hF hFShape.upper hFLow x hxR)⟩
  have hμ := hBounds hD hDShape hDLow hx
  have hν := hBounds hV hVShape hVLow hXV
  rw [← hμB] at hμ
  rw [← hνB] at hν
  have hμfin : μ B < ∞ := hμ.2.trans_lt ENNReal.coe_lt_top
  have hνfin : ν B < ∞ := hν.2.trans_lt ENNReal.coe_lt_top
  have hlo' : 0 < (lo : ENNReal) := by exact_mod_cast hlo
  have h := measureReal_le_of_normalizeOn_power hE hSub (hlo'.trans_le hμ.1) hμfin
    (hlo'.trans_le hν.1) hνfin
    (hPower hD hV hDShape hVShape x hx hXV r hr hWindow).1
  have hμreal : μ.real B ≤ (hi : ℝ) := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hμ.2
  have hνreal : (lo : ℝ) ≤ ν.real B := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono hνfin.ne hν.1
  have hInv : (ν.real B)⁻¹ ≤ (lo : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hlo) hνreal
  have hCoef : μ.real B * P * (ν.real B)⁻¹^θ ≤ C := by dsimp [C]; gcongr
  have hReal := h.trans (mul_le_mul_of_nonneg_right hCoef
    (Real.rpow_nonneg (show 0 ≤ ν.real E from ENNReal.toReal_nonneg) _))
  have hOf := ENNReal.ofReal_le_ofReal hReal
  rw [ofReal_measureReal (measure_ne_top_of_subset hSub hμfin.ne), ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ ν.real E from ENNReal.toReal_nonneg) hθ.le,
    ofReal_measureReal (measure_ne_top_of_subset hSub hνfin.ne)] at hOf
  exact hOf

/-- A fixed finite spatial net suffices at every physical cutoff depth.
Representatives may move with the frontier, and their cell labels remain
fixed. Empty net balls use a genuine pre-existing center in the same cell. -/
theorem exists_initialMacrocell_window_net {ι : Type} [Fintype ι]
    (F Retained : ℕ → Set (Ambient 3)) (hOpen : ∀ m, IsOpen (F m)) (Q : ι → Set (Ambient 2))
    {R Λ r : ℝ} (hr : 0 < r)
    (hDummy : ∀ m i, ∃ x ∈ frontier (F m), ‖x‖ ≤ R ∧
      ball x (Λ*r) ⊆ dropLast ⁻¹' Q i)
    (hRetained : ∀ m z, z ∈ Retained m → z ∈ frontier (F m) ∧ ‖z‖ ≤ R ∧
      ∃ i, ball z (Λ*r) ⊆ dropLast ⁻¹' Q i) :
    ∃ (J : Type) (_ : Fintype J) (i : J → ι) (x : ℕ → J → Ambient 3),
      (∀ m j, x m j ∈ frontier (F m) ∧ ‖x m j‖ ≤ R ∧
        ball (x m j) (Λ*r) ⊆ dropLast ⁻¹' Q (i j)) ∧
      ∀ m, Retained m ⊆ ⋃ j, (F m)ᶜ ∩ ball (x m j) (r/2) := by
  classical
  obtain ⟨net, _, hNetFin, hNet⟩ :=
    (isCompact_closedBall (0 : Ambient 3) R).finite_cover_balls (show 0 < r/4 by positivity)
  let X := {v : Ambient 3 // v ∈ net}
  let _ : Fintype X := hNetFin.fintype
  let J := ι × X
  let P (m : ℕ) (i : ι) (z : Ambient 3) :=
    z ∈ frontier (F m) ∧ ‖z‖ ≤ R ∧ ball z (Λ*r) ⊆ dropLast ⁻¹' Q i
  choose dummy hD using hDummy
  let Nearby (m : ℕ) (j : J) := ∃ z, P m j.1 z ∧ z ∈ ball j.2.val (r/4)
  let x (m : ℕ) (j : J) : Ambient 3 := if h : Nearby m j then h.choose else dummy m j.1
  have hP (m : ℕ) (j : J) : P m j.1 (x m j) := by
    by_cases h : Nearby m j
    · simpa only [x, dite_eq_left h] using h.choose_spec.1
    · simpa only [x, dite_eq_right h] using hD m j.1
  refine ⟨J, inferInstance, Prod.fst, x, hP, ?_⟩
  intro m z hz
  obtain ⟨hzF,hzR,i,hi⟩ := hRetained m z hz
  have hBall : z ∈ closedBall (0 : Ambient 3) R := by simpa only [mem_closedBall, dist_zero_right]
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hNet hBall)
  obtain ⟨hvNet,hzNear⟩ := mem_iUnion.mp hv
  let j : J := (i, ⟨v,hvNet⟩)
  have hNear : Nearby m j := ⟨z,⟨hzF,hzR,hi⟩,hzNear⟩
  have hxNear : x m j ∈ ball v (r/4) := by
    simpa only [x, dite_eq_left hNear] using hNear.choose_spec.2
  have hzDist : dist z (x m j) < r/2 := by
    have h₁ := mem_ball.mp hzNear
    have h₂ := mem_ball.mp hxNear
    have h₃ := dist_triangle_right z (x m j) v
    linarith
  refine mem_iUnion.mpr ⟨j,?_,mem_ball.mpr hzDist⟩
  intro hzIn
  exact hzF.2 (by rwa [(hOpen m).interior_eq])

/-- A finite set of retained horizontal windows and a small discarded collar
transfer the actual cutoff list estimates to the glued three-dimensional
frozen root. Only the boundary of the observation set needs to be covered. -/
theorem uniform_initialMacrocell_frozen_small_lists {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {ι J : Type*} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (witness : Set (Ambient 3)) (hw : IsOpen witness)
        (cut : ℕ → ι → Set (Ambient 3)) (hOpen : ∀ m i, IsOpen (cut m i))
        (Q : ι → Set (Ambient 2)) (collar : Set (Ambient 2))
        (_hPair : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
        (_hCollar : ∀ i, Disjoint collar (Q i))
        (_hOut : ∀ m i, upperHalfSpace 2 ⊆ cut m i)
        (_hSupport : ∀ m i, cut m i \ upperHalfSpace 2 ⊆ dropLast ⁻¹' Q i)
        (_hWitness : witness \ upperHalfSpace 2 ⊆ dropLast ⁻¹' collar),
      let F := fun m ↦ sameDimFrozenArray witness (cut m)
      let hF := fun m ↦ isOpen_sameDimFrozenArray hw (hOpen m)
      ∀ (i : J → ι) (_hShapeF : ∀ m, OutwardPhaseModels 2 K M τ (F m))
        (_hShapeCut : ∀ m j, OutwardPhaseModels 2 K M τ (cut m (i j)))
        (_hLow : ∀ m z, z ∈ F m → -H ≤ planarHeight z)
        (x : ℕ → J → Ambient 3) (r : ℕ → J → ℝ)
        (_hx : ∀ m j, x m j ∈ frontier (F m)) (_hxR : ∀ m j, ‖x m j‖ ≤ R)
        (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
        (_hWindow : ∀ m j, ball (x m j) (Λ*r m j) ⊆ dropLast ⁻¹' Q (i j)),
      let W := fun m j ↦ (F m)ᶜ ∩ ball (x m j) (r m j/2)
      ∀ (B E : ℕ → Set (Ambient 3))
        (_hCover : ∀ m, (B m ∩ frontier (F m)) \ E m ⊆ ⋃ j, W m j)
        (σ : ℕ → ℝ) (k : ℕ → ℕ)
        (_hCutoff : ∀ j (e : ENNReal), 0 < e → ∀ᶠ m in atTop,
          ∀ S : Finset (Grid 3), S.card ≤ k m →
            planarEntranceMeasure (hOpen m (i j)) (W m j ∩ cellEvent (σ m) S) < e)
        {δ ε : ENNReal} (_hδ : δ < ε)
        (_hDiscard : ∀ᶠ m in atTop, planarEntranceMeasure (hF m) (E m) ≤ δ),
      ∀ᶠ m in atTop, ∀ S : Finset (Grid 3), S.card ≤ k m →
        planarEntranceMeasure (hF m) (B m ∩ cellEvent (σ m) S) < ε := by
  classical
  obtain ⟨Λ,hΛ,hDom⟩ := uniform_initialMacrocell_flux_power hK hM hτ hτK
  refine ⟨Λ,hΛ,?_⟩
  intro ι J _ H R s t hH hR hs hst
  obtain ⟨P,θ,_,hθ,_,hCompare⟩ := hDom hH hR hs hst
  intro witness hw cut hOpen Q collar hPair hCollar hOut hSupport hWitness F hF
    i hShapeF hShapeCut hLow x r hx hxR hr hWindow W B E hCover σ k hCutoff δ ε hδε hDiscard
  let C := (Fintype.card J : ENNReal) * ENNReal.ofReal P
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hv := ((tendsto_const_nhds (x := δ)).add
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC hθ)).eventually_lt_const
    (show δ + 0 < ε by simpa only [add_zero] using hδε)
  obtain ⟨e, he, he'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ENNReal))).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hsmall := (eventually_all_finset (Finset.univ : Finset J)).2 (fun j _ ↦ hCutoff j e he)
  filter_upwards [hsmall, hDiscard] with m hm hδ S hS
  let μ := planarEntranceMeasure (hF m)
  let V (j : J) := W m j ∩ cellEvent (σ m) S
  have hBoundary : ∀ᵐ z ∂μ, z ∈ frontier (F m) :=
    planarEntranceMeasure_ae_frontier (hF m) (hShapeF m).upper (hLow m)
  have hsub : (B m ∩ cellEvent (σ m) S) ≤ᵐ[μ] E m ∪ ⋃ j, V j := by
    filter_upwards [hBoundary] with z hz hB
    by_cases hE : z ∈ E m
    · exact Or.inl hE
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover m ⟨⟨hB.1,hz⟩,hE⟩)
      exact Or.inr (mem_iUnion.mpr ⟨j,hj,hB.2⟩)
  have hCutSubset (m : ℕ) (j : J) : cut m (i j) ⊆ F m := fun _ hz ↦
    Or.inr (mem_iUnion_of_mem _ hz)
  have hBound (j : J) : μ (V j) ≤ ENNReal.ofReal P * e^θ := by
    have hEq := sameDimFrozenArray_inter_window Q collar hPair hCollar (hOut m) (hSupport m)
      hWitness (i j) (hWindow m j)
    have hMeas : MeasurableSet (V j) := ((hF m).measurableSet.compl.inter
      measurableSet_ball).inter (measurable_cellEvent _ _)
    have h := hCompare (hF m) (hOpen m (i j)) (hShapeF m) (hShapeCut m j)
      (hLow m) (fun z hz ↦ hLow m z (hCutSubset m j hz)) (x m j) (hx m j) (hxR m j)
      (r m j) (hr m j).1 (hr m j).2 hEq (V j) hMeas inter_subset_left
    exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
      (hm j (Finset.mem_univ j) S hS).le hθ.le) _)
  calc
    μ (B m ∩ cellEvent (σ m) S) ≤ μ (E m ∪ ⋃ j, V j) := measure_mono_ae hsub
    _ ≤ μ (E m) + ∑ j, μ (V j) := (measure_union_le _ _).trans
      (add_le_add le_rfl (by simpa only [tsum_fintype] using (measure_iUnion_le V (μ := μ))))
    _ ≤ δ + ∑ _j : J, ENNReal.ofReal P * e^θ := add_le_add hδ (Finset.sum_le_sum fun j _ ↦ hBound j)
    _ = δ + C * e^θ := by simp [C, nsmul_eq_mul, mul_assoc]
    _ < ε := he'

end

end ABG5
