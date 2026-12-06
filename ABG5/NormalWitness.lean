module

public import ABG5.Geometry
public import Harmonic.PlanarLayers
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-! The G26 negative tent supplies one flat and one tilted Euclidean window per base coordinate. -/

@[expose] public section
namespace ABG5.NormalWitness

open Harmonic Metric Set

noncomputable section

/-- The nonpositive graph on the flat collar, in coordinates centered at the tent. -/
def negativeTent {d : ℕ} (a ρ : ℝ) (x : Fin d → ℝ) : ℝ := -a * max (ρ - ‖x‖) 0

theorem negativeTent_continuous {d : ℕ} (a ρ : ℝ) :
    Continuous (negativeTent (d := d) a ρ) :=
  continuous_const.mul ((continuous_const.sub continuous_norm).max continuous_const)

theorem negativeTent_compact {d : ℕ} (a ρ : ℝ) :
    HasCompactSupport (negativeTent (d := d) a ρ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
  intro x hx
  by_contra hx'
  have h : ρ ≤ ‖x‖ := le_of_lt (lt_of_not_ge
    (show ¬ ‖x‖ ≤ ρ by simpa [mem_closedBall, dist_eq_norm] using hx'))
  exact hx (by simp [negativeTent, max_eq_right (sub_nonpos.mpr h)])

/-- The witness changes height only in the interval `[-aρ,0]`. -/
theorem negativeTent_height_bounds {d : ℕ} {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (x : Fin d → ℝ) : -(a*ρ) ≤ negativeTent a ρ x ∧ negativeTent a ρ x ≤ 0 := by
  have hx : max (ρ - ‖x‖) 0 ≤ ρ := max_le (sub_le_self _ (norm_nonneg _)) hρ
  constructor
  · have h := mul_le_mul_of_nonneg_left hx ha
    unfold negativeTent
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_right _ _)

/-- Tangential coordinates, equipped with the supremum norm on the coordinate product. -/
def baseCoords {d : ℕ} (x : Ambient (d+1)) : Fin d → ℝ := fun j => x.ofLp j.castSucc

/-- The open fluid above the tent, equal to the original upper half-space away from its footprint. -/
def fluid {d : ℕ} (a ρ : ℝ) : Set (Ambient (d+1)) :=
  {x | negativeTent a ρ (baseCoords x) < x.ofLp (Fin.last d)}

/-- `none` denotes the flat disk. `some i` denotes the positive `i`-facet. -/
def panelCenter {d : ℕ} (a ρ : ℝ) (i₀ : Fin d) : Option (Fin d) → Ambient (d+1)
  | none => horizontalLayer 0 (EuclideanSpace.single i₀ (2*ρ))
  | some i => horizontalLayer (-(a*ρ/2)) (EuclideanSpace.single i (ρ/2))

/-- In G26 normalization the windows are Euclidean balls of radius `ρ/8`. -/
def windowRadius (ρ : ℝ) : ℝ := ρ/8

/-- The frozen graph is affine on windows twice as large as those used for translation. -/
def affineRadius (ρ : ℝ) : ℝ := ρ/4

/-- The panel's linear functional has normal `(0,1)` or `(-a eᵢ,1)`. -/
def panelLinear {d : ℕ} (a : ℝ) : Option (Fin d) → Ambient (d+1) →L[ℝ] ℝ
  | none => EuclideanSpace.proj (Fin.last d)
  | some i => EuclideanSpace.proj (Fin.last d) - a • EuclideanSpace.proj i.castSucc

@[simp] theorem panelLinear_flat {d : ℕ} (a : ℝ) (x : Ambient (d+1)) :
    panelLinear a none x = x.ofLp (Fin.last d) := rfl

@[simp] theorem panelLinear_tilt {d : ℕ} (a : ℝ) (i : Fin d) (x : Ambient (d+1)) :
    panelLinear a (some i) x = x.ofLp (Fin.last d) - a*x.ofLp i.castSucc := rfl

private theorem horizontalLayer_castSucc {d : ℕ} (v : ℝ) (x : Ambient d) (j : Fin d) :
    (horizontalLayer v x).ofLp j.castSucc = x.ofLp j := by
  change Fin.snoc (α := fun _ : Fin (d+1) => ℝ) x.ofLp v j.castSucc = x.ofLp j
  exact Fin.snoc_castSucc _ _ _

private theorem coord_dist_le {d : ℕ} (x y : Ambient d) (j : Fin d) :
    |x.ofLp j - y.ofLp j| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x-y) j

private theorem baseCoords_flat_center {d : ℕ} (a ρ : ℝ) (i₀ : Fin d) (j : Fin d) :
    baseCoords (panelCenter a ρ i₀ none) j = if j = i₀ then 2*ρ else 0 := by
  simp only [baseCoords, panelCenter, horizontalLayer_castSucc, EuclideanSpace.single]
  rw [PiLp.single_apply, eq_comm]

private theorem baseCoords_tilt_center {d : ℕ} (a ρ : ℝ) (i₀ i j : Fin d) :
    baseCoords (panelCenter a ρ i₀ (some i)) j = if j = i then ρ/2 else 0 := by
  simp only [baseCoords, panelCenter, horizontalLayer_castSucc, EuclideanSpace.single]
  rw [PiLp.single_apply, eq_comm]

/-- Distinct labels give disjoint Euclidean affine windows. -/
theorem affineWindows_disjoint {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (i₀ : Fin d)
    {i j : Option (Fin d)} (hij : i ≠ j) :
    Disjoint (ball (panelCenter a ρ i₀ i) (affineRadius ρ))
      (ball (panelCenter a ρ i₀ j) (affineRadius ρ)) := by
  have hcent : ρ/2 ≤ dist (panelCenter a ρ i₀ i) (panelCenter a ρ i₀ j) := by
    have hcoord (k : Fin d) :
        |baseCoords (panelCenter a ρ i₀ i) k - baseCoords (panelCenter a ρ i₀ j) k| ≤
          dist (panelCenter a ρ i₀ i) (panelCenter a ρ i₀ j) := coord_dist_le _ _ k.castSucc
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        have hh := hcoord i₀
        rw [baseCoords_flat_center, ite_eq_left rfl, baseCoords_tilt_center] at hh
        by_cases hj : i₀ = j
        · rw [ite_eq_left hj, abs_of_nonneg (by linarith)] at hh
          linarith
        · rw [ite_eq_right hj, sub_zero, abs_of_nonneg (by positivity)] at hh
          linarith
    | some i =>
      cases j with
      | none =>
        have hh := hcoord i₀
        rw [baseCoords_tilt_center, baseCoords_flat_center, ite_eq_left rfl] at hh
        by_cases hi : i₀ = i
        · rw [ite_eq_left hi, abs_of_nonpos (by linarith)] at hh
          linarith
        · rw [ite_eq_right hi, abs_of_nonpos (by linarith)] at hh
          linarith
      | some j =>
        have hne : i ≠ j := fun h => hij (congrArg some h)
        have hh := hcoord i
        rw [baseCoords_tilt_center, ite_eq_left rfl, baseCoords_tilt_center, ite_eq_right hne,
          sub_zero, abs_of_pos (half_pos hρ)] at hh
        exact hh
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  have ht := dist_triangle (panelCenter a ρ i₀ i) x (panelCenter a ρ i₀ j)
  rw [dist_comm (panelCenter a ρ i₀ i) x] at ht
  unfold affineRadius at hx' hy'
  linarith

private theorem negativeTent_flat_window {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (a : ℝ) (i₀ : Fin d) {x : Ambient (d+1)}
    (hx : x ∈ ball (panelCenter a ρ i₀ none) (affineRadius ρ)) :
    negativeTent a ρ (baseCoords x) = 0 := by
  have hd := (coord_dist_le x (panelCenter a ρ i₀ none) i₀.castSucc).trans_lt (mem_ball.mp hx)
  change |baseCoords x i₀ - baseCoords (panelCenter a ρ i₀ none) i₀| < ρ/4 at hd
  rw [baseCoords_flat_center, ite_eq_left rfl, abs_lt] at hd
  have hi : ρ ≤ baseCoords x i₀ := by linarith [hd.1]
  have hn : ρ ≤ ‖baseCoords x‖ := hi.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (baseCoords x) i₀))
  simp [negativeTent, max_eq_right (sub_nonpos.mpr hn)]

private theorem negativeTent_tilt_window {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (a : ℝ) (i₀ i : Fin d) {x : Ambient (d+1)}
    (hx : x ∈ ball (panelCenter a ρ i₀ (some i)) (affineRadius ρ)) :
    negativeTent a ρ (baseCoords x) = -a*(ρ - baseCoords x i) := by
  have hd (j : Fin d) := (coord_dist_le x (panelCenter a ρ i₀ (some i)) j.castSucc).trans_lt
    (mem_ball.mp hx)
  have hcoord (j : Fin d) : |baseCoords x j - (if j = i then ρ/2 else 0)| < ρ/4 := by
    simpa [baseCoords_tilt_center] using
      (show |baseCoords x j - baseCoords (panelCenter a ρ i₀ (some i)) j| < ρ/4 from hd j)
  have hi := hcoord i
  rw [ite_eq_left rfl, abs_lt] at hi
  have hi₀ : 0 ≤ baseCoords x i := by linarith [hi.1]
  have hnorm : ‖baseCoords x‖ = baseCoords x i := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg hi₀).mpr
      intro j
      by_cases hj : j = i
      · rw [hj, Real.norm_eq_abs, abs_of_nonneg hi₀]
      · have hh := hcoord j
        rw [ite_eq_right hj, sub_zero] at hh
        rw [Real.norm_eq_abs]
        linarith [hi.1]
    · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (baseCoords x) i)
  rw [negativeTent, hnorm, max_eq_left (by linarith [hi.2])]

/-- Every literal witness window cuts the frozen fluid by its specified affine plane. -/
theorem fluid_iff_panel {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (i₀ : Fin d)
    (i : Option (Fin d)) {x : Ambient (d+1)}
    (hx : x ∈ ball (panelCenter a ρ i₀ i) (affineRadius ρ)) :
    x ∈ fluid a ρ ↔ 0 < panelLinear a i (x - panelCenter a ρ i₀ i) := by
  cases i with
  | none =>
    change negativeTent a ρ (baseCoords x) < x.ofLp (Fin.last d) ↔ _
    rw [negativeTent_flat_window hρ a i₀ hx, panelLinear_flat]
    change 0 < x.ofLp (Fin.last d) ↔ 0 < x.ofLp (Fin.last d) -
      (panelCenter a ρ i₀ none).ofLp (Fin.last d)
    simp only [panelCenter, horizontalLayer_height, sub_zero]
  | some i =>
    change negativeTent a ρ (baseCoords x) < x.ofLp (Fin.last d) ↔ _
    rw [negativeTent_tilt_window hρ a i₀ i hx, panelLinear_tilt]
    change -a*(ρ - baseCoords x i) < x.ofLp (Fin.last d) ↔
      0 < (x.ofLp (Fin.last d) - (panelCenter a ρ i₀ (some i)).ofLp (Fin.last d)) -
        a*(baseCoords x i - baseCoords (panelCenter a ρ i₀ (some i)) i)
    rw [baseCoords_tilt_center, ite_eq_left rfl]
    simp only [panelCenter, horizontalLayer_height]
    constructor <;> intro h <;> linarith

/-- The windows and the supported perturbation fit inside a flat collar of horizontal halfwidth `3ρ`. -/
theorem window_in_flat_collar {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (i₀ : Fin d)
    (i : Option (Fin d)) {x : Ambient (d+1)}
    (hx : x ∈ ball (panelCenter a ρ i₀ i) (windowRadius ρ)) : ‖baseCoords x‖ < 3*ρ := by
  apply (pi_norm_lt_iff (by positivity : 0 < 3*ρ)).mpr
  intro j
  have hc : |baseCoords (panelCenter a ρ i₀ i) j| ≤ 2*ρ := by
    cases i with
    | none => rw [baseCoords_flat_center]; split <;> simp [abs_of_nonneg hρ.le, hρ.le]
    | some i =>
      rw [baseCoords_tilt_center]
      split
      · rw [abs_of_nonneg (by positivity)]; linarith
      · simp [hρ.le]
  have hd : |baseCoords x j - baseCoords (panelCenter a ρ i₀ i) j| < ρ/8 :=
    (coord_dist_le x (panelCenter a ρ i₀ i) j.castSucc).trans_lt (mem_ball.mp hx)
  have ht := abs_sub_le (baseCoords x j) (baseCoords (panelCenter a ρ i₀ i) j) 0
  rw [sub_zero, sub_zero] at ht
  rw [Real.norm_eq_abs]
  linarith

/-- Local translation along `v` takes a short segment through every boundary point in the patch. -/
def LocallyTranslates {d : ℕ} (S P : Set (Ambient (d+1))) (v : Ambient (d+1)) : Prop :=
  ∀ x ∈ S ∩ P, ∃ η > 0, ∀ t : ℝ, |t| < η → x + t • v ∈ S

/-- The repeated boundary has a companion in the middle quarter of each witness
window and stays in that window's slab of halfwidth `δ` in affine coordinates. -/
structure WindowBands {d : ℕ} (a ρ : ℝ) (i₀ : Fin d) (S P : Set (Ambient (d+1))) (δ : ℝ) : Prop where
  windows : ∀ i, ball (panelCenter a ρ i₀ i) (windowRadius ρ) ⊆ P
  companions : ∀ i, ∃ x ∈ S, x ∈ ball (panelCenter a ρ i₀ i) (windowRadius ρ/4)
  slab : ∀ i, ∀ x ∈ S ∩ ball (panelCenter a ρ i₀ i) (windowRadius ρ),
    |panelLinear a i (x - panelCenter a ρ i₀ i)| ≤ δ

/-- A common segment time for directions of coordinate supremum norm one. -/
def segmentTime (d : ℕ) (ρ : ℝ) : ℝ := windowRadius ρ / (4*((d:ℝ)+1))

private theorem segmentTime_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    0 < segmentTime d ρ := by unfold segmentTime windowRadius; positivity

private theorem translate_endpoint {d : ℕ} {S P : Set (Ambient (d+1))}
    (hS : IsClosed S) {w x : Ambient (d+1)} (h : LocallyTranslates S P w)
    {T : ℝ} (hT : 0 ≤ T) (hx : x ∈ S) (hP : ∀ t ∈ Icc 0 T, x + t • w ∈ P) :
    x + T • w ∈ S := by
  let I := Icc (0:ℝ) T
  let f : I → Ambient (d+1) := fun t => x + (t:ℝ) • w
  let F := f ⁻¹' S
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hf : Continuous f := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hc : IsClosed F := hS.preimage hf
  have ho : IsOpen F := by
    apply Metric.isOpen_iff.mpr
    intro t ht
    obtain ⟨ε, hε, hn⟩ := h (f t) ⟨ht, hP t t.property⟩
    refine ⟨ε, hε, fun s hs => ?_⟩
    have hd : |(s:ℝ) - (t:ℝ)| < ε := by
      rw [← Real.dist_eq]
      exact (mem_ball.mp hs : dist s t < ε)
    change x + (s:ℝ) • w ∈ S
    have he : x + (s:ℝ) • w = (x + (t:ℝ) • w) + ((s:ℝ) - (t:ℝ)) • w := by
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [he]
    exact hn _ hd
  have hzero : (⟨0, left_mem_Icc.mpr hT⟩ : I) ∈ F := by simpa [F, f] using hx
  have hfull : F = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨_, hzero⟩
  have hend : (⟨T, right_mem_Icc.mpr hT⟩ : I) ∈ F := by simp [hfull]
  exact hend

private theorem LocallyTranslates.inv_smul {d : ℕ} {S P : Set (Ambient (d+1))}
    {v : Ambient (d+1)} (h : LocallyTranslates S P v) {m : ℝ} (hm : 0 < m) :
    LocallyTranslates S P (m⁻¹ • v) := by
  intro x hx
  obtain ⟨ε, hε, hstep⟩ := h x hx
  refine ⟨ε*m, mul_pos hε hm, fun t ht => ?_⟩
  rw [smul_smul, ← div_eq_mul_inv]
  apply hstep
  rwa [abs_div, abs_of_pos hm, div_lt_iff₀ hm]

private theorem euclideanNorm_le_of_coord_sup_one {d : ℕ} {w : Ambient (d+1)}
    (hw : ‖w.ofLp‖ = 1) : ‖w‖ ≤ (d:ℝ)+1 := by
  have hcoord (j : Fin (d+1)) : ‖w j‖ ≤ 1 := (norm_le_pi_norm w.ofLp j).trans (le_of_eq hw)
  have hsq : ‖w‖^2 ≤ (d:ℝ)+1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin (d+1), (1:ℝ) :=
        Finset.sum_le_sum (fun j _ => by nlinarith [hcoord j, norm_nonneg (w j)])
      _ = _ := by simp
  by_contra! h
  have hs := pow_lt_pow_left₀ h (by positivity : 0 ≤ (d:ℝ)+1) (by decide : 2 ≠ 0)
  nlinarith [sq_nonneg (d:ℝ), Nat.cast_nonneg (α := ℝ) d]

private theorem panel_dir_bound {d : ℕ} {a ρ δ : ℝ} {i₀ : Fin d} (hρ : 0 < ρ)
    {S P : Set (Ambient (d+1))} (hS : IsClosed S)
    (bands : WindowBands a ρ i₀ S P δ) {w : Ambient (d+1)} (hw : ‖w.ofLp‖ = 1)
    (h : LocallyTranslates S P w) (j : Option (Fin d)) :
    |panelLinear a j w| ≤ 2*δ / segmentTime d ρ := by
  obtain ⟨x, hx, hxwin⟩ := bands.companions j
  let c := panelCenter a ρ i₀ j
  let R := windowRadius ρ
  let T := segmentTime d ρ
  have hR : 0 < R := by dsimp [R, windowRadius]; positivity
  have hT : 0 < T := segmentTime_pos hρ
  have hnorm := euclideanNorm_le_of_coord_sup_one hw
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) : x + t • w ∈ ball c R := by
    have hd : dist (x + t • w) x ≤ R/4 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc
        t*‖w‖ ≤ T*((d:ℝ)+1) := mul_le_mul ht.2 hnorm (norm_nonneg _) hT.le
        _ = _ := by dsimp [T, segmentTime, R]; field_simp
    have hxwin' : dist x c < R/4 := mem_ball.mp hxwin
    exact mem_ball.mpr (by linarith [dist_triangle (x+t • w) x c])
  have hy := translate_endpoint hS h hT.le hx (fun t ht => bands.windows j (hstay t ht))
  have h₁ := bands.slab j x ⟨hx, by simpa using hstay 0 (left_mem_Icc.mpr hT.le)⟩
  have h₂ := bands.slab j (x + T • w) ⟨hy, hstay T (right_mem_Icc.mpr hT.le)⟩
  have hdiff : panelLinear a j (x+T • w-c) - panelLinear a j (x-c) = T * panelLinear a j w := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  have hbound := abs_sub_le (panelLinear a j (x+T • w-c)) 0 (panelLinear a j (x-c))
  rw [hdiff, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hT] at hbound
  rw [le_div_iff₀ hT, mul_comm]
  exact hbound.trans (by linarith)

/-- A repeated boundary satisfying the literal window tests has no nonzero local
translation direction on any patch containing these witness balls. -/
theorem no_local_translation {d : ℕ} {a ρ δ : ℝ} {i₀ : Fin d} (ha : 0 < a) (hρ : 0 < ρ)
    {S P : Set (Ambient (d+1))} (hS : IsClosed S) (bands : WindowBands a ρ i₀ S P δ)
    (hthin₁ : 2*δ < segmentTime d ρ) (hthin₂ : 4*δ < a * segmentTime d ρ)
    {v : Ambient (d+1)} (h : LocallyTranslates S P v) : v = 0 := by
  by_contra hv
  let m := ‖v.ofLp‖
  let w := m⁻¹ • v
  have hm : 0 < m := norm_pos_iff.mpr (fun hzero => hv (WithLp.ofLp_injective 2 hzero))
  have hw : ‖w.ofLp‖ = 1 := by
    change ‖m⁻¹ • v.ofLp‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
    exact inv_mul_cancel₀ hm.ne'
  have htrans : LocallyTranslates S P w := h.inv_smul hm
  have hbound := panel_dir_bound hρ hS bands hw htrans
  have hT := segmentTime_pos (d := d) hρ
  let ε := 2*δ / segmentTime d ρ
  have hε : ε < 1 := (div_lt_iff₀ hT).mpr (by simpa using hthin₁)
  have h2ε : 2*ε < a := by
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ hT]
    linarith
  obtain ⟨j, hj⟩ := (IsGreatest.pi_norm w.ofLp).1
  change ‖w.ofLp j‖ = ‖w.ofLp‖ at hj
  rw [hw, Real.norm_eq_abs] at hj
  have hnormal : |w.ofLp (Fin.last d)| = 1 ∨ ∃ i : Fin d, |w.ofLp i.castSucc| = 1 := by
    revert hj
    exact Fin.lastCases (fun h => Or.inl h) (fun i h => Or.inr ⟨i,h⟩) j
  exact ABG5.panel_obstruction ha hε h2ε hnormal (hbound none) (fun i => hbound (some i))

/-- The normals of the `d+1` displayed panels have trivial common kernel. -/
theorem panels_common_kernel {d : ℕ} {a : ℝ} (ha : 0 < a) {v : Ambient (d+1)}
    (h : ∀ i, panelLinear a i v = 0) : v = 0 := by
  have hflat : v.ofLp (Fin.last d) = 0 := h none
  have htilt (j : Fin d) : v.ofLp j.castSucc = 0 := by
    have ht := h (some j)
    rw [panelLinear_tilt, hflat, zero_sub, neg_eq_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left ha.ne'
  apply WithLp.ofLp_injective 2
  funext j
  exact Fin.lastCases hflat htilt j

/-- Euclidean unit in the height direction. -/
def verticalUnit (d : ℕ) : Ambient (d+1) := EuclideanSpace.single (Fin.last d) 1

@[simp] theorem norm_verticalUnit (d : ℕ) : ‖verticalUnit d‖ = 1 := by
  simp [verticalUnit, EuclideanSpace.single, PiLp.norm_single]

@[simp] theorem panelLinear_verticalUnit {d : ℕ} (a : ℝ) (i : Option (Fin d)) :
    panelLinear a i (verticalUnit d) = 1 := by
  cases i <;> simp [verticalUnit, EuclideanSpace.single]

private theorem boundary_fluid_level {d : ℕ} (a ρ : ℝ) :
    frontier (fluid (d := d) a ρ) = {x | negativeTent a ρ (baseCoords x) = x.ofLp (Fin.last d)} := by
  have hBase : Continuous (baseCoords (d := d)) := continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc
  have hTent := (negativeTent_continuous a ρ).comp hBase
  have hHeight := PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) (Fin.last d)
  refine Subset.antisymm (frontier_lt_subset_eq hTent hHeight) ?_
  intro x hx
  have hOpen : IsOpen (fluid (d := d) a ρ) := isOpen_lt hTent hHeight
  rw [frontier, hOpen.interior_eq]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let y := x + (ε/2) • verticalUnit d
    refine ⟨y, ?_, ?_⟩
    · have he : baseCoords y = baseCoords x := by
        funext j
        change x.ofLp j.castSucc + (ε/2)*(verticalUnit d).ofLp j.castSucc = x.ofLp _
        simp [verticalUnit, EuclideanSpace.single]
      have hy : y.ofLp (Fin.last d) = x.ofLp (Fin.last d) + ε/2 := by
        change x.ofLp (Fin.last d) + (ε/2)*(verticalUnit d).ofLp (Fin.last d) = _
        simp [verticalUnit, EuclideanSpace.single]
      change negativeTent a ρ (baseCoords y) < y.ofLp (Fin.last d)
      rw [he, hy, show negativeTent a ρ (baseCoords x) = x.ofLp (Fin.last d) from hx]
      linarith
    · rw [dist_comm, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, norm_verticalUnit, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
  · intro hlt
    exact (not_lt_of_ge (le_of_eq hx.symm)) hlt

/-- On the larger ball the actual tent boundary is precisely the indicated planar disk. -/
theorem frontier_iff_panel {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (i₀ : Fin d)
    (i : Option (Fin d)) {x : Ambient (d+1)}
    (hx : x ∈ ball (panelCenter a ρ i₀ i) (affineRadius ρ)) :
    x ∈ frontier (fluid a ρ) ↔ panelLinear a i (x - panelCenter a ρ i₀ i) = 0 := by
  rw [boundary_fluid_level]
  change negativeTent a ρ (baseCoords x) = x.ofLp (Fin.last d) ↔ _
  cases i with
  | none =>
    rw [negativeTent_flat_window hρ a i₀ hx, panelLinear_flat]
    change 0 = x.ofLp (Fin.last d) ↔ x.ofLp (Fin.last d) -
      (panelCenter a ρ i₀ none).ofLp (Fin.last d) = 0
    simp only [panelCenter, horizontalLayer_height, sub_zero, eq_comm]
  | some i =>
    rw [negativeTent_tilt_window hρ a i₀ i hx, panelLinear_tilt]
    change -a*(ρ - baseCoords x i) = x.ofLp (Fin.last d) ↔
      (x.ofLp (Fin.last d) - (panelCenter a ρ i₀ (some i)).ofLp (Fin.last d)) -
        a*(baseCoords x i - baseCoords (panelCenter a ρ i₀ (some i)) i) = 0
    rw [baseCoords_tilt_center, ite_eq_left rfl]
    simp only [panelCenter, horizontalLayer_height]
    constructor <;> intro h <;> linarith

end

end ABG5.NormalWitness
