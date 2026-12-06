module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Selection of one marked sequence of sets, indexed by excess dimension above three.
The rule keeps the actual set and the full-amplitude reference as different objects.
No probabilistic estimate is postulated globally. -/
@[expose] public section

namespace ABG5

open Set

abbrev Point (k : ℕ) := Fin (k + 3) → ℝ

def zeroEmbed {k : ℕ} (x : Point k) : Point (k+1) := Fin.snoc x 0

def Section {k : ℕ} (D : Set (Point k)) (E : Set (Point (k+1))) : Prop :=
  zeroEmbed ⁻¹' E = D

noncomputable def loss (q : ℚ) (k : ℕ) : ℝ := (q : ℝ) / 2 / 2 ^ k

noncomputable def reserve (q : ℚ) (k : ℕ) : ℝ := (q : ℝ) + q / 2 ^ k

def lower (q : ℚ) (k : ℕ) : ℚ := q - (3/4 : ℚ) * (q / 2 ^ k)
def target (q : ℚ) (k : ℕ) : ℚ := q - (11/16 : ℚ) * (q / 2 ^ k)
def upper (q : ℚ) (k : ℕ) : ℚ := q - (5/8 : ℚ) * (q / 2 ^ k)

theorem total_loss (q : ℚ) : HasSum (loss q) (q : ℝ) := hasSum_geometric_two' _

private theorem half_decay (q : ℚ) (k : ℕ) :
    q / 2 ^ (k+1) = (q / 2 ^ k) / 2 := by rw [pow_succ, div_div]

theorem windows {q : ℚ} (hq : 0 < q) (k : ℕ) :
    0 < lower q k ∧ lower q k < target q k ∧ target q k < upper q k ∧
    upper q k < lower q (k+1) ∧ upper q k < q := by
  have hpow : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hp : 0 < q / 2 ^ k := by positivity
  have hb : q / 2 ^ k ≤ q := div_le_self hq.le hpow
  unfold lower target upper
  rw [half_decay]
  constructor <;> [linarith; skip]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem reserve_step (q : ℚ) (k : ℕ) :
    reserve q k - loss q k = reserve q (k+1) := by
  unfold reserve loss
  rw [pow_succ, ← div_div]
  ring

theorem reserve_above {q : ℚ} (hq : 0 < q) (k : ℕ) : (q : ℝ) < reserve q k := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  unfold reserve
  exact lt_add_of_pos_right _ (by positivity)

theorem target_step {q : ℚ} (hq : 0 < q) (k : ℕ) : target q k < target q (k+1) := by
  have h := windows hq k
  exact h.2.2.1.trans (h.2.2.2.1.trans (windows hq (k+1)).2.1)

/-- The two gluing estimates have different sources: local equivalence on the new
root gives the lower bound, while sector inheritance and the planar caps give the upper. -/
structure MarkedRule where
  Ref : ℕ → Type
  State : ℕ → Type
  domain : {k : ℕ} → State k → Set (Point k)
  actual : {k : ℕ} → State k → ℝ
  mark : {k : ℕ} → State k → Ref k
  high : {k : ℕ} → Ref k → ℝ
  profile : {k : ℕ} → Ref k → ℝ → ℝ
  profile_cont : ∀ {k} (r : Ref k), ContinuousOn (profile r) (Icc 0 1)
  profile_zero : ∀ {k} (r : Ref k), profile r 0 = 0
  profile_one : ∀ {k} (r : Ref k), profile r 1 = high r
  seed : Ref 0
  seed_pos : 0 < high seed
  raise : {k : ℕ} → Ref k → ℝ → Ref (k+1)
  raise_bound : ∀ {k} (r : Ref k) {ε : ℝ}, 0 < ε → high r - ε ≤ high (raise r ε)
  initial : ℝ → State 0
  initial_mark : ∀ {t}, t ∈ Icc 0 1 → mark (initial t) = seed
  initial_actual : ∀ {t}, t ∈ Icc 0 1 → actual (initial t) = profile seed t
  glue : {k : ℕ} → State k → Ref (k+1) → ℝ → State (k+1)
  glue_mark : ∀ {k} (s : State k) (r : Ref (k+1)) {t}, t ∈ Icc 0 1 →
    mark (glue s r t) = r
  glue_section : ∀ {k} (s : State k) (r : Ref (k+1)) {t}, t ∈ Icc 0 1 →
    Section (domain s) (domain (glue s r t))
  glue_lower : ∀ {k} (s : State k) (r : Ref (k+1)) {t}, t ∈ Icc 0 1 →
    profile r t ≤ actual (glue s r t)
  glue_upper : ∀ {k} (s : State k) (r : Ref (k+1)) {t}, t ∈ Icc 0 1 →
    actual (glue s r t) ≤ max (actual s) (max 0 (profile r t))

namespace MarkedRule

variable (R : MarkedRule)

theorem select {q : ℚ} (hq : 0 < q) {k} (r : R.Ref k) (hr : (q : ℝ) ≤ R.high r) :
    ∃ t ∈ Icc (0 : ℝ) 1, R.profile r t = (target q k : ℝ) := by
  have hw := windows hq k
  have ht : 0 < target q k := hw.1.trans hw.2.1
  have hu : target q k < q := hw.2.2.1.trans hw.2.2.2.2
  apply intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) (R.profile_cont r)
  rw [R.profile_zero, R.profile_one]
  exact ⟨by exact_mod_cast ht.le, le_trans (by exact_mod_cast hu.le) hr⟩

private def Good (q : ℚ) (k : ℕ) := {s : R.State k //
  R.actual s = (target q k : ℝ) ∧ reserve q k ≤ R.high (R.mark s)}

private theorem start {q : ℚ} (hq : 0 < q) (hseed : reserve q 0 ≤ R.high R.seed) :
    ∃ s : R.Good q 0, R.mark s.val = R.seed := by
  obtain ⟨t, ht, he⟩ := R.select hq R.seed ((reserve_above hq 0).le.trans hseed)
  have hm := R.initial_mark ht
  exact ⟨⟨R.initial t, (R.initial_actual ht).trans he, hm ▸ hseed⟩, hm⟩

private theorem step {q : ℚ} (hq : 0 < q) {k} (s : R.Good q k) :
    ∃ u : R.Good q (k+1),
      Section (R.domain s.val) (R.domain u.val) ∧
      R.mark u.val = R.raise (R.mark s.val) (loss q k) := by
  let r := R.raise (R.mark s.val) (loss q k)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hε : 0 < loss q k := by unfold loss; positivity
  have hr : reserve q (k+1) ≤ R.high r := by
    rw [← reserve_step]
    exact (sub_le_sub_right s.property.2 _).trans (R.raise_bound _ hε)
  obtain ⟨t, ht, he⟩ := R.select hq r ((reserve_above hq _).le.trans hr)
  have hm := R.glue_mark s.val r ht
  have hw := windows hq (k+1)
  have hpos : (0 : ℝ) ≤ target q (k+1) := by exact_mod_cast (hw.1.trans hw.2.1).le
  have hinc : (target q k : ℝ) ≤ target q (k+1) := by exact_mod_cast (target_step hq k).le
  have ha : R.actual (R.glue s.val r t) = (target q (k+1) : ℝ) := by
    apply le_antisymm
    · have h := R.glue_upper s.val r ht
      rwa [he, s.property.1, max_eq_right hpos, max_eq_right hinc] at h
    · rw [← he]
      exact R.glue_lower s.val r ht
  exact ⟨⟨R.glue s.val r t, ha, by rw [hm]; exact hr⟩, R.glue_section s.val r ht, hm⟩

/-- Classical choices first select an initial calibration, then a calibrated next
state from the current state. The single sequence witnesses both conclusions. -/
theorem marked_forward :
    ∃ (q : ℚ) (s : (k : ℕ) → R.State k), 0 < q ∧
      R.mark (s 0) = R.seed ∧ (∀ k, R.actual (s k) = (target q k : ℝ)) ∧
      (∀ k, reserve q k ≤ R.high (R.mark (s k))) ∧
      (∀ k, R.mark (s (k+1)) = R.raise (R.mark (s k)) (loss q k)) ∧
      (∀ k, Section (R.domain (s k)) (R.domain (s (k+1)))) ∧
      (∀ k, 0 < R.actual (s k)) ∧ StrictMono (fun k => R.actual (s k)) := by
  classical
  obtain ⟨q, hq', hsmall⟩ := exists_rat_btwn (show 0 < R.high R.seed / 2 by
    exact div_pos R.seed_pos (by norm_num))
  have hq : 0 < q := by exact_mod_cast hq'
  have hseed : reserve q 0 ≤ R.high R.seed := by
    simp only [reserve, pow_zero, div_one]
    linarith
  let s : (k : ℕ) → R.Good q k := Nat.rec (Classical.choose (R.start hq hseed))
    (fun _ prev => Classical.choose (R.step hq prev))
  have adj (k : ℕ) := Classical.choose_spec (R.step hq (s k))
  refine ⟨q, fun k => (s k).val, hq, Classical.choose_spec (R.start hq hseed),
    fun k => (s k).property.1, fun k => (s k).property.2, fun k => (adj k).2,
    fun k => (adj k).1, ?_, ?_⟩
  · intro k
    rw [(s k).property.1]
    exact_mod_cast ((windows hq k).1.trans (windows hq k).2.1)
  · apply strictMono_nat_of_lt_succ
    intro k
    change R.actual (s k).val < R.actual (s (k+1)).val
    rw [(s k).property.1, (s (k+1)).property.1]
    exact_mod_cast target_step hq k

end MarkedRule
end ABG5
