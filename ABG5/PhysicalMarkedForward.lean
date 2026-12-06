module

public import ABG5.PhysicalSectorStep

/-! Forward selection from families of actual outward domains. -/

open Harmonic MeasureTheory Set

@[expose] public section

namespace ABG5

noncomputable section

/-- A reference and its attenuations are actual outward domains and
interior poles. Continuity concerns their actual Wolff scores. -/
structure OutwardReference (k : ℕ) (vertical : Fin (k+3)) where
  domain : ℝ → Set (Space k)
  pole : ℝ → Space k
  geometry : ∀ t ∈ Icc (0:ℝ) 1, IsOpen (domain t) ∧ IsPreconnected (domain t) ∧
    gluingHalfSpace vertical ⊆ domain t ∧
    IsCompact (closure (domain t \ gluingHalfSpace vertical)) ∧ pole t ∈ gluingHalfSpace vertical
  continuous_score : ContinuousOn (fun t ↦ wolff (domain t) (pole t)) (Icc 0 1)
  score_zero : wolff (domain 0) (pole 0) = 0

namespace OutwardReference

variable {k : ℕ} {vertical : Fin (k+3)}

def score (r : OutwardReference k vertical) (t : ℝ) : ℝ :=
  wolff (r.domain t) (r.pole t)

theorem exists_at_score (r : OutwardReference k vertical)
    {a : ℝ} (ha : 0 ≤ a) (h : a ≤ r.score 1) :
    ∃ t ∈ Icc (0:ℝ) 1, r.score t = a := by
  apply intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) r.continuous_score
  exact ⟨r.score_zero.symm ▸ ha, h⟩

end OutwardReference

universe u

/-- The data supplied by the reference-lifting analysis. The protected
gluing geometry of realized states is constructed separately. -/
structure MarkedPhysicalRule where
  vertical : (k : ℕ) → Fin (k+3)
  vertical_succ : ∀ k, vertical (k+1) = (vertical k).castSucc
  Ref : ℕ → Type u
  family : {k : ℕ} → Ref k → OutwardReference k (vertical k)
  seed : Ref 0
  seed_pos : 0 < (family seed).score 1
  raise : {k : ℕ} → Ref k → ℝ → Ref (k+1)
  raise_bound : ∀ {k : ℕ} (r : Ref k) {ε : ℝ}, 0 < ε →
    (family r).score 1 - ε ≤ (family (raise r ε)).score 1

namespace MarkedPhysicalRule

variable (R : MarkedPhysicalRule)

private structure Calibrated (q : ℚ) (k : ℕ) where
  mark : R.Ref k
  amplitude : ℝ
  amplitude_mem : amplitude ∈ Icc (0:ℝ) 1
  selected_score : (R.family mark).score amplitude = (target q k : ℝ)
  state : OutwardBoxState k
  state_vertical : state.vertical = R.vertical k
  state_score : state.score = (R.family mark).score amplitude
  reserve_le : reserve q k ≤ (R.family mark).score 1

private theorem exists_calibration {q : ℚ} (hq : 0 < q) {k : ℕ}
    (r : R.Ref k) (hr : reserve q k ≤ (R.family r).score 1) :
    ∃ t ∈ Icc (0:ℝ) 1, (R.family r).score t = (target q k : ℝ) := by
  have hw := windows hq k
  have hTarget : (0:ℝ) < target q k := by exact_mod_cast hw.1.trans hw.2.1
  have hqtop : (target q k : ℝ) < q := by
    exact_mod_cast hw.2.2.1.trans hw.2.2.2.2
  exact (R.family r).exists_at_score hTarget.le
    (hqtop.le.trans ((reserve_above hq k).le.trans hr))

private theorem exists_start {q : ℚ} (hq : 0 < q)
    (hSeed : reserve q 0 ≤ (R.family R.seed).score 1) :
    ∃ s : R.Calibrated q 0, s.mark = R.seed := by
  obtain ⟨t, ht, htScore⟩ := R.exists_calibration hq R.seed hSeed
  obtain ⟨ho, hc, hh, hK, hp⟩ := (R.family R.seed).geometry t ht
  have hTarget : (0:ℝ) < target q 0 := by
    have hw := windows hq 0
    exact_mod_cast hw.1.trans hw.2.1
  have hPos : 0 < (R.family R.seed).score t := htScore.symm ▸ hTarget
  obtain ⟨state, hv, _, _, hScore⟩ :=
    OutwardBoxState.exists_initial_state (R.vertical 0) ho hc hh hK hp hPos
  exact ⟨⟨R.seed, t, ht, htScore, state, hv, hScore, hSeed⟩, rfl⟩

private theorem exists_next {q : ℚ} (hq : 0 < q) {k : ℕ} (s : R.Calibrated q k) :
    ∃ t : R.Calibrated q (k+1), t.mark = R.raise s.mark (loss q k) ∧
      t.state.pole = euclideanZero s.state.pole ∧
      euclideanZero ⁻¹' t.state.domain = s.state.domain := by
  let r := R.raise s.mark (loss q k)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hε : 0 < loss q k := by unfold loss; positivity
  have hr : reserve q (k+1) ≤ (R.family r).score 1 := by
    rw [← reserve_step]
    exact (sub_le_sub_right s.reserve_le _).trans (R.raise_bound s.mark hε)
  obtain ⟨a, ha, haScore⟩ := R.exists_calibration hq r hr
  obtain ⟨ho, hc, hh, hK, hp⟩ := (R.family r).geometry a ha
  have hVertical : s.state.vertical.castSucc = R.vertical (k+1) := by
    rw [s.state_vertical, R.vertical_succ]
  have hOrder : s.state.score ≤ (R.family r).score a := by
    rw [s.state_score, s.selected_score, haScore]
    exact_mod_cast (target_step hq k).le
  let A := (R.family r).domain a
  let p := (R.family r).pole a
  have hCore : gluingHalfSpace s.state.vertical.castSucc ⊆ A :=
    Eq.mpr (congrArg (fun v ↦ gluingHalfSpace v ⊆ A) hVertical) hh
  have hCompact : IsCompact (closure (A \ gluingHalfSpace s.state.vertical.castSucc)) :=
    Eq.mpr (congrArg (fun v ↦ IsCompact (closure (A \ gluingHalfSpace v))) hVertical) hK
  have hPoleCore : p ∈ gluingHalfSpace s.state.vertical.castSucc :=
    Eq.mpr (congrArg (fun v ↦ p ∈ gluingHalfSpace v) hVertical) hp
  obtain ⟨state, hv, _, hPole, hSection, hScore⟩ :=
    s.state.exists_step ho hc (hCore hPoleCore) hCore hCompact hOrder
  exact ⟨⟨r, a, ha, haScore, state, hv.trans hVertical, hScore, hr⟩,
    rfl, hPole, hSection⟩

/-- The reference is raised from the preceding reference by the prescribed
loss. The next bounded output comes from the same state's actual protected
sector and the selected attenuation. -/
theorem marked_physical_forward :
    ∃ (q : ℚ) (r : (k : ℕ) → R.Ref k) (a : ℕ → ℝ) (s : (k : ℕ) → OutwardBoxState k),
      0 < q ∧ r 0 = R.seed ∧
      (∀ k, a k ∈ Icc (0:ℝ) 1 ∧ (s k).score = (R.family (r k)).score (a k)) ∧
      (∀ k, (s k).score = (target q k : ℝ)) ∧
      (∀ k, reserve q k ≤ (R.family (r k)).score 1) ∧
      (∀ k, r (k+1) = R.raise (r k) (loss q k)) ∧
      (∀ k, (s (k+1)).pole = euclideanZero (s k).pole) ∧
      (∀ k, euclideanZero ⁻¹' (s (k+1)).domain = (s k).domain) ∧
      (∀ k, 0 < (s k).score) ∧ StrictMono (fun k ↦ (s k).score) := by
  classical
  obtain ⟨q, hq', hsmall⟩ := exists_rat_btwn (half_pos R.seed_pos)
  have hq : 0 < q := by exact_mod_cast hq'
  have hReserve : reserve q 0 ≤ (R.family R.seed).score 1 := by
    simp only [reserve, pow_zero, div_one]
    linarith
  let seq : (k : ℕ) → R.Calibrated q k :=
    Nat.rec (Classical.choose (R.exists_start hq hReserve))
      (fun _ s ↦ Classical.choose (R.exists_next hq s))
  have hStep (k : ℕ) := Classical.choose_spec (R.exists_next hq (seq k))
  refine ⟨q, fun k ↦ (seq k).mark, fun k ↦ (seq k).amplitude, fun k ↦ (seq k).state,
    hq, Classical.choose_spec (R.exists_start hq hReserve),
    fun k ↦ ⟨(seq k).amplitude_mem, (seq k).state_score⟩,
    fun k ↦ (seq k).state_score.trans (seq k).selected_score,
    fun k ↦ (seq k).reserve_le, fun k ↦ (hStep k).1,
    fun k ↦ (hStep k).2.1, fun k ↦ (hStep k).2.2,
    fun k ↦ (seq k).state.positive_score, ?_⟩
  apply strictMono_nat_of_lt_succ
  intro k
  rw [(seq k).state_score, (seq (k+1)).state_score, (seq k).selected_score, (seq (k+1)).selected_score]
  exact_mod_cast target_step hq k

include R in
/-- Ordinary finite-pole exit laws on the bounded domains of the same
marked sequence give the exact sections and all strict inequalities. -/
theorem brownian_physical_forward :
    ∃ (D : (k : ℕ) → Set (Space k)) (p : (k : ℕ) → Space k),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, euclideanZero ⁻¹' D (k+1) = D k) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (D k) (p k)) ∧
        harmonicMeasure (D k) (p k) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < wolff (D k) (p k)) ∧ StrictMono (fun k ↦ wolff (D k) (p k)) := by
  obtain ⟨_, _, _, s, _, _, _, _, _, _, _, hSection, hPos, hStrict⟩ := R.marked_physical_forward
  refine ⟨fun k ↦ (s k).domain, fun k ↦ (s k).pole, ?_, hSection, ?_, hPos, hStrict⟩
  · intro k
    obtain ⟨ho,hc,hb⟩ := (s k).open_connected_bounded
    exact ⟨ho, hc, hb, (s k).pole_domain⟩
  · intro k
    obtain ⟨ho,_,hb⟩ := (s k).open_connected_bounded
    exact ⟨harmonicMeasure_isProbabilityMeasure (by omega) _ ho hb,
      harmonicMeasure_frontier_compl ho (s k).pole_domain⟩

end MarkedPhysicalRule

end

end ABG5
