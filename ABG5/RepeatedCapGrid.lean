module

public import ABG5.CapArrays

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

/-- The normalized root laws of the repeated cap have vanishing small-list
mass on the G26 moving meshes. Frozen exterior balls and finite exits are
derived from the supported slice geometry and the reset displacement budget.
The test starts at a fixed multiple of the physical terminal size r.
The old-law concentration and the root seam conditions concern the actual
finite-pole harmonic measures. -/
theorem repeated_cap_root_lists_vanish {n : ℕ} {ι : Type*} {a C : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C)
    (F : ℕ → FrozenCapArray n ι a C)
    (D : ℕ → ℕ → Set (Ambient ((n+1)+1))) (U : ℕ → Set (Ambient ((n+1)+1)))
    (p : ℕ → Ambient ((n+1)+1)) (hp : ∀ j, p j ∈ (F j).domain)
    (hzero : ∀ j, D j 0 = (F j).domain) (hU : ∀ j, IsOpen (U j))
    (hsub : ∀ j, (F j).domain ⊆ U j) (hlim : ∀ j, U j ⊆ closure (⋃ i, D j i))
    (H q r s : ℕ → ℝ)
    (hH : ∀ j, 0 ≤ H j) (hq : ∀ j, 0 ≤ q j ∧ q j < 1)
    (hr : ∀ j, 0 < r j) (hscale : ∀ j, r j*(8 : ℝ)^j.sqrt ≤ s j)
    (hstep : ∀ j i y, y ∈ D j (i+1) → ∃ v ∈ closure (D j i), dist y v ≤ H j*q j^i)
    {M : ℝ} (hbudget : ∀ j, H j/(1-q j) ≤ M*r j)
    (B E : ℕ → Set (Ambient ((n+1)+1)))
    (hB : ∀ j, MeasurableSet (B j)) (hE : ∀ j, MeasurableSet (E j))
    (hfoot : ∀ j, U j \ (F j).domain ⊆ B j)
    (hclear : ∀ j x, x ∈ B j → x ∉ E j → closedBall x (s j) ⊆ B j)
    (k : ℕ → ℕ) (m δ : ℕ → ENNReal) (hm : Tendsto m atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hseam : ∀ j, harmonicMeasure (F j).domain (p j) (E j) ≤ δ j)
    (hold : ∀ j (T : Finset (Grid ((n+1)+1))), T.card ≤ k j * 3^((n+1)+1) →
      harmonicMeasure (F j).domain (p j) (B j ∩ cellEvent (s j) T) ≤ m j)
    {c : ℝ≥0} (hc : 0 < c) (hmass : ∀ j, (c : ENNReal) ≤
      harmonicMeasure (F j).domain (p j) (B j))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
      harmonicMeasure (U j) (p j) (B j ∩ cellEvent (s j) S) /
        harmonicMeasure (U j) (p j) (B j) < ε := by
  let b := min a (2/9)/(1+C)
  have hb : 0 < b := div_pos (lt_min ha (by norm_num)) (by positivity)
  let A := max 1 (2*M/b)
  have hA : 1 ≤ A := le_max_left _ _
  have hAr (j : ℕ) : 0 < A*r j := mul_pos (zero_lt_one.trans_le hA) (hr j)
  obtain ⟨L, hL, θ, _, hθ, htransfer⟩ := corkscrew_root_transfer_of_ae_finite
    (n := (n+1)+1) (by omega) (show 0 < b/2 by positivity)
  have hAL : 1 < A*L := hL.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hL).le hA)
  obtain ⟨N, hN, hNL⟩ := coarse_shell_count (A*L) hAL
  have htested : ∀ᶠ j in atTop, A*r j*L^(N j) ≤ s j := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
    have hpowA : A ≤ A^(N j) := by simpa using (pow_le_pow_right₀ hA hj)
    calc
      _ = r j*(A*L^(N j)) := by ring
      _ ≤ r j*((A*L)^(N j)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpowA (pow_nonneg (zero_lt_one.trans hL).le _))
          (hr j).le
      _ ≤ r j*(8 : ℝ)^j.sqrt := mul_le_mul_of_nonneg_left (hNL j) (hr j).le
      _ ≤ _ := hscale j
  have hbase (j : ℕ) : (D j 0).Nonempty := ⟨p j, (hzero j).symm ▸ hp j⟩
  have hfinite (j : ℕ) : FiniteExits (U j) := by
    apply finiteExits_of_generation_shadow (D j) (hbase j) (hH j) (hq j).1 (hq j).2
      (hstep j) (hlim j) (Fin.castSucc (Fin.last n)) (b := -(F j).radius)
    rw [hzero j]
    exact (F j).lower_coordinate
  have hholes (j : ℕ) (x : Ambient ((n+1)+1)) (hx : x ∈ frontier (F j).domain) :
      HoleScales (U j) x (b/2) (A*r j) L (N j) := by
    have hAb : 2*M ≤ A*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    have hsmall : H j/(1-q j) ≤ b*(A*r j)/2 :=
      (hbudget j).trans (by nlinarith [mul_le_mul_of_nonneg_right hAb (hr j).le])
    apply generation_hole_scales (D j) (hbase j) (hH j) (hq j).1 (hq j).2 (hstep j)
      (hlim j) hb.le (hAr j).le hL.le _ _ hsmall
    rw [hzero j]
    exact (F j).hole_scales ha.le ha₁ x hx (hAr j) hL.le (N j)
  have hcompare : ∀ᶠ j in atTop,
      (∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
        harmonicMeasure (U j) (p j) (B j ∩ cellEvent (s j) S) ≤ m j + δ j + θ^(N j)) ∧
      harmonicMeasure (F j).domain (p j) (B j) ≤
        harmonicMeasure (U j) (p j) (B j) + δ j + θ^(N j) := by
    filter_upwards [htested] with j hj
    exact htransfer (F j).domain (U j) (p j) (F j).isOpen_domain
      (hU j) (hsub j) (hp j) (hfinite j) (B j) (E j) (hB j) (hE j) (hfoot j)
      (A*r j) (s j) (N j) (k j) (hAr j) hj (fun x hx _ _ _ => hholes j x hx)
      (hclear j) (m j) (δ j) (hseam j) (hold j)
  have hpow : Tendsto (fun j => θ^(N j)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hN
  have herr : Tendsto (fun j => δ j + θ^(N j)) atTop (𝓝 0) := by
    simpa using hδ.add hpow
  have hbound : Tendsto (fun j => m j + (δ j + θ^(N j))) atTop (𝓝 0) := by
    simpa using hm.add herr
  apply normalized_lists_vanish_eventually
    (fun j S => harmonicMeasure (U j) (p j) (B j ∩ cellEvent (s j) S)) k
    (fun j => harmonicMeasure (F j).domain (p j) (B j))
    (fun j => harmonicMeasure (U j) (p j) (B j))
    (fun j => δ j + θ^(N j)) (fun j => m j + (δ j + θ^(N j))) hc hmass ?_ herr hbound ?_ hε
  · filter_upwards [hcompare] with j hj
    simpa only [add_assoc] using hj.2
  · filter_upwards [hcompare] with j hj S hS
    simpa only [add_assoc] using hj.1 S hS

end ABG5
