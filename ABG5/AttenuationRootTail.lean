module

public import ABG5.CentralPrototypeTail

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

def attenuationFlatSmallSupports (x A a : ℝ) (minLevel : ℕ) (u : ℝ) :
    Set (Ambient ((n+1)+1)) :=
  ⋃ m : InitialFrameLabel (n+1), frameWhitneySmallSupports (initialFrameBox x m.val) A a minLevel u

def attenuationRootSmallSupports {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype (n+1) Sites Edges L)
    (x A a : ℝ) (minLevel : ℕ) (u : ℝ) : Set (Ambient ((n+1)+1)) :=
  attenuationFlatSmallSupports x A a minLevel u ∪ centralPrototypeSmallSupports P x u

@[simp] theorem attenuationFlatSmallSupports_one (A a : ℝ) (hA : 0 < A) (minLevel : ℕ) (u : ℝ) :
    attenuationFlatSmallSupports (n := n) 1 A a minLevel u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  have hb := initialFrameBox_width_nonneg (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc 0 1) m.val
  have hIn := frameWhitneySmallSupports_subset_frameCylinder hb hA minLevel hm
  have hEmpty := initialFrameBox_flat_one m
  change (dropLast z).ofLp ∈ frameInterior (initialFrameBox 1 m.val) at hIn
  rw [hEmpty] at hIn
  exact hIn

theorem attenuationRootSmallSupports_zero {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype (n+1) Sites Edges L) (A a : ℝ) (minLevel : ℕ) (u : ℝ) :
    attenuationRootSmallSupports P 0 A a minLevel u = attenuationFlatSmallSupports 0 A a minLevel u := by
  simp [attenuationRootSmallSupports]

theorem attenuationRootSmallSupports_one {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype (n+1) Sites Edges L) (A a : ℝ) (hA : 0 < A) (minLevel : ℕ) (u : ℝ) :
    attenuationRootSmallSupports P 1 A a minLevel u = centralPrototypeSmallSupports P 1 u := by
  simp [attenuationRootSmallSupports, attenuationFlatSmallSupports_one A a hA]

private theorem attenuationPiece_mass_le
    {mass box site : ℝ≥0∞} {A B C α β δ s u : ℝ}
    (hC : 1 ≤ C) (hAC : A ≤ C) (hBC : B ≤ C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδα : δ ≤ α/2) (hδβ : δ ≤ β/2)
    (hs : 0 ≤ s) (hu : 0 < u) (hSub : site ≤ box) (hRoot : box ≤ mass)
    (hBox : box ≤ ENNReal.ofReal (A*s^α)*mass)
    (hTail : 0 < s → site ≤ ENNReal.ofReal (B*(u/s)^β)*box) :
    site ≤ ENNReal.ofReal (C*u^δ)*mass := by
  by_cases h₁ : u ≤ 1
  · let t := Real.sqrt u
    have ht : 0 < t := Real.sqrt_pos.mpr hu
    have hSqrt (e : ℝ) : t^e = u^((1/2)*e) := by
      dsimp [t]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    by_cases hSmall : s ≤ t
    · have hPow : s^α ≤ u^δ := by
        refine (Real.rpow_le_rpow hs hSmall hα).trans ?_
        rw [hSqrt]
        exact Real.rpow_le_rpow_of_exponent_ge hu h₁ (by linarith)
      exact (hSub.trans hBox).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul hAC hPow (Real.rpow_nonneg hs _) (by linarith))) _)
    · have hBig : t < s := lt_of_not_ge hSmall
      have hDiv : u/s ≤ t := by
        apply (div_le_iff₀ (ht.trans hBig)).mpr
        have ht2 : t*t = u := by dsimp [t]; nlinarith [Real.sq_sqrt hu.le]
        rw [← ht2]
        exact mul_le_mul_of_nonneg_left hBig.le ht.le
      have hPow : (u/s)^β ≤ u^δ := by
        refine (Real.rpow_le_rpow (div_nonneg hu.le hs) hDiv hβ).trans ?_
        rw [hSqrt]
        exact Real.rpow_le_rpow_of_exponent_ge hu h₁ (by linarith)
      exact (hTail (ht.trans hBig)).trans ((mul_le_mul_right hRoot _).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul hBC hPow (Real.rpow_nonneg (div_nonneg hu.le hs) _) (by linarith))) _))
  · have hBig : 1 ≤ u := (le_of_not_ge h₁)
    have hCoeff : 1 ≤ C*u^δ := by
      have hPow := Real.one_le_rpow hBig hδ
      nlinarith
    apply (hSub.trans hRoot).trans
    simpa only [ENNReal.ofReal_one, one_mul] using
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) mass

/-- Root-normalized actual entrance flux of all physical sites with side
at most u, uniformly over the closed attenuation interval. The flat
regions use the placed reset sources on their recursive calls, and the
central series uses the fixed marked affine geometry of its prototype. -/
theorem uniform_attenuation_root_planar_tail {K M τ η A a L : ℝ}
    {Sites Edges : Type*} [Fintype Edges] (P : FixedTerminalPrototype (n+1) Sites Edges L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hA : 0 < A) (ha : 0 < a) (hL : 0 < L) (minLevel : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {F D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (_hRoot : FrameHeightEnvelope D η (initialRootBox (n+1)))
        {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1)
        (_hCentral : FrameHeightEnvelope D η (initialCenterBox x (n+1)))
        (_hSources : ∀ m : InitialFrameLabel (n+1), ∀ w : FrameWord (Fin (n+1)),
          0 < pitch (frameBoxAt (initialFrameBox x m.val) w) →
          FrameThinResetSources F D η (frameBoxAt (initialFrameBox x m.val) w))
        {u : ℝ} (_hu : 0 < u),
        normalizeOn (planarEntranceMeasure hD) (frameCylinder (initialRootBox (n+1)))
          (attenuationRootSmallSupports P x A a minLevel u) ≤ ENNReal.ofReal (C*u^δ) := by
  classical
  obtain ⟨S, α, hS, hα, hStrip⟩ :=
    uniform_initialFrameBox_planar_flux (n := n) hK hM hτ hτK hη
  obtain ⟨W, β, hW, hβ, hWhitney⟩ :=
    uniform_actual_frame_whitney_tail_all_scales (n := n) hK hM hτ hτK hη hA ha minLevel
  obtain ⟨B, γ, hB, hγ, hPrototype⟩ := uniform_centralPrototype_planar_tail P hK hM hτ hτK hη hL
  let δ := min (α/2) (min (β/2) (γ/2))
  have hδ : 0 < δ := lt_min (half_pos hα) (lt_min (half_pos hβ) (half_pos hγ))
  let C₀ := 1+S+W+B
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; linarith
  let count : ℝ := Fintype.card (InitialFrameLabel (n+1))
  let C := (count+1)*C₀
  have hC : 0 < C := mul_pos (by dsimp [count]; positivity) (by linarith)
  have hS₀ : S ≤ C₀ := by dsimp [C₀]; linarith
  have hW₀ : W ≤ C₀ := by dsimp [C₀]; linarith
  have hB₀ : B ≤ C₀ := by dsimp [C₀]; linarith
  have hδα : δ ≤ α/2 := min_le_left _ _
  have hδβ : δ ≤ β/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδγ : δ ≤ γ/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro F D hD shape hRoot x hx hCentral hSources u hu
  let μ := planarEntranceMeasure hD
  let root := frameCylinder (initialRootBox (n+1))
  let central := frameCylinder (initialCenterBox x (n+1))
  let flatPiece (m : InitialFrameLabel (n+1)) := frameWhitneySmallSupports (initialFrameBox x m.val) A a minLevel u
  have hLocal (m : InitialFrameLabel (n+1)) : μ (flatPiece m) ≤ ENNReal.ofReal (C₀*u^δ)*μ root := by
    let b := initialFrameBox x m.val
    have hb := initialFrameBox_width_nonneg hx m.val
    have hp : 0 ≤ pitch b := Finset.le_inf' _ _ fun i _ => hb i
    have hFamily (w : FrameWord (Fin (n+1))) (hw : 0 < pitch (frameBoxAt b w)) :=
      frameHeightEnvelope_of_placed_thin_reset_charts hD shape.upper hη _ hw (hSources m w hw)
    have hBox : FrameHeightEnvelope D η b := by
      intro z hz
      have hPitch := initialFrameBox_positive_of_interior hz.2
      exact hFamily [] hPitch z hz
    apply attenuationPiece_mass_le hC₀ hS₀ hW₀ hα.le hβ.le hδ.le hδα hδβ hp hu
      (measure_mono (frameWhitneySmallSupports_subset_frameCylinder hb hA minLevel))
      (measure_mono (initialFrameCylinder_subset_root hx m.val))
      (hStrip hD shape hRoot hx m.val hBox)
    intro hPitch
    exact hWhitney hD shape b hPitch (initialFrameBox_two_widths x m.val) hFamily hu
  have hCenterTail : μ (centralPrototypeSmallSupports P x u) ≤ ENNReal.ofReal (C₀*u^δ)*μ root := by
    have hIncl : central ⊆ root := by
      rw [show central = frameCylinder (initialFrameBox x initialCenterMask) by rw [initialFrameBox_center]]
      exact initialFrameCylinder_subset_root hx initialCenterMask
    have hCentralMass : μ central ≤ ENNReal.ofReal (S*x^α)*μ root := by
      have h := hStrip hD shape hRoot hx initialCenterMask
      rw [initialFrameBox_center, initialCenterBox_pitch] at h
      exact h hCentral
    exact attenuationPiece_mass_le hC₀ hS₀ hB₀ hα.le hγ.le hδ.le hδα hδγ hx.1 hu
      (measure_mono (centralPrototypeSmallSupports_subset P x u)) (measure_mono hIncl)
      hCentralMass (fun hxPos => hPrototype hD shape hxPos hu hCentral)
  have hTotal : μ (attenuationRootSmallSupports P x A a minLevel u) ≤
      ENNReal.ofReal (C*u^δ)*μ root := by
    unfold attenuationRootSmallSupports attenuationFlatSmallSupports
    calc
      _ ≤ μ (⋃ m, flatPiece m) + μ (centralPrototypeSmallSupports P x u) := measure_union_le _ _
      _ ≤ (∑' m, μ (flatPiece m)) + μ (centralPrototypeSmallSupports P x u) :=
        add_le_add_left (measure_iUnion_le flatPiece) _
      _ ≤ (∑' _ : InitialFrameLabel (n+1), ENNReal.ofReal (C₀*u^δ)*μ root) +
          ENNReal.ofReal (C₀*u^δ)*μ root := add_le_add (tsum_le_tsum hLocal) hCenterTail
      _ = _ := by
        have hCount : (Fintype.card (InitialFrameLabel (n+1)) : ℝ≥0∞)+1 =
            ENNReal.ofReal (count+1) := by
          dsimp only [count]
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← add_one_mul,
          ← mul_assoc, hCount, ← ENNReal.ofReal_mul (by positivity : 0 ≤ count+1)]
        congr 2
        dsimp [C, count]
        ring
  obtain ⟨hPos, hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK hD shape
  change 0 < μ root at hPos
  change μ root < ∞ at hFin
  change normalizeOn μ root _ ≤ _
  rw [normalizeOn, smul_apply, smul_eq_mul]
  have hRestr := Measure.restrict_le_self (s := root) (μ := μ)
    (attenuationRootSmallSupports P x A a minLevel u)
  refine (mul_le_mul_right (hRestr.trans hTotal) _).trans_eq ?_
  rw [mul_left_comm, ENNReal.inv_mul_cancel hPos.ne' hFin.ne, mul_one]

end

end ABG5
