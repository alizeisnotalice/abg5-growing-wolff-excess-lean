module

public import ABG5.HighSeedFrozenConcentration
public import ABG5.NormalWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.MixedPhaseGeometry ABG4.PhysicalStage Harmonic Metric Set

noncomputable section

def collarCenter (c : ℝ) : Ambient 2 :=
  EuclideanSpace.single 0 (1/2-c/2)

def collarWitness (c : ℝ) : Set (Ambient 3) :=
  {x | NormalWitness.negativeTent (1/16) (c/16) (dropLast x - collarCenter c).ofLp <
    planarHeight x}

theorem collarWitness_upper {c : ℝ} (hc : 0 ≤ c) :
    upperHalfSpace 2 ⊆ collarWitness c := by
  intro x hx
  exact (NormalWitness.negativeTent_height_bounds (by norm_num) (by positivity) _).2.trans_lt hx

theorem collarWitness_floor {c : ℝ} (hc : 0 ≤ c) :
    ∀ x ∈ collarWitness c, -(c/256) ≤ planarHeight x := by
  intro x hx
  have ht := (NormalWitness.negativeTent_height_bounds
    (d := 2) (a := 1/16) (ρ := c/16) (by norm_num) (by positivity)
    (dropLast x - collarCenter c).ofLp).1
  have hh : NormalWitness.negativeTent (1/16) (c/16) (dropLast x - collarCenter c).ofLp <
      planarHeight x := hx
  linarith

theorem collar_mem_of_center_box {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) {y : Ambient 2}
    (h : ∀ k : Fin 2, |y k - collarCenter c k| < c/4) :
    y ∈ initialCollar c := by
  have h₀ := abs_lt.mp (h 0)
  have h₁ := abs_lt.mp (h 1)
  simp [collarCenter, EuclideanSpace.single] at h₀ h₁
  have hpos : 1/2-c < y 0 := by linarith [h₀.1]
  refine ⟨?_,mem_iUnion.mpr ⟨0,?_⟩⟩
  · intro k
    fin_cases k
    · change |y (0 : Fin 2)| < 1/2
      exact abs_lt.mpr ⟨by linarith,by linarith [h₀.2]⟩
    · change |y (1 : Fin 2)| < 1/2
      exact abs_lt.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  · exact hpos.trans_le (le_abs_self _)

theorem collarWitness_support_depth {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4)
    {x : Ambient 3} (hx : x ∈ collarWitness c \ upperHalfSpace 2) :
    dropLast x ∈ initialCollar c ∧
      -(infDist (dropLast x) (initialCollar c)ᶜ/8) ≤ planarHeight x := by
  have hh : NormalWitness.negativeTent (1/16) (c/16) (dropLast x - collarCenter c).ofLp <
      planarHeight x := hx.1
  have hz : planarHeight x ≤ 0 := le_of_not_gt hx.2
  have hnorm : ‖(dropLast x - collarCenter c).ofLp‖ < c/16 := by
    by_contra! h
    rw [NormalWitness.negativeTent, max_eq_right (sub_nonpos.mpr h), mul_zero] at hh
    exact (not_lt_of_ge hz) hh
  have hxcoord (k : Fin 2) : |dropLast x k - collarCenter c k| < c/16 :=
    (by simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (dropLast x - collarCenter c).ofLp k :
      |dropLast x k - collarCenter c k| ≤ ‖(dropLast x - collarCenter c).ofLp‖).trans_lt hnorm
  refine ⟨collar_mem_of_center_box hc hc₁ (fun k => (hxcoord k).trans (by linarith)),?_⟩
  have h0 : (0 : Ambient 2) ∉ initialCollar c := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h.2
    change 1/2-c < |(0 : Ambient 2) k| at hk
    simp only [PiLp.zero_apply, abs_zero] at hk
    linarith
  have hDist : c/16 ≤ infDist (dropLast x) (initialCollar c)ᶜ := by
    rw [le_infDist ⟨0,h0⟩]
    intro y hy
    by_contra! hd
    apply hy
    apply collar_mem_of_center_box hc hc₁
    intro k
    have hxy : |y k-dropLast x k| < c/16 := by
      have h := PiLp.dist_apply_le y (dropLast x) k
      rw [dist_comm] at hd
      simpa only [Real.dist_eq] using h.trans_lt hd
    have ht := abs_sub_le (y k) (dropLast x k) (collarCenter c k)
    linarith [hxcoord k]
  linarith [collarWitness_floor hc.le x hx.1]

theorem collarWitness_panel_prism {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) (c/16) 0 i)
      (NormalWitness.windowRadius (c/16))) :
    dropLast (x + planeEmbed (collarCenter c)) ∈ initialCollar c := by
  have h := NormalWitness.window_in_flat_collar (by positivity : 0 < c/16) (1/16) 0 i hx
  apply collar_mem_of_center_box hc hc₁
  intro k
  have hy : |NormalWitness.baseCoords x k| < 3*(c/16) :=
    ((pi_norm_lt_iff (by positivity : 0 < 3*(c/16))).mp h k)
  have hbase : dropLast (x + planeEmbed (collarCenter c)) k - collarCenter c k =
      NormalWitness.baseCoords x k := by
    change x.ofLp k.castSucc + (planeEmbed (collarCenter c)).ofLp k.castSucc -
      collarCenter c k = x.ofLp k.castSucc
    have hh : (planeEmbed (collarCenter c)).ofLp k.castSucc = collarCenter c k := by
      simp only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc]
    rw [hh]
    ring
  rw [hbase]
  linarith

theorem collarWitness_uniform (c : ℝ) : UniformPhaseModel (collarWitness c) 8 := by
  let b := collarCenter c
  let f (x : Ambient 2) := NormalWitness.negativeTent (1/16) (c/16) (x-b).ofLp
  have hEq (z : Ambient 3) : PhysicalStage.OctadicPlacement.unit.chart.symm z = z := by
    apply PhysicalStage.OctadicPlacement.unit.chart.injective
    rw [Homeomorph.apply_symm_apply, PhysicalStage.OctadicPlacement.unit_chart_apply]
  let A : LocalGraphChart (collarWitness c) 0 1 := {
    chart := PhysicalStage.OctadicPlacement.unit
    height := f
    slope := by
      intro x y
      let X := (x-b).ofLp
      let Y := (y-b).ofLp
      have hXY : dist X Y ≤ dist x y := by
        have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)).dist_le_mul (x-b) (y-b)
        simpa [X,Y,dist_sub_right] using h
      have hn : |‖X‖ - ‖Y‖| ≤ dist x y :=
        (show |‖X‖ - ‖Y‖| ≤ dist X Y by
          simpa only [dist_eq_norm] using abs_norm_sub_norm_le X Y).trans hXY
      have hm := (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul (c/16-‖X‖) (c/16-‖Y‖)
      simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq] at hm
      rw [show c/16-‖X‖-(c/16-‖Y‖) = -(‖X‖-‖Y‖) by ring, abs_neg] at hm
      have hSlope := mul_le_mul_of_nonneg_left (hm.trans hn) (by norm_num : 0 ≤ (1:ℝ)/16)
      change |-(1/16:ℝ)*max (c/16-‖X‖) 0 - (-(1/16:ℝ))*max (c/16-‖Y‖) 0| ≤ _
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/16)]
      exact hSlope.trans (mul_le_mul_of_nonneg_right (by norm_num [Certificate.slope]) dist_nonneg)
    fluid := by
      intro z _
      rw [hEq]
      rfl
  }
  have hModel : signedModel A 1 = collarWitness c := by
    ext z
    change 0 < 1 * (octadicScale 0 * ((PhysicalStage.OctadicPlacement.unit.chart.symm z).ofLp 2 -
      f (dropLast (PhysicalStage.OctadicPlacement.unit.chart.symm z)))) ↔ f (dropLast z) < planarHeight z
    rw [hEq, one_mul, mul_pos_iff_of_pos_left (octadicScale_pos _), sub_pos]
    rfl
  exact hModel ▸ A.uniformEpigraph

theorem collarWitness_translate_mem_iff (c : ℝ) (x : Ambient 3) :
    x + planeEmbed (collarCenter c) ∈ collarWitness c ↔
      x ∈ NormalWitness.fluid (1/16) (c/16) := by
  have hBase : (dropLast (x + planeEmbed (collarCenter c)) - collarCenter c).ofLp =
      NormalWitness.baseCoords x := by
    funext k
    change x.ofLp k.castSucc + (planeEmbed (collarCenter c)).ofLp k.castSucc -
      collarCenter c k = x.ofLp k.castSucc
    simp only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc, add_sub_cancel_right]
  have hHeight : planarHeight (x + planeEmbed (collarCenter c)) = x.ofLp (Fin.last 2) := by
    simp only [planarHeight, WithLp.ofLp_add, Pi.add_apply, planeEmbed,
      Fin.snoc_last, add_zero]
  change NormalWitness.negativeTent (1/16) (c/16)
    (dropLast (x + planeEmbed (collarCenter c)) - collarCenter c).ofLp <
      planarHeight (x + planeEmbed (collarCenter c)) ↔ _
  rw [hBase, hHeight]
  rfl

/-- Every translated normal-witness window sees exactly its prescribed
affine plane in the literal frozen array. -/
theorem initialArray_collarWitness_panel {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) (c/16) 0 i)
      (NormalWitness.windowRadius (c/16))) :
    x + planeEmbed (collarCenter c) ∈ initialArray B hl (collarWitness c) σ flip m ↔
      0 < NormalWitness.panelLinear (1/16) i
        (x - NormalWitness.panelCenter (1/16) (c/16) 0 i) := by
  have hPrism := collarWitness_panel_prism hc hc₁ i hx
  have hAff := NormalWitness.fluid_iff_panel (by positivity : 0 < c/16) (1/16) 0 i
    (ball_subset_ball (by
      unfold NormalWitness.windowRadius NormalWitness.affineRadius
      linarith) hx)
  rw [← hAff, ← collarWitness_translate_mem_iff]
  constructor
  · rintro (hw | hcuts)
    · exact hw
    · by_contra hn
      obtain ⟨j,hj⟩ := mem_iUnion.mp hcuts
      have hNotUpper := fun h => hn (collarWitness_upper hc.le h)
      have hFoot := (initialCut_support_and_depth B hl j (σ j) (flip j) m ⟨hj,hNotUpper⟩).1
      exact Set.disjoint_left.mp (initialCollar_disjoint hl j) hPrism hFoot
  · exact Or.inl

theorem exists_initialArray_collarWitness_phase {t : Ambient 2 → ℝ}
    (B : PhysicalMixedLayout.GeneratorBounds t) :
    ∃ K ≥ (8:ℝ), ∀ {l c : ℝ} (hl : 0 < l), 0 < c → c ≤ 1/4 →
      ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool),
      ∀ m, OutwardPhaseModels 2 (80*K^2) ((80*K^2+3)*(32*(80*K^2))) 0
        (initialArray B hl (collarWitness c) σ flip m) := by
  obtain ⟨K,hK,hGeometry⟩ := exists_sweepPredecessorGeometry B
  let K' := max 8 K
  have h₈ : 8 ≤ K' := le_max_left _ _
  have hK' : K ≤ K' := le_max_right _ _
  have hGeom : SweepPredecessorGeometry (motion B) () K' (1/10) :=
    ⟨hGeometry.upper_base, hGeometry.depth,
      fun m => (hGeometry.uniform_cutoff m).mono_constant (by linarith) hK'⟩
  refine ⟨K',h₈,?_⟩
  intro l c hl hc hc₁ σ flip m
  have hLow : 0 ≤ 1/(16*(80*K'^2)^2) := by positivity
  exact initialArray_outwardPhaseModels B hl (by linarith : 3 ≤ K') le_rfl le_rfl hLow hGeom
    (H := max (l/10) (c/256)) (le_max_left _ _)
    (collarWitness_upper hc.le) (fun _ hx => (collarWitness_support_depth hc hc₁ hx).1)
    (fun _ hx => (collarWitness_support_depth hc hc₁ hx).2)
    (fun x hx => (neg_le_neg (le_max_right _ _)).trans (collarWitness_floor hc.le x hx))
    ((collarWitness_uniform c).mono_constant (by norm_num) h₈) σ flip m

end
end ABG5.HighSeedReference
