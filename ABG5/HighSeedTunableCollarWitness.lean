module

public import ABG5.HighSeedCollarWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4 ABG4.MixedPhaseGeometry ABG4.PhysicalStage Harmonic Metric Set

noncomputable section

/-- The old collar center is fixed by its collar width. The radius of
the same signed tent can be chosen independently. -/
def tunableCollarWitness (c r : ℝ) : Set (Ambient 3) :=
  {x | NormalWitness.negativeTent (1/16) r (dropLast x - collarCenter c).ofLp <
    planarHeight x}

theorem tunableCollarWitness_specialize (c : ℝ) :
    tunableCollarWitness c (c/16) = collarWitness c := rfl

theorem tunableCollarWitness_upper (c r : ℝ) (hr : 0 ≤ r) :
    upperHalfSpace 2 ⊆ tunableCollarWitness c r := by
  intro x hx
  exact (NormalWitness.negativeTent_height_bounds (by norm_num) hr _).2.trans_lt hx

theorem tunableCollarWitness_floor {c r : ℝ} (hr : 0 ≤ r) {x : Ambient 3}
    (hx : x ∈ tunableCollarWitness c r) : -(r/16) < planarHeight x := by
  have h := (NormalWitness.negativeTent_height_bounds
    (d := 2) (a := 1/16) (ρ := r) (by norm_num) hr (dropLast x - collarCenter c).ofLp).1
  have ht : NormalWitness.negativeTent (1/16) r (dropLast x - collarCenter c).ofLp <
      planarHeight x := hx
  linarith

private theorem tunableCollarWitness_baseBox {c r : ℝ} {x : Ambient 3}
    (hx : x ∈ tunableCollarWitness c r \ upperHalfSpace 2) :
    ∀ k : Fin 2, |dropLast x k - collarCenter c k| < r := by
  have ht : NormalWitness.negativeTent (1/16) r (dropLast x - collarCenter c).ofLp <
      planarHeight x := hx.1
  have hheight : planarHeight x ≤ 0 := le_of_not_gt hx.2
  have hNorm : ‖(dropLast x - collarCenter c).ofLp‖ < r := by
    by_contra! h
    rw [NormalWitness.negativeTent, max_eq_right (sub_nonpos.mpr h), mul_zero] at ht
    exact hheight.not_gt ht
  intro k
  exact (by simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (dropLast x - collarCenter c).ofLp k :
    |dropLast x k - collarCenter c k| ≤ ‖(dropLast x - collarCenter c).ofLp‖).trans_lt hNorm

/-- The positive-radius support is strictly inside the collar. In
particular the old G26 joining estimate holds with the same constant. -/
theorem tunableCollarWitness_support_and_depth {c r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    {x : Ambient 3} (hx : x ∈ tunableCollarWitness c r \ upperHalfSpace 2) :
    dropLast x ∈ initialCollar c ∧
      c/8 ≤ infDist (dropLast x) (initialCollar c)ᶜ ∧
      -(infDist (dropLast x) (initialCollar c)ᶜ/8) ≤ planarHeight x := by
  have hxcoord := tunableCollarWitness_baseBox hx
  have h0 : (0 : Ambient 2) ∉ initialCollar c := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h.2
    change 1/2-c < |(0 : Ambient 2) k| at hk
    simp only [PiLp.zero_apply, abs_zero] at hk
    linarith
  have hDist : c/8 ≤ infDist (dropLast x) (initialCollar c)ᶜ := by
    rw [le_infDist ⟨0,h0⟩]
    intro y hy
    by_contra! hd
    apply hy
    apply collar_mem_of_center_box hc hc₁
    intro k
    have hxy : |y k-dropLast x k| < c/8 := by
      have h := PiLp.dist_apply_le y (dropLast x) k
      rw [dist_comm] at hd
      simpa only [Real.dist_eq] using h.trans_lt hd
    linarith [abs_sub_le (y k) (dropLast x k) (collarCenter c k), hxcoord k]
  exact ⟨collar_mem_of_center_box hc hc₁ (fun k => (hxcoord k).trans_le (by linarith)),
    hDist, by linarith [tunableCollarWitness_floor hr.le hx.1]⟩

private theorem collar_root_compl_nonempty : (sweepUnitBase 2)ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 fun _ : Fin 2 => (1:ℝ), ?_⟩
  intro h
  have h0 := h (0 : Fin 2)
  change |(1:ℝ)| < 1/2 at h0
  norm_num at h0

/-- The witness itself fits any positive relative root slope as soon as
its independently chosen radius is at most twice that slope times the
collar width. -/
theorem tunableCollarWitness_thin_root {c r η : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hη : 0 ≤ η) (hFit : r ≤ 2*η*c) :
    tunableCollarWitness c r \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η := by
  intro x hx
  have hS := tunableCollarWitness_support_and_depth hc hc₁ hr hrc hx
  have hClear : c/8 ≤ resetWall (sweepUnitBase 2) x :=
    hS.2.1.trans (infDist_le_infDist_of_subset (compl_subset_compl.mpr inter_subset_left)
      collar_root_compl_nonempty)
  have hHt : planarHeight x ≤ 0 := le_of_not_gt hx.2
  change |planarHeight x| < η * resetWall (sweepUnitBase 2) x
  rw [abs_of_nonpos hHt]
  calc
    -planarHeight x < r/16 := by linarith [tunableCollarWitness_floor hr.le hx.1]
    _ ≤ η*(c/8) := by linarith
    _ ≤ η*resetWall (sweepUnitBase 2) x := mul_le_mul_of_nonneg_left hClear hη

/-- A positive radius is available for every collar width and target
slope, with the same witnesses and constants above. -/
theorem exists_tunableCollarWitness_thin_root {c η : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1/4) (hη : 0 < η) :
    ∃ r, 0 < r ∧ r ≤ c/16 ∧ r ≤ 2*η*c ∧
      tunableCollarWitness c r \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η := by
  let r := min (c/16) (2*η*c)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  exact ⟨r,hr,min_le_left _ _,min_le_right _ _,
    tunableCollarWitness_thin_root hc hc₁ hr (min_le_left _ _) hη.le (min_le_right _ _)⟩

theorem tunableCollarWitness_panel_prism {c r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16)
    (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i)
      (NormalWitness.windowRadius r)) :
    dropLast (x + planeEmbed (collarCenter c)) ∈ initialCollar c := by
  have h := NormalWitness.window_in_flat_collar hr (1/16) 0 i hx
  apply collar_mem_of_center_box hc hc₁
  intro k
  have hy : |NormalWitness.baseCoords x k| < 3*r :=
    ((pi_norm_lt_iff (by positivity : 0 < 3*r)).mp h k)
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

theorem tunableCollarWitness_translate_mem_iff (c r : ℝ) (x : Ambient 3) :
    x + planeEmbed (collarCenter c) ∈ tunableCollarWitness c r ↔
      x ∈ NormalWitness.fluid (1/16) r := by
  have hBase : (dropLast (x + planeEmbed (collarCenter c)) - collarCenter c).ofLp =
      NormalWitness.baseCoords x := by
    funext k
    change x.ofLp k.castSucc + (planeEmbed (collarCenter c)).ofLp k.castSucc -
      collarCenter c k = x.ofLp k.castSucc
    simp only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc, add_sub_cancel_right]
  have hHeight : planarHeight (x + planeEmbed (collarCenter c)) = x.ofLp (Fin.last 2) := by
    simp only [planarHeight, WithLp.ofLp_add, Pi.add_apply, planeEmbed,
      Fin.snoc_last, add_zero]
  change NormalWitness.negativeTent (1/16) r
    (dropLast (x + planeEmbed (collarCenter c)) - collarCenter c).ofLp <
      planarHeight (x + planeEmbed (collarCenter c)) ↔ _
  rw [hBase, hHeight]
  rfl


/-- The exact affine description can be transported from the unshifted
normal witness. -/
theorem tunableCollarWitness_eq_image (c r : ℝ) :
    tunableCollarWitness c r =
      (Homeomorph.addLeft (planeEmbed (collarCenter c))) '' NormalWitness.fluid (1/16) r := by
  let T := Homeomorph.addLeft (planeEmbed (collarCenter c))
  ext z
  obtain ⟨y,rfl⟩ := T.surjective z
  rw [T.injective.mem_set_image]
  change planeEmbed (collarCenter c)+y ∈ tunableCollarWitness c r ↔ _
  rw [add_comm (planeEmbed (collarCenter c)) y]
  exact tunableCollarWitness_translate_mem_iff c r y

/-- A pure horizontal translation of the old tent with the same radius
preserves its uniform phase constant. -/
theorem tunableCollarWitness_uniform (c r : ℝ) : UniformPhaseModel (tunableCollarWitness c r) 8 := by
  let a := planeEmbed (collarCenter c) - planeEmbed (collarCenter (16*r))
  let T := exitSimilarity a (r := 1) zero_lt_one (LinearIsometryEquiv.refl ℝ _)
  have he : T '' collarWitness (16*r) = tunableCollarWitness c r := by
    ext z
    let y := z - planeEmbed (collarCenter c)
    have hz : y + planeEmbed (collarCenter c) = z := sub_add_cancel _ _
    have hOld := collarWitness_translate_mem_iff (16*r) y
    rw [show 16*r/16 = r by ring] at hOld
    have hT : T (y + planeEmbed (collarCenter (16*r))) = z := by
      simp only [T, exitSimilarity_apply, LinearIsometryEquiv.coe_refl, id_eq, one_smul]
      rw [← hz]
      dsimp [a]
      abel
    calc
      z ∈ T '' collarWitness (16*r) ↔ y + planeEmbed (collarCenter (16*r)) ∈ collarWitness (16*r) := by
        rw [← hT,T.injective.mem_set_image]
      _ ↔ y ∈ NormalWitness.fluid (1/16) r := hOld
      _ ↔ z ∈ tunableCollarWitness c r := (tunableCollarWitness_translate_mem_iff c r y).symm.trans
        (Iff.of_eq (congrArg (fun q => q ∈ tunableCollarWitness c r) hz))
  exact he ▸ (collarWitness_uniform (16*r)).exitSimilarity_image a zero_lt_one (LinearIsometryEquiv.refl ℝ _)

/-- Every translated normal-witness window sees exactly its prescribed
affine plane in the literal frozen array. -/
theorem initialArray_tunableCollarWitness_panel {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i)
      (NormalWitness.windowRadius r)) :
    x + planeEmbed (collarCenter c) ∈ initialArray B hl (tunableCollarWitness c r) σ flip m ↔
      0 < NormalWitness.panelLinear (1/16) i
        (x - NormalWitness.panelCenter (1/16) r 0 i) := by
  have hPrism := tunableCollarWitness_panel_prism hc hc₁ hr hrc i hx
  have hAff := NormalWitness.fluid_iff_panel hr (1/16) 0 i
    (ball_subset_ball (by
      unfold NormalWitness.windowRadius NormalWitness.affineRadius
      linarith) hx)
  rw [← hAff, ← tunableCollarWitness_translate_mem_iff]
  constructor
  · rintro (hw | hcuts)
    · exact hw
    · by_contra hn
      obtain ⟨j,hj⟩ := mem_iUnion.mp hcuts
      have hNotUpper := fun h => hn (tunableCollarWitness_upper c r hr.le h)
      have hFoot := (initialCut_support_and_depth B hl j (σ j) (flip j) m ⟨hj,hNotUpper⟩).1
      exact Set.disjoint_left.mp (initialCollar_disjoint hl j) hPrism hFoot
  · exact Or.inl

theorem exists_initialArray_tunableCollarWitness_phase {t : Ambient 2 → ℝ}
    (B : PhysicalMixedLayout.GeneratorBounds t) :
    ∃ K ≥ (8:ℝ), ∀ {l c r : ℝ} (hl : 0 < l), 0 < c → c ≤ 1/4 → 0 < r → r ≤ c/16 →
      ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool),
      ∀ m, OutwardPhaseModels 2 (80*K^2) ((80*K^2+3)*(32*(80*K^2))) 0
        (initialArray B hl (tunableCollarWitness c r) σ flip m) := by
  obtain ⟨K,hK,hGeometry⟩ := exists_sweepPredecessorGeometry B
  let K' := max 8 K
  have h₈ : 8 ≤ K' := le_max_left _ _
  have hK' : K ≤ K' := le_max_right _ _
  have hGeom : SweepPredecessorGeometry (motion B) () K' (1/10) :=
    ⟨hGeometry.upper_base, hGeometry.depth,
      fun m => (hGeometry.uniform_cutoff m).mono_constant (by linarith) hK'⟩
  refine ⟨K',h₈,?_⟩
  intro l c r hl hc hc₁ hr hrc σ flip m
  have hLow : 0 ≤ 1/(16*(80*K'^2)^2) := by positivity
  exact initialArray_outwardPhaseModels B hl (by linarith : 3 ≤ K') le_rfl le_rfl hLow hGeom
    (H := max (l/10) (c/256)) (le_max_left _ _)
    (tunableCollarWitness_upper c r hr.le) (fun _ hx => (tunableCollarWitness_support_and_depth hc hc₁ hr hrc hx).1)
    (fun _ hx => (tunableCollarWitness_support_and_depth hc hc₁ hr hrc hx).2.2)
    (fun x hx => by linarith [tunableCollarWitness_floor hr.le hx, le_max_right (l/10) (c/256)])
    ((tunableCollarWitness_uniform c r).mono_constant (by norm_num) h₈) σ flip m



/-- The three exact local boundary planes of the translated normal
witness, in the actual frozen array. -/
theorem initialArray_tunableCollarWitness_panel_frontier
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : Option (Fin 2)) {x : Ambient 3}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r)) :
    x + planeEmbed (collarCenter c) ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ↔
      NormalWitness.panelLinear (1/16) i (x-NormalWitness.panelCenter (1/16) r 0 i) = 0 := by
  let W := ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r)
  let T := Homeomorph.addRight (planeEmbed (collarCenter c))
  let D := initialArray B hl (tunableCollarWitness c r) σ flip m
  have hRadius : NormalWitness.windowRadius r ≤ NormalWitness.affineRadius r := by
    unfold NormalWitness.windowRadius NormalWitness.affineRadius
    linarith
  have hAgree : T ⁻¹' D ∩ W = NormalWitness.fluid (1/16) r ∩ W := by
    ext y
    refine and_congr_left fun hy => ?_
    exact (initialArray_tunableCollarWitness_panel B hl hc hc₁ hr hrc σ flip m i hy).trans
      (NormalWitness.fluid_iff_panel hr _ _ _ (ball_subset_ball hRadius hy)).symm
  have hEq : frontier (T ⁻¹' D) ∩ W = frontier (NormalWitness.fluid (1/16) r) ∩ W := by
    rw [← frontier_inter_open_inter isOpen_ball, hAgree, frontier_inter_open_inter isOpen_ball]
  change x ∈ T ⁻¹' frontier D ↔ _
  rw [T.preimage_frontier]
  have hh : x ∈ frontier (T ⁻¹' D) ↔ x ∈ frontier (NormalWitness.fluid (1/16) r) := by
    exact ⟨fun h => (show x ∈ frontier (NormalWitness.fluid (1/16) r) ∩ W from hEq ▸ ⟨h,hx⟩).1,
      fun h => (show x ∈ frontier (T ⁻¹' D) ∩ W from hEq.symm ▸ ⟨h,hx⟩).1⟩
  exact hh.trans (NormalWitness.frontier_iff_panel hr _ _ _ (ball_subset_ball hRadius hx))

/-- The collar has a genuine boundary point in each of its three
pairwise distinct normal windows, with normals spanning the ambient
space. The witness radius does not enter their spanning condition. -/
theorem initialArray_tunableCollarWitness_three_panels
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) :
    (∀ i : Option (Fin 2), NormalWitness.panelCenter (1/16) r 0 i + planeEmbed (collarCenter c)
      ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m)) ∧
    (∀ v : Ambient 3, (∀ i, NormalWitness.panelLinear (1/16) i v = 0) → v = 0) ∧
    Pairwise (fun i j : Option (Fin 2) => Disjoint
      (ball (NormalWitness.panelCenter (1/16) r 0 i) (NormalWitness.windowRadius r))
      (ball (NormalWitness.panelCenter (1/16) r 0 j) (NormalWitness.windowRadius r))) := by
  refine ⟨?_,fun _ => NormalWitness.panels_common_kernel (by norm_num : 0 < (1:ℝ)/16),?_⟩
  · intro i
    apply (initialArray_tunableCollarWitness_panel_frontier B hl hc hc₁ hr hrc σ flip m i
      (mem_ball_self (show 0 < NormalWitness.windowRadius r from by
        unfold NormalWitness.windowRadius
        positivity))).mpr
    simp
  · intro i j hij
    have hR : NormalWitness.windowRadius r ≤ NormalWitness.affineRadius r := by
      unfold NormalWitness.windowRadius NormalWitness.affineRadius
      linarith
    exact (NormalWitness.affineWindows_disjoint hr (1/16) 0 hij).mono
      (ball_subset_ball hR) (ball_subset_ball hR)

/-- No nonpositive portion of the witness can meet any of the fixed
high-seed prisms, and the full array coincides there with the exact
installed seed. -/
theorem initialArray_tunableCollarWitness_inter_prism
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) :
    Disjoint (tunableCollarWitness c r \ upperHalfSpace 2) (dropLast ⁻¹' initialFootprint i) ∧
    initialArray B hl (tunableCollarWitness c r) σ flip m ∩ (dropLast ⁻¹' initialFootprint i) =
      initialCut B hl i (σ i) (flip i) m ∩ (dropLast ⁻¹' initialFootprint i) := by
  have hw : tunableCollarWitness c r \ upperHalfSpace 2 ⊆ dropLast ⁻¹' initialCollar c :=
    fun _ h => (tunableCollarWitness_support_and_depth hc hc₁ hr hrc h).1
  exact ⟨Set.disjoint_left.mpr fun _ h₁ h₂ =>
    Set.disjoint_left.mp (initialCollar_disjoint hl i) (hw h₁) h₂,
    initialArray_inter_prism B hl hw σ flip m i⟩

/-- The collar perturbation is disjoint from every nonpositive high
core, even in the full infinite generator inside a seed prism. -/
theorem tunableCollarWitness_disjoint_highCore
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    Disjoint (tunableCollarWitness c r \ upperHalfSpace 2)
      (⋃ i : InitialCell l c, initialPlacement hl i (σ i) (flip i) '' (motion B).fluid ()) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := hi
  have hHt : planarHeight x ≤ 0 := by
    by_contra! h
    apply hy.2
    change 0 < planarHeight (initialPlacement hl i (σ i) (flip i) x)
    rw [show planarHeight (initialPlacement hl i (σ i) (flip i) x) = l*planarHeight x
      from sweepPlaced_height _ hl i.val (σ i) (flip i) x]
    exact mul_pos hl h
  have hCore : dropLast (initialPlacement hl i (σ i) (flip i) x) ∈ initialFootprint i :=
    (sweepPlaced_mem_microcell_iff _ hl i.val (σ i) (flip i) x).mpr
      (sweep_nonpositive_mem_unitBase ((motion B).open_fluid ()) (wall_depth B) hx hHt)
  exact Set.disjoint_left.mp (initialCollar_disjoint hl i)
    (tunableCollarWitness_support_and_depth hc hc₁ hr hrc hy).1 hCore

private theorem initialFootprint_root_clearance {l c : ℝ} (hl : 0 < l)
    (i : InitialCell l c) {p : Ambient 2} (hp : p ∈ initialFootprint i) :
    c ≤ infDist p (sweepUnitBase 2)ᶜ := by
  rw [le_infDist collar_root_compl_nonempty]
  intro y hy
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, (1:ℝ)/2 ≤ |y j| := by
    by_contra! hn
    exact hy hn
  have hCoord : |y j - p j| ≤ dist p y := by
    rw [dist_comm]
    exact (Real.dist_eq _ _).symm ▸ PiLp.dist_apply_le y p j
  have hAbs := abs_sub_abs_le_abs_sub (y j) (p j)
  linarith [g26Microcell_inside_collared hl i hp j]

/-- Shrinking the macrocells relative to their fixed clearance from the
root walls makes the entire frozen array as thin as the tunable
witness. The generator, phases and local high-site geometry stay fixed. -/
theorem initialArray_tunableCollarWitness_thin_root
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r η : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hη : 0 ≤ η) (hFit : r ≤ 2*η*c) (hPitch : l/10 < η*c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    initialArray B hl (tunableCollarWitness c r) σ flip m \ upperHalfSpace 2 ⊆
      resetDoublePyramid (sweepUnitBase 2) η := by
  rintro x ⟨(hw | hCuts),hUp⟩
  · exact tunableCollarWitness_thin_root hc hc₁ hr hrc hη hFit ⟨hw,hUp⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hCuts
    have hFoot := (initialCut_support_and_depth B hl i (σ i) (flip i) m ⟨hi,hUp⟩).1
    have hClear : c ≤ resetWall (sweepUnitBase 2) x := initialFootprint_root_clearance hl i hFoot
    have hFloor := placed_fluid_floor B hl i (σ i) (flip i) x
      (image_mono ((motion B).widthCutoff_subset_fluid () m) hi)
    change |planarHeight x| < η*resetWall (sweepUnitBase 2) x
    rw [abs_of_nonpos (le_of_not_gt hUp)]
    calc
      -planarHeight x ≤ l/10 := by linarith
      _ < η*c := hPitch
      _ ≤ η*resetWall (sweepUnitBase 2) x := mul_le_mul_of_nonneg_left hClear hη


/-- The depth inequality extends to the full frontier of the same
finite frozen array. -/
theorem initialArray_tunableCollarWitness_frontier_thin
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t)
    {l c r η : ℝ} (hl : 0 < l) (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hη : 0 ≤ η) (hFit : r ≤ 2*η*c) (hPitch : l/10 < η*c)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) {z : Ambient 3} (hz : z ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m)) :
    |planarHeight z| ≤ η * resetWall (sweepUnitBase 2) z := by
  let D := initialArray B hl (tunableCollarWitness c r) σ flip m
  have hOpen := isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m
  have hUp : upperHalfSpace 2 ⊆ D := fun _ h => Or.inl (tunableCollarWitness_upper c r hr.le h)
  have hNonpos : planarHeight z ≤ 0 := by
    have hNot := hz
    rw [frontier,hOpen.interior_eq] at hNot
    exact le_of_not_gt fun hp => hNot.2 (hUp hp)
  let S := {x : Ambient 3 | -(η*resetWall (sweepUnitBase 2) x) ≤ planarHeight x}
  have hClosed : IsClosed S := isClosed_le
    (continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast 2))).neg
    continuous_planarHeight
  have hFloor : D ⊆ S := by
    intro x hx
    change -(η*resetWall (sweepUnitBase 2) x) ≤ planarHeight x
    by_cases hh : x ∈ upperHalfSpace 2
    · exact (neg_nonpos.mpr (mul_nonneg hη infDist_nonneg)).trans (show 0 < planarHeight x from hh).le
    · have h := initialArray_tunableCollarWitness_thin_root B hl hc hc₁ hr hrc hη hFit hPitch
        σ flip m ⟨hx,hh⟩
      change |planarHeight x| < _ at h
      exact (abs_le.mp h.le).1
  rw [abs_of_nonpos hNonpos]
  exact neg_le.mp (closure_minimal hFloor hClosed (frontier_subset_closure hz))

/-- Choose the witness radius first, independently of the macrolattice
pitch. Every sufficiently small positive pitch then gives an arbitrarily
thin physical array, with uniform phases and the three exact planes. -/
theorem exists_initialArray_tunableCollarWitness_geometry
    {t : Ambient 2 → ℝ} (B : PhysicalMixedLayout.GeneratorBounds t) :
    ∃ K ≥ (8:ℝ), ∀ {c η : ℝ}, 0 < c → c ≤ 1/4 → 0 < η →
      ∃ r, 0 < r ∧ r ≤ c/16 ∧
        ∀ {l : ℝ} (hl : 0 < l), l/10 < η*c →
          ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) m,
            let D := initialArray B hl (tunableCollarWitness c r) σ flip m
            OutwardPhaseModels 2 (80*K^2) ((80*K^2+3)*(32*(80*K^2))) 0 D ∧
            D \ upperHalfSpace 2 ⊆ resetDoublePyramid (sweepUnitBase 2) η ∧
            (∀ z ∈ frontier D, |planarHeight z| ≤ η*resetWall (sweepUnitBase 2) z) ∧
            (∀ i : Option (Fin 2), ∀ x ∈ ball (NormalWitness.panelCenter (1/16) r 0 i)
              (NormalWitness.windowRadius r),
              x + planeEmbed (collarCenter c) ∈ D ↔
                0 < NormalWitness.panelLinear (1/16) i (x - NormalWitness.panelCenter (1/16) r 0 i)) := by
  obtain ⟨K,hK,hPhase⟩ := exists_initialArray_tunableCollarWitness_phase B
  refine ⟨K,hK,fun hc hc₁ hη => ?_⟩
  obtain ⟨r,hr,hrc,hFit,-⟩ := exists_tunableCollarWitness_thin_root hc hc₁ hη
  refine ⟨r,hr,hrc,fun hl hPitch σ flip m => ?_⟩
  exact ⟨hPhase hl hc hc₁ hr hrc σ flip m,
    initialArray_tunableCollarWitness_thin_root B hl hc hc₁ hr hrc hη.le hFit hPitch σ flip m,
    fun _ hz => initialArray_tunableCollarWitness_frontier_thin B hl hc hc₁ hr hrc hη.le hFit hPitch σ flip m hz,
    fun i _ hx => initialArray_tunableCollarWitness_panel B hl hc hc₁ hr hrc σ flip m i hx⟩

end
end ABG5.HighSeedReference
