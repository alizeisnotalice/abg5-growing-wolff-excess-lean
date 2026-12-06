module

public import ABG5.Geometry
public import ABG5.CylinderDimension
public import ABG5.Brownian
public import Harmonic.PlanarExit

@[expose] public section
namespace ABG5
open Set Harmonic MeasureTheory

/-- The meridional projection in coordinates `((x,z),y)`. -/
noncomputable def meridional {Z : Type*} (R : ℝ) (v : (ℝ × Z) × ℝ) : ℝ × Z :=
  (Real.sqrt ((v.1.1+R)^2+v.2^2)-R, v.1.2)

theorem continuous_meridional {Z : Type*} [TopologicalSpace Z] (R : ℝ) :
    Continuous (meridional (Z := Z) R) := by
  unfold meridional
  fun_prop

theorem meridional_zero_of_axis_pos {Z : Type*} {R : ℝ} (x : ℝ × Z)
    (hx : 0 < x.1+R) : meridional R (x, (0 : ℝ)) = x := by
  refine Prod.ext ?_ rfl
  suffices Real.sqrt ((x.1+R)^2+(0 : ℝ)^2)-R = x.1 from this
  simp [Real.sqrt_sq hx.le]

def angularSector {Z : Type*} (R c : ℝ) : Set ((ℝ × Z) × ℝ) :=
  {v | |v.2| < c*(v.1.1+R)}

theorem isOpen_angularSector {Z : Type*} [TopologicalSpace Z] (R c : ℝ) :
    IsOpen (angularSector (Z := Z) R c) :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The inherited lower perturbation, together with the entire upper core. -/
noncomputable def sectorLift {Z : Type*} (G : Set (ℝ × Z)) (H : Set Z) (R c : ℝ) :
    Set ((ℝ × Z) × ℝ) :=
  Prod.fst ⁻¹' (univ ×ˢ H) ∪ (angularSector R c ∩ meridional R ⁻¹' G)

theorem isOpen_sectorLift {Z : Type*} [TopologicalSpace Z]
    {G : Set (ℝ × Z)} {H : Set Z} (hG : IsOpen G) (hH : IsOpen H) (R c : ℝ) :
    IsOpen (sectorLift G H R c) :=
  ((isOpen_univ.prod hH).preimage continuous_fst).union
    ((isOpen_angularSector R c).inter (hG.preimage (continuous_meridional R)))

theorem sectorLift_zero_section {Z : Type*}
    {G : Set (ℝ × Z)} {H : Set Z} {R c : ℝ} (hc : 0 < c)
    (hH : univ ×ˢ H ⊆ G)
    (hpos : ∀ x ∈ G, x.2 ∉ H → 0 < x.1+R) :
    (fun x : ℝ × Z => (x, (0 : ℝ))) ⁻¹' sectorLift G H R c = G := by
  ext ⟨x,z⟩
  simpa only [sectorLift, angularSector, meridional, mem_preimage, mem_union, mem_prod,
    mem_univ, true_and, mem_inter_iff, mem_ofPred_eq] using
    sector_trace G H R c hc (fun x z hz => hH ⟨mem_univ x, hz⟩)
      (fun x z hx hz => hpos (x,z) hx hz) x z

/-- A meridional annulus containing the old lower phase contains the
entire lifted lower phase in the physical radial coordinates. -/
theorem sectorLift_lower_radius {Z : Type*} {G : Set (ℝ × Z)} {H : Set Z}
    {R c a b : ℝ} (h : ∀ x ∈ G, x.2 ∉ H → x.1+R ∈ Icc a b)
    (w : (ℝ × Z) × ℝ) (hw : w ∈ sectorLift G H R c) (hH : w.1.2 ∉ H) :
    Real.sqrt ((w.1.1+R)^2+w.2^2) ∈ Icc a b := by
  rcases hw with huv | ⟨_,hG⟩
  · exact (hH huv.2).elim
  · have hrad := h (meridional R w) hG hH
    simpa [meridional] using hrad

/-- Clipping an open core and a preconnected set preserves preconnectedness
when all non-core points are inside the clip and the clipped core is
preconnected. -/
theorem isPreconnected_clip_of_core {X : Type*} [TopologicalSpace X]
    {G C B : Set X} (hG : IsPreconnected G) (hC : IsOpen C) (hB : IsOpen B)
    (hsub : C ⊆ G) (hcover : G \ C ⊆ B) (hcore : IsPreconnected (C ∩ B)) :
    IsPreconnected (G ∩ B) := by
  intro u v hu hv huv hNu hNv
  have extend (a b : Set X) (ha : IsOpen a) (hb : IsOpen b)
      (hab : G ∩ B ⊆ a ∪ b) (hna : (G ∩ B ∩ a).Nonempty) (hnb : (G ∩ B ∩ b).Nonempty)
      (hc' : ∀ x ∈ C, x ∈ B → x ∉ b) : (G ∩ B ∩ (a ∩ b)).Nonempty := by
    have hall : G ⊆ (C ∪ (B ∩ a)) ∪ (B ∩ b) := by
      intro x hx
      by_cases hxc : x ∈ C
      · exact Or.inl (Or.inl hxc)
      · have hxb := hcover ⟨hx, hxc⟩
        rcases hab ⟨hx, hxb⟩ with ha | hb
        · exact Or.inl (Or.inr ⟨hxb, ha⟩)
        · exact Or.inr ⟨hxb, hb⟩
    obtain ⟨x, hx, hxa, hxb, hxb'⟩ := hG _ _ (hC.union (hB.inter ha)) (hB.inter hb) hall
      (hna.mono (fun x (hx : x ∈ G ∩ B ∩ a) => ⟨hx.1.1, Or.inr ⟨hx.1.2, hx.2⟩⟩))
      (hnb.mono (fun x (hx : x ∈ G ∩ B ∩ b) => ⟨hx.1.1, hx.1.2, hx.2⟩))
    rcases hxa with hc | ⟨_, ha⟩
    · exact (hc' x hc hxb hxb').elim
    · exact ⟨x, ⟨hx, hxb⟩, ha, hxb'⟩
  by_cases hv' : ∀ x ∈ C, x ∈ B → x ∉ v
  · exact extend u v hu hv huv hNu hNv hv'
  by_cases hu' : ∀ x ∈ C, x ∈ B → x ∉ u
  · rw [inter_comm u v]
    exact extend v u hv hu (by simpa only [union_comm] using huv) hNv hNu hu'
  push Not at hu' hv'
  obtain ⟨x, hxc, hxb, hxu⟩ := hu'
  obtain ⟨y, hyc, hyb, hyv⟩ := hv'
  exact (hcore u v hu hv (fun z hz => huv ⟨hsub hz.1, hz.2⟩)
    ⟨x, ⟨hxc, hxb⟩, hxu⟩ ⟨y, ⟨hyc, hyb⟩, hyv⟩).mono
    (fun z (hz : z ∈ C ∩ B ∩ (u ∩ v)) => ⟨⟨hsub hz.1.1, hz.1.2⟩, hz.2⟩)

private noncomputable def liftAtSlope {Z : Type*} (R : ℝ) (v : (ℝ × Z) × ℝ) :
    (ℝ × Z) × ℝ :=
  let u := (v.1.1+R) / Real.sqrt (1+v.2^2)
  ((u-R, v.1.2), v.2*u)

private theorem continuous_liftAtSlope {Z : Type*} [TopologicalSpace Z] (R : ℝ) :
    Continuous (liftAtSlope (Z := Z) R) := by
  have hden (v : (ℝ × Z) × ℝ) : Real.sqrt (1+v.2^2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  unfold liftAtSlope
  fun_prop (disch := exact hden _)

private theorem sector_eq_slope_image {Z : Type*} (G : Set (ℝ × Z)) (R c : ℝ) (hc : 0 < c) :
    angularSector R c ∩ meridional R ⁻¹' G =
      liftAtSlope R '' ((G ∩ (Ioi (-R) ×ˢ univ)) ×ˢ Ioo (-c) c) := by
  ext q
  constructor
  · rintro ⟨hq, hG⟩
    have hq' : |q.2| < c*(q.1.1+R) := hq
    have hx : 0 < q.1.1+R := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hq') hc.le
    let s := q.2/(q.1.1+R)
    let v := (meridional R q, s)
    have hs : |s| < c := by
      dsimp [s]
      rw [abs_div,abs_of_pos hx]
      exact (div_lt_iff₀ hx).2 hq'
    have hsqrt : 0 < Real.sqrt (1+s^2) := Real.sqrt_pos.2 (by positivity)
    have hrad : Real.sqrt ((q.1.1+R)^2+q.2^2) = (q.1.1+R)*Real.sqrt (1+s^2) := by
      have heq : (q.1.1+R)^2+q.2^2 = ((q.1.1+R)*Real.sqrt (1+s^2))^2 := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)]
        dsimp [s]
        field_simp
      rw [heq, Real.sqrt_sq (mul_nonneg hx.le hsqrt.le)]
    refine ⟨v, ⟨⟨hG, ?_, mem_univ _⟩, abs_lt.mp hs⟩, ?_⟩
    · change -R < Real.sqrt ((q.1.1+R)^2+q.2^2)-R
      linarith [hrad, mul_pos hx hsqrt]
    · have hnorm : ((meridional R q).1+R)/Real.sqrt (1+s^2) = q.1.1+R := by
        change (Real.sqrt ((q.1.1+R)^2+q.2^2)-R+R)/Real.sqrt (1+s^2) = _
        rw [sub_add_cancel, hrad, mul_div_cancel_right₀ _ hsqrt.ne']
      refine Prod.ext (Prod.ext ?_ rfl) ?_
      · change ((meridional R q).1+R)/Real.sqrt (1+s^2)-R = _
        rw [hnorm, add_sub_cancel_right]
      · change s*(((meridional R q).1+R)/Real.sqrt (1+s^2)) = _
        rw [hnorm]
        exact div_mul_cancel₀ _ hx.ne'
  · rintro ⟨⟨⟨x,z⟩, s⟩, ⟨⟨hG, hx, _⟩, hs⟩, rfl⟩
    have hpos : 0 < x+R := by change -R < x at hx; linarith
    have hsq : 0 < Real.sqrt (1+s^2) := Real.sqrt_pos.2 (by positivity)
    let u := (x+R)/Real.sqrt (1+s^2)
    have hu : 0 < u := div_pos hpos hsq
    refine ⟨?_, ?_⟩
    · change |s*u| < c*(u-R+R)
      rw [sub_add_cancel, abs_mul, abs_of_pos hu]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr hs) hu
    · have heq : u^2+(s*u)^2 = (x+R)^2 := by
        calc
          _ = u^2*(1+s^2) := by ring
          _ = _ := by
            dsimp [u]
            rw [div_pow, Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)]
            field_simp
      change (Real.sqrt ((u-R+R)^2+(s*u)^2)-R,z) ∈ G
      rwa [sub_add_cancel, heq, Real.sqrt_sq hpos.le, add_sub_cancel_right]

/-- The inherited sector is preconnected. The positive-radius part of the
old domain is first clipped through its core, then lifted along every slope
in the same open angle interval. -/
theorem isPreconnected_sectorLift {Z : Type*} [TopologicalSpace Z]
    {G : Set (ℝ × Z)} {H : Set Z} {R c : ℝ} (hc : 0 < c)
    (hG : IsPreconnected G) (hH : IsOpen H) (hHc : IsConnected H) (hsub : univ ×ˢ H ⊆ G)
    (hpos : ∀ x ∈ G, x.2 ∉ H → 0 < x.1+R) :
    IsPreconnected (sectorLift G H R c) := by
  let J := Ioi (-R) ×ˢ (univ : Set Z)
  have hcore : IsPreconnected (univ ×ˢ H : Set (ℝ × Z)) :=
    isPreconnected_univ.prod hHc.isPreconnected
  have hGplus : IsPreconnected (G ∩ J) := by
    apply isPreconnected_clip_of_core hG (isOpen_univ.prod hH) (isOpen_Ioi.prod isOpen_univ)
      hsub
    · intro x hx
      refine ⟨?_, mem_univ _⟩
      change -R < x.1
      linarith [hpos x hx.1 (fun h => hx.2 ⟨mem_univ _, h⟩)]
    · rw [show (univ ×ˢ H : Set (ℝ × Z)) ∩ J = Ioi (-R) ×ˢ H by ext x; simp [J, and_comm]]
      exact isPreconnected_Ioi.prod hHc.isPreconnected
  have hsector : IsPreconnected (angularSector R c ∩ meridional R ⁻¹' G) := by
    rw [sector_eq_slope_image G R c hc]
    exact (hGplus.prod isPreconnected_Ioo).image _ (continuous_liftAtSlope R).continuousOn
  have hupper := hcore.prod (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  have hu :
      IsPreconnected (Prod.fst ⁻¹' (univ ×ˢ H) : Set ((ℝ × Z) × ℝ)) := by
    convert hupper using 1
    ext x
    simp
  obtain ⟨z,hz⟩ := hHc.nonempty
  let x : (ℝ × Z) × ℝ := ((1-R,z),0)
  have hx : x ∈ angularSector R c ∩ meridional R ⁻¹' G := by
    refine ⟨?_, hsub ⟨mem_univ _, hz⟩⟩
    change |(0 : ℝ)| < c*(1-R+R)
    simpa using hc
  exact hu.union x ⟨mem_univ _, hz⟩ hx hsector

/-- A small angle keeps the entire inherited perturbation inside the
horizontal box and the transverse interval. The estimate uses the
physical displacement `meridional.x - x ≤ |y|`. -/
theorem exists_sector_perturbation_inside_box {Z : Type*} {G : Set (ℝ × Z)} {H V : Set Z}
    {R a b η T : ℝ} (hb : 0 < b+R) (hη : 0 < η) (hT : 0 < T)
    (hlower : ∀ x ∈ G, x.2 ∉ H → a+η ≤ x.1 ∧ x.1 < b ∧ x.2 ∈ V) :
    ∃ c > 0,
      sectorLift G H R c \ Prod.fst ⁻¹' (univ ×ˢ H) ⊆ (Ioo a b ×ˢ V) ×ˢ Ioo (-T) T := by
  let c := min η T / (2*(b+R))
  have hc : 0 < c := div_pos (lt_min hη hT) (by positivity)
  have hcm : c*(b+R) = min η T/2 := by
    dsimp [c]
    field_simp
  refine ⟨c,hc,?_⟩
  intro w hw
  rcases hw with ⟨hw | ⟨hs,hG⟩, hnot⟩
  · exact (hnot hw).elim
  have hz : w.1.2 ∉ H := fun h => hnot ⟨mem_univ _, h⟩
  let X := w.1.1+R
  let Y := w.2
  let ρ := Real.sqrt (X^2+Y^2)
  have hwS : |Y| < c*X := hs
  have hX : 0 < X := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hwS) hc.le
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  have hXρ : X ≤ ρ := (sq_le_sq₀ hX.le hρ).mp (by nlinarith [sq_nonneg Y])
  have hρX : ρ ≤ X+|Y| := (sq_le_sq₀ hρ (by positivity)).mp (by
    nlinarith [sq_abs Y, mul_nonneg hX.le (abs_nonneg Y)])
  obtain ⟨hlo, hhi, hV⟩ := hlower (meridional R w) hG hz
  change a+η ≤ ρ-R at hlo
  change ρ-R < b at hhi
  have hXb : X ≤ b+R := hXρ.trans (by linarith)
  have hY : |Y| < min η T/2 := by
    rw [← hcm]
    exact hwS.trans_le (mul_le_mul_of_nonneg_left hXb hc.le)
  have hYη : |Y| < η := by linarith [min_le_left η T]
  have hYT : |Y| < T := by linarith [min_le_right η T]
  refine ⟨⟨⟨?_, ?_⟩, hV⟩, abs_lt.mp hYT⟩
  · have h : a < X-R := by linarith
    simpa [X] using h
  · have h : X-R < b := by linarith
    simpa [X] using h

/-- Glue the active root through the shared upper core and intersect with
the new bounding box. The active root may meet the zero section in the
upper core, and the lower additions stay inside the box. -/
theorem bounded_sector_gluing {Z : Type*} [PseudoMetricSpace Z]
    {G P : Set (ℝ × Z)} {H : Set Z} {A : Set ((ℝ × Z) × ℝ)} {R c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hGo : IsOpen G) (hGc : IsPreconnected G) (hHo : IsOpen H) (hHc : IsConnected H)
    (hsub : univ ×ˢ H ⊆ G) (hpos : ∀ x ∈ G, x.2 ∉ H → 0 < x.1+R)
    (hPo : IsOpen P) (hPb : Bornology.IsBounded P)
    (hupper : IsConnected (P ∩ (univ ×ˢ H)))
    (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hattach : (A ∩ Prod.fst ⁻¹' (univ ×ˢ H)).Nonempty)
    (hAsection : ∀ x : ℝ × Z, (x, (0 : ℝ)) ∈ A → x.2 ∈ H)
    (hcontained :
      (sectorLift G H R c ∪ A) \ Prod.fst ⁻¹' (univ ×ˢ H) ⊆ P ×ˢ Ioo (-T) T) :
    ∃ U : Set ((ℝ × Z) × ℝ), U = (sectorLift G H R c ∪ A) ∩ (P ×ˢ Ioo (-T) T) ∧
      IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
        (fun x : ℝ × Z => (x, (0 : ℝ))) ⁻¹' U = G ∩ P := by
  let Core : Set ((ℝ × Z) × ℝ) := Prod.fst ⁻¹' (univ ×ˢ H)
  let Box := P ×ˢ Ioo (-T) T
  let S := sectorLift G H R c ∪ A
  have hCoreSub : Core ⊆ S := fun x hx => Or.inl (Or.inl hx)
  have hCoreOpen : IsOpen Core := (isOpen_univ.prod hHo).preimage continuous_fst
  have hBoxOpen : IsOpen Box := hPo.prod isOpen_Ioo
  have hclippedCore : IsConnected (Core ∩ Box) := by
    rw [show Core ∩ Box = (P ∩ (univ ×ˢ H)) ×ˢ Ioo (-T) T by
      ext x
      simp [Core, Box, and_left_comm, and_comm]
      tauto]
    exact hupper.prod (isConnected_Ioo (by linarith))
  have hS : IsPreconnected S := by
    obtain ⟨x,hx⟩ := hattach
    exact (isPreconnected_sectorLift hc hGc hHo hHc hsub hpos).union
      x (Or.inl hx.2) hx.1 hAc
  have hconn : IsConnected (S ∩ Box) :=
    ⟨hclippedCore.nonempty.mono (fun x (hx : x ∈ Core ∩ Box) => ⟨hCoreSub hx.1,hx.2⟩),
      isPreconnected_clip_of_core hS hCoreOpen hBoxOpen hCoreSub hcontained
        hclippedCore.isPreconnected⟩
  have hInterval : Bornology.IsBounded (Ioo (-T) T) :=
    isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  refine ⟨S ∩ Box, rfl, (((isOpen_sectorLift hGo hHo R c).union hAo).inter hBoxOpen),
    hconn, (hPb.prod hInterval).subset inter_subset_right, ?_⟩
  have htrace := sectorLift_zero_section hc hsub hpos
  ext x
  change (((x, (0 : ℝ)) ∈ sectorLift G H R c ∨ (x, (0 : ℝ)) ∈ A) ∧
    x ∈ P ∧ (0 : ℝ) ∈ Ioo (-T) T) ↔ x ∈ G ∧ x ∈ P
  have htrace' : (x, (0 : ℝ)) ∈ sectorLift G H R c ↔ x ∈ G := by
    change x ∈ (fun w : ℝ × Z => (w, (0 : ℝ))) ⁻¹' sectorLift G H R c ↔ x ∈ G
    rw [htrace]
  rw [htrace']
  constructor
  · rintro ⟨hG | hA, hP, _⟩
    · exact ⟨hG,hP⟩
    · exact ⟨hsub ⟨mem_univ _, hAsection x hA⟩, hP⟩
  · rintro ⟨hG,hP⟩
    exact ⟨Or.inl hG,hP,by change -T < 0 ∧ 0 < T; constructor <;> linarith⟩

/-- The old radial coordinate is selected as the final old coordinate. -/
noncomputable def oldSectorCoordinates (n : ℕ) : Ambient (n+1) ≃L[ℝ] ℝ × Ambient n :=
  ((splitLinear n).trans (LinearEquiv.prodComm ℝ (Ambient n) ℝ)).toContinuousLinearEquiv

/-- Use the chosen old coordinates while keeping the added coordinate last. -/
noncomputable def sectorCoordinates {n : ℕ} (base : Ambient (n+1) ≃L[ℝ] ℝ × Ambient n) :
    Ambient ((n+1)+1) ≃L[ℝ] (ℝ × Ambient n) × ℝ :=
  ((splitLinear (n+1)).trans
    (base.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv

theorem sectorCoordinates_planeEmbed {n : ℕ}
    (base : Ambient (n+1) ≃L[ℝ] ℝ × Ambient n) (p : Ambient (n+1)) :
    sectorCoordinates base (Harmonic.planeEmbed p) = (base p, 0) := by
  have h : ABG5.dropLast (Harmonic.planeEmbed p) = p := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [ABG5.dropLast, Harmonic.planeEmbed]
  refine Prod.ext (congrArg base h) ?_
  change (Harmonic.planeEmbed p) (Fin.last (n+1)) = 0
  simp [Harmonic.planeEmbed]

/-- The glued set in the same Euclidean coordinates used for the ordinary
Wiener law. A pole in the old bounded section gives an interior pole in
the new domain by inserting zero. -/
theorem euclidean_bounded_sector_gluing {n : ℕ}
    (base : Ambient (n+1) ≃L[ℝ] ℝ × Ambient n)
    {G P : Set (ℝ × Ambient n)} {H : Set (Ambient n)} {A : Set ((ℝ × Ambient n) × ℝ)}
    {R c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hGo : IsOpen G) (hGc : IsPreconnected G) (hHo : IsOpen H) (hHc : IsConnected H)
    (hsub : univ ×ˢ H ⊆ G) (hpos : ∀ x ∈ G, x.2 ∉ H → 0 < x.1+R)
    (hPo : IsOpen P) (hPb : Bornology.IsBounded P)
    (hupper : IsConnected (P ∩ (univ ×ˢ H)))
    (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hattach : (A ∩ Prod.fst ⁻¹' (univ ×ˢ H)).Nonempty)
    (hAsection : ∀ x : ℝ × Ambient n, (x, (0 : ℝ)) ∈ A → x.2 ∈ H)
    (hcontained :
      (sectorLift G H R c ∪ A) \ Prod.fst ⁻¹' (univ ×ˢ H) ⊆ P ×ˢ Ioo (-T) T) :
    ∃ U : Set (Ambient ((n+1)+1)),
      U = sectorCoordinates base ⁻¹' ((sectorLift G H R c ∪ A) ∩ (P ×ˢ Ioo (-T) T)) ∧
      IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      Harmonic.planeEmbed ⁻¹' U = base ⁻¹' (G ∩ P) := by
  obtain ⟨U, hU, ho, hconn, hbounded, hsection⟩ :=
    bounded_sector_gluing hc hT hGo hGc hHo hHc hsub hpos hPo hPb hupper
      hAo hAc hattach hAsection hcontained
  let e := sectorCoordinates base
  refine ⟨e ⁻¹' U, congrArg (fun V => e ⁻¹' V) hU, ho.preimage e.continuous,
    e.toHomeomorph.isConnected_preimage.mpr hconn,
    e.antilipschitzWith.isBounded_preimage hbounded, ?_⟩
  ext p
  change e (Harmonic.planeEmbed p) ∈ U ↔ base p ∈ G ∩ P
  rw [sectorCoordinates_planeEmbed]
  change base p ∈ (fun x : ℝ × Ambient n => (x, (0 : ℝ))) ⁻¹' U ↔ _
  rw [hsection]

/-- The common planar embedding agrees with the section map in the marked
recursion and its Brownian realization. -/
theorem planeEmbed_eq_euclideanZero {k : ℕ} :
    (@Harmonic.planeEmbed (k+3) : Space k → Space (k+1)) = @euclideanZero k := rfl

/-- A pole in the exact old section yields a genuine finite-pole exit
probability on the next domain's frontier. These are the geometric
inputs of the Brownian realization, apart from the score identity. -/
theorem bounded_sector_section_pole {k : ℕ} {D : Set (Space k)} {U : Set (Space (k+1))}
    (hsection : Harmonic.planeEmbed ⁻¹' U = D) (hU : IsOpen U)
    (hbounded : Bornology.IsBounded U) (p : Space k) (hp : p ∈ D) :
    euclideanZero p ∈ U ∧ IsProbabilityMeasure (harmonicMeasure U (euclideanZero p)) ∧
      harmonicMeasure U (euclideanZero p) (frontier U)ᶜ = 0 := by
  have hsection' : euclideanZero ⁻¹' U = D := planeEmbed_eq_euclideanZero ▸ hsection
  have hp' : euclideanZero p ∈ U := by
    change p ∈ euclideanZero ⁻¹' U
    rwa [hsection']
  exact ⟨hp', harmonicMeasure_isProbabilityMeasure (by omega) _ hU hbounded,
    harmonicMeasure_frontier_compl hU hp'⟩

end ABG5
