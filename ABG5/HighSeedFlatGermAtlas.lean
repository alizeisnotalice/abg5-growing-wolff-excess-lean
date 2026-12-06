module

public import ABG5.PolyhedralTerminalAtlas
public import ABG5.G26FrozenTerminalGeometry

/-! Physical flat patches obtained by extending each genuine flat germ. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic Metric Set

noncomputable section

private theorem isometry_planeEmbed {d : ℕ} : Isometry (@planeEmbed d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_castSucc]
  simp [planeEmbed]

def signedGerm {d : ℕ} (D H : Set (Ambient (d+1))) (z : Ambient (d+1)) : Prop :=
  ∃ r > 0, D ∩ ball z r = H ∩ ball z r

theorem signedGerm.of_mem_ball {d : ℕ} {D H : Set (Ambient (d+1))}
    {z y : Ambient (d+1)} {r : ℝ} (hEq : D ∩ ball z r = H ∩ ball z r)
    (hy : y ∈ ball z r) : signedGerm D H y := by
  have hy' := mem_ball.mp hy
  refine ⟨r-dist y z,sub_pos.mpr hy',?_⟩
  have hSub : ball y (r-dist y z) ⊆ ball z r := by
    intro x hx
    have hxy := mem_ball.mp hx
    exact mem_ball.mpr ((dist_triangle x y z).trans_lt (by linarith))
  calc
    _ = (D ∩ ball z r) ∩ ball y (r-dist y z) := by rw [inter_assoc,inter_eq_self_of_subset_right hSub]
    _ = (H ∩ ball z r) ∩ ball y (r-dist y z) := by rw [hEq]
    _ = _ := by rw [inter_assoc,inter_eq_self_of_subset_right hSub]

theorem isOpen_signedGerm {d : ℕ} (D H : Set (Ambient (d+1))) :
    IsOpen {z | signedGerm D H z} := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨r,hr,hEq⟩ := hz
  exact ⟨r,hr,fun _ hy => signedGerm.of_mem_ball hEq hy⟩

/-- A signed flat germ includes its actual oriented affine plane. -/
def HasFlatGerm {d : ℕ} (D : Set (Ambient (d+1))) (z : Ambient (d+1)) : Prop :=
  ∃ e : Ambient (d+1) ≃ᵢ Ambient (d+1), z ∈ frontier (e '' upperHalfSpace d) ∧
    signedGerm D (e '' upperHalfSpace d) z

private theorem frontier_upperSide {d : ℕ} :
    frontier (upperHalfSpace d) = {x | x (Fin.last d) = 0} := by
  have hcl : closure (upperHalfSpace d) = {x : Ambient (d+1) | 0 ≤ x (Fin.last d)} := by
    refine subset_antisymm (closure_minimal (fun x hx => show 0 ≤ x (Fin.last d) from (show 0 < x (Fin.last d) from hx).le)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ _))) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨down x (-(ε/2)),?_ ,?_⟩
    · change 0 < down x (-(ε/2)) (Fin.last d)
      rw [down_last]
      linarith [(show 0 ≤ x (Fin.last d) from hx)]
    · rw [dist_comm,resetFrame_normal_dist,abs_neg,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  rw [frontier,(isOpen_upperHalfSpace d).interior_eq,hcl]
  ext x
  change (0 ≤ x (Fin.last d) ∧ ¬ 0 < x (Fin.last d)) ↔ _
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1,fun h => by change x (Fin.last d) = 0 at h; simp [h]⟩

private theorem mem_physicalUpperSide {d : ℕ} (e : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (z : Ambient (d+1)) :
    z ∈ e '' upperHalfSpace d ↔ 0 < (e.symm z) (Fin.last d) := by
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image,e.symm_apply_apply]
  rfl

private theorem frontier_physicalUpperSide {d : ℕ} (e : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (z : Ambient (d+1)) :
    z ∈ frontier (e '' upperHalfSpace d) ↔ (e.symm z) (Fin.last d) = 0 := by
  obtain ⟨x,rfl⟩ := e.surjective z
  change e x ∈ frontier (e.toHomeomorph '' upperHalfSpace d) ↔ _
  rw [← e.toHomeomorph.image_frontier]
  change e x ∈ e '' frontier (upperHalfSpace d) ↔ _
  rw [e.injective.mem_set_image,e.symm_apply_apply,frontier_upperSide]
  rfl

theorem signedGerm.mem_frontier_iff {d : ℕ} {D H : Set (Ambient (d+1))} {z : Ambient (d+1)}
    (h : signedGerm D H z) : z ∈ frontier D ↔ z ∈ frontier H := by
  obtain ⟨r,hr,hEq⟩ := h
  have he : frontier D ∩ ball z r = frontier H ∩ ball z r := by
    rw [← frontier_inter_open_inter isOpen_ball, hEq, frontier_inter_open_inter isOpen_ball]
  have hz : z ∈ ball z r := mem_ball_self hr
  exact ⟨fun hD => (he ▸ (show z ∈ frontier D ∩ ball z r from ⟨hD,hz⟩)).1,
    fun hH => (he.symm ▸ (show z ∈ frontier H ∩ ball z r from ⟨hH,hz⟩)).1⟩

private theorem signedGerm.positiveSide_unique {d : ℕ} {D : Set (Ambient (d+1))}
    {z : Ambient (d+1)} {e f : Ambient (d+1) ≃ᵢ Ambient (d+1)}
    (he : z ∈ frontier (e '' upperHalfSpace d)) (hf : z ∈ frontier (f '' upperHalfSpace d))
    (hE : signedGerm D (e '' upperHalfSpace d) z) (hF : signedGerm D (f '' upperHalfSpace d) z) :
    e '' upperHalfSpace d = f '' upperHalfSpace d := by
  obtain ⟨r,hr,heq⟩ := hE
  obtain ⟨s,hs,hfq⟩ := hF
  ext x
  let t := min 1 (min r s / (2*(dist z x+1)))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (lt_min hr hs) (by positivity))
  let y := AffineMap.lineMap z x t
  have hNear : dist y z < min r s := by
    change dist (AffineMap.lineMap z x t) z < min r s
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht]
    have hden : 0 < 2*(dist z x+1) := by positivity
    have hBound : t * (2*(dist z x+1)) ≤ min r s :=
      (le_div_iff₀ hden).mp (min_le_right 1 _)
    nlinarith [mul_nonneg ht.le (show 0 ≤ dist z x from dist_nonneg), lt_min hr hs]
  have hSide (p : Ambient (d+1) ≃ᵢ Ambient (d+1))
      (hp : z ∈ frontier (p '' upperHalfSpace d)) : y ∈ p '' upperHalfSpace d ↔ x ∈ p '' upperHalfSpace d := by
    rw [mem_physicalUpperSide,mem_physicalUpperSide]
    have hpy : p.symm y = AffineMap.lineMap (p.symm z) (p.symm x) t :=
      p.symm.toRealAffineIsometryEquiv.toAffineEquiv.apply_lineMap z x t
    have hpz := (frontier_physicalUpperSide p z).mp hp
    rw [hpy, AffineMap.lineMap_apply_module]
    simp [PiLp.add_apply,PiLp.smul_apply,hpz,ht]
  have hY : y ∈ e '' upperHalfSpace d ↔ y ∈ f '' upperHalfSpace d := by
    have heY : y ∈ ball z r := mem_ball.mpr (hNear.trans_le (min_le_left _ _))
    have hfY : y ∈ ball z s := mem_ball.mpr (hNear.trans_le (min_le_right _ _))
    have h₁ : y ∈ D ↔ y ∈ e '' upperHalfSpace d := by
      simpa only [mem_inter_iff,heY,and_true] using
        (show y ∈ D ∩ ball z r ↔ y ∈ (e '' upperHalfSpace d) ∩ ball z r by rw [heq])
    have h₂ : y ∈ D ↔ y ∈ f '' upperHalfSpace d := by
      simpa only [mem_inter_iff,hfY,and_true] using
        (show y ∈ D ∩ ball z s ↔ y ∈ (f '' upperHalfSpace d) ∩ ball z s by rw [hfq])
    exact h₁.symm.trans h₂
  exact (hSide e he).symm.trans (hY.trans (hSide f hf))

/-- Extend each candidate plane to all of its actual local flat germs
inside the observation window. -/
def maximalFlatPatch {d : ℕ} (D W : Set (Ambient (d+1)))
    (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) : Set (Ambient d) :=
  (e ∘ resetFrameBasePoint) ⁻¹' (W ∩ {z | signedGerm D (e '' upperHalfSpace d) z})

theorem isOpen_maximalFlatPatch {d : ℕ} {D W : Set (Ambient (d+1))}
    (hW : IsOpen W) (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) :
    IsOpen (maximalFlatPatch D W e) :=
  (hW.inter (isOpen_signedGerm D _)).preimage (e.continuous.comp isometry_planeEmbed.continuous)

/-- Internal boundaries of maximal flat patches are genuine failures
of local flatness. Extensions of unrelated affine sign tests cannot
create such boundaries. -/
theorem maximalFlatPatch_frontier_not_flat {d : ℕ} {D W : Set (Ambient (d+1))}
    (hW : IsOpen W) {e : Ambient (d+1) ≃ᵢ Ambient (d+1)} {u : Ambient d}
    (hu : u ∈ frontier (maximalFlatPatch D W e))
    (hWz : e (resetFrameBasePoint u) ∈ W) :
    ¬ HasFlatGerm D (e (resetFrameBasePoint u)) := by
  let z := e (resetFrameBasePoint u)
  let E := maximalFlatPatch D W e
  have hNot : u ∉ E := by
    have ho := isOpen_maximalFlatPatch (D := D) hW e
    simpa only [ho.interior_eq] using hu.2
  rintro ⟨f,hf,⟨r,hr,hEq⟩⟩
  have hcl : z ∈ closure ((e ∘ resetFrameBasePoint) '' E) :=
    image_closure_subset_closure_image (e.continuous.comp isometry_planeEmbed.continuous)
      ⟨u,frontier_subset_closure hu,rfl⟩
  obtain ⟨y,⟨v,hv,rfl⟩,hy⟩ := (Metric.mem_closure_iff.mp hcl) r hr
  let y' := e (resetFrameBasePoint v)
  have hyBall : y' ∈ ball z r := by
    change dist z y' < r at hy
    exact mem_ball.mpr (dist_comm z y' ▸ hy)
  have hGf : signedGerm D (f '' upperHalfSpace d) y' := signedGerm.of_mem_ball hEq hyBall
  have hGe : signedGerm D (e '' upperHalfSpace d) y' := hv.2
  have hFe : y' ∈ frontier (e '' upperHalfSpace d) := by
    rw [frontier_physicalUpperSide]
    change (e.symm (e (resetFrameBasePoint v))) (Fin.last d) = 0
    simp [resetFrameBasePoint]
  have hFf := hGf.mem_frontier_iff.mp (hGe.mem_frontier_iff.mpr hFe)
  have hSame := signedGerm.positiveSide_unique hFe hFf hGe hGf
  exact hNot ⟨hWz,hSame.symm ▸ (show signedGerm D (f '' upperHalfSpace d) z from ⟨r,hr,hEq⟩)⟩

/-- A finite affine description supplies finitely many candidate planes.
The maximal signed patches keep genuine germs on those planes and leave
every internal patch boundary at a genuinely nonflat point. -/
theorem exists_maximalFlatGermAtlas {d : ℕ} (hd : 0 < d)
    {ι : Type*} [Finite ι] {T : ι → TerminalAffineTest (d+1)}
    {D W : Set (Ambient (d+1))} (hSig : TerminalSignRealization T D)
    (hD : IsOpen D) (hExt : HasExteriorCorkscrews D)
    (hW : IsOpen W) (hWB : Bornology.IsBounded W) :
    ∃ C : Type, ∃ _ : Finite C, ∃ c : C → TiltedTerminalChart d,
      (∀ i, Bornology.IsBounded (c i).patch) ∧
      (∀ i, (c i).physicalPatch ⊆ frontier D ∩ W) ∧
      Pairwise (fun i j => Disjoint (c i).physicalPatch (c j).physicalPatch) ∧
      (frontier D ∩ W ⊆ (⋃ i, (c i).physicalPatch) ∪ ⋃ j, (terminalSeam T j).points) ∧
      (∀ i v, v ∈ (c i).patch → ∃ r > 0, ∀ q ∈ ball (resetFrameBasePoint v) r,
        (c i).pose q ∈ D ↔ 0 < q (Fin.last d)) ∧
      (∀ i v, v ∈ frontier (c i).patch → (c i).pose (resetFrameBasePoint v) ∈ W →
        ¬ HasFlatGerm D ((c i).pose (resetFrameBasePoint v))) := by
  classical
  obtain ⟨a,_,_,_,hCover,hSide⟩ := exists_tiltedTerminal_atlas hd hSig hD hExt hW hWB
  let C := ↥(Set.range fun i => (a i).pose '' upperHalfSpace d)
  have hCF : Finite C := (Set.finite_range _).to_subtype
  let e (i : C) := (a i.property.choose).pose
  have he (i : C) : e i '' upperHalfSpace d = i.val := i.property.choose_spec
  have hBound (i : C) : Bornology.IsBounded (maximalFlatPatch D W (e i)) :=
    ((e i).isometry.comp isometry_planeEmbed).antilipschitzWith.isBounded_preimage hWB |>.subset
      (fun _ hv => hv.1)
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let c (i : C) : TiltedTerminalChart d :=
    { pose := e i
      patch := maximalFlatPatch D W (e i)
      isOpen_patch := isOpen_maximalFlatPatch hW _
      patch_compl_nonempty := nonempty_compl.mpr (fun hh =>
        NormedSpace.unbounded_univ ℝ (Ambient d) (hh ▸ hBound i)) }
  have hPlane (p : Ambient (d+1) ≃ᵢ Ambient (d+1)) (v : Ambient d) :
      p (resetFrameBasePoint v) ∈ frontier (p '' upperHalfSpace d) := by
    rw [frontier_physicalUpperSide,p.symm_apply_apply]
    simp [resetFrameBasePoint]
  have hPreserve (i : C) {z : Ambient (d+1)} (hz : z ∈ (c i).physicalPatch) :
      z ∈ frontier (e i '' upperHalfSpace d) ∧ z ∈ W ∧ signedGerm D (e i '' upperHalfSpace d) z := by
    obtain ⟨v,hv,rfl⟩ := hz
    exact ⟨hPlane _ v,hv.1,hv.2⟩
  refine ⟨C,hCF,c,hBound,?_,?_,?_,?_,?_⟩
  · intro i z hz
    obtain ⟨hp,hint,hg⟩ := hPreserve i hz
    exact ⟨hg.mem_frontier_iff.mpr hp,hint⟩
  · intro i j hij
    refine Set.disjoint_left.mpr (fun z hi hj => hij ?_)
    obtain ⟨hi₁,_,hi₂⟩ := hPreserve i hi
    obtain ⟨hj₁,_,hj₂⟩ := hPreserve j hj
    exact Subtype.ext ((he i).symm.trans ((signedGerm.positiveSide_unique hi₁ hj₁ hi₂ hj₂).trans (he j)))
  · intro z hz
    by_cases hSeam : z ∈ ⋃ j, (terminalSeam T j).points
    · exact Or.inr hSeam
    left
    have hSeen : z ∈ ⋃ i, (a i).physicalPatch := hCover.symm ▸ ⟨hz,hSeam⟩
    obtain ⟨p,hp⟩ := mem_iUnion.mp hSeen
    let i : C := ⟨(a p).pose '' upperHalfSpace d,⟨p,rfl⟩⟩
    have hEq : e i '' upperHalfSpace d = (a p).pose '' upperHalfSpace d := he i
    have hFr : z ∈ frontier (e i '' upperHalfSpace d) := by
      rw [hEq]
      obtain ⟨v,_,rfl⟩ := hp
      exact hPlane _ v
    have hCoord := (frontier_physicalUpperSide (e i) z).mp hFr
    have hPos : resetFrameBasePoint (dropLast ((e i).symm z)) = (e i).symm z := by
      rw [resetFrameBasePoint_drop_eq_foot]
      change down ((e i).symm z) (((e i).symm z) (Fin.last d)) = (e i).symm z
      rw [hCoord]
      apply WithLp.ofLp_injective 2
      funext j
      refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp [down,dropLast]
    have hzBack : e i (resetFrameBasePoint (dropLast ((e i).symm z))) = z := by
      rw [hPos,(e i).apply_symm_apply]
    obtain ⟨U,hU,hOld,hHalf⟩ := hSide p
    obtain ⟨r,hr,hRU⟩ := Metric.isOpen_iff.mp hU z (hOld hp)
    have hGerm : signedGerm D (e i '' upperHalfSpace d) z := by
      refine ⟨r,hr,?_⟩
      ext y
      by_cases hY : y ∈ ball z r
      · simpa only [hEq,mem_inter_iff,hY,and_true,mem_physicalUpperSide] using hHalf y (hRU hY)
      · simp [hY]
    refine mem_iUnion.mpr ⟨i,dropLast ((e i).symm z),?_,hzBack⟩
    change e i (resetFrameBasePoint (dropLast ((e i).symm z))) ∈ W ∧
      signedGerm D (e i '' upperHalfSpace d) (e i (resetFrameBasePoint (dropLast ((e i).symm z))))
    rw [hzBack]
    exact ⟨hz.2,hGerm⟩
  · intro i v hv
    obtain ⟨r,hr,hg⟩ := hv.2
    refine ⟨r,hr,fun q hq => ?_⟩
    have hq' : e i q ∈ ball (e i (resetFrameBasePoint v)) r := by
      rwa [mem_ball,(e i).dist_eq]
    change D ∩ ball (e i (resetFrameBasePoint v)) r =
      (e i '' upperHalfSpace d) ∩ ball (e i (resetFrameBasePoint v)) r at hg
    have heq : e i q ∈ D ∩ ball (e i (resetFrameBasePoint v)) r ↔
        e i q ∈ (e i '' upperHalfSpace d) ∩ ball (e i (resetFrameBasePoint v)) r := by rw [hg]
    simpa only [mem_inter_iff,hq',and_true,mem_physicalUpperSide,(e i).symm_apply_apply] using heq
  · intro i v hv hz
    exact maximalFlatPatch_frontier_not_flat hW hv hz

/-- Local domain agreement preserves the signed flat germ. -/
theorem HasFlatGerm.of_local_agreement {d : ℕ} {D F V : Set (Ambient (d+1))}
    {x : Ambient (d+1)} (hF : HasFlatGerm F x)
    (hV : IsOpen V) (hx : x ∈ V) (hEq : D ∩ V = F ∩ V) : HasFlatGerm D x := by
  obtain ⟨e,hFr,r,hr,hg⟩ := hF
  obtain ⟨s,hs,hSub⟩ := Metric.isOpen_iff.mp hV x hx
  refine ⟨e,hFr,min r s,lt_min hr hs,?_⟩
  have hVr : ball x (min r s) ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hSub
  have hRr : ball x (min r s) ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  calc
    _ = (D ∩ V) ∩ ball x (min r s) := by rw [inter_assoc,inter_eq_self_of_subset_right hVr]
    _ = F ∩ ball x (min r s) := by rw [hEq,inter_assoc,inter_eq_self_of_subset_right hVr]
    _ = (F ∩ ball x r) ∩ ball x (min r s) := by rw [inter_assoc,inter_eq_self_of_subset_right hRr]
    _ = _ := by rw [hg,inter_assoc,inter_eq_self_of_subset_right hRr]

/-- An actual signed chart yields the physical flat germ at each marked
point. -/
theorem hasFlatGerm_of_signed_chart {d : ℕ} {D V : Set (Ambient (d+1))}
    {c : TiltedTerminalChart d} (hV : IsOpen V) (hPatch : c.physicalPatch ⊆ V)
    (hHalf : ∀ y ∈ V, y ∈ D ↔ 0 < (c.pose.symm y) (Fin.last d))
    {x : Ambient (d+1)} (hx : x ∈ c.physicalPatch) : HasFlatGerm D x := by
  refine ⟨c.pose,?_,?_⟩
  · obtain ⟨v,hv,rfl⟩ := hx
    rw [frontier_physicalUpperSide]
    change (c.pose.symm (c.pose (resetFrameBasePoint v))) (Fin.last d) = 0
    rw [c.pose.symm_apply_apply]
    simp [resetFrameBasePoint]
  · obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.mp hV x (hPatch hx)
    refine ⟨r,hr,?_⟩
    ext y
    by_cases hy : y ∈ ball x r
    · simpa only [mem_inter_iff,mem_physicalUpperSide,hy,and_true] using hHalf y (hSub hy)
    · simp [hy]

/-- A positive actual similarity preserves a locally flat oriented
boundary germ. -/
theorem HasFlatGerm.exitSimilarity_image {d : ℕ} {D : Set (Ambient (d+1))}
    {x : Ambient (d+1)} (h : HasFlatGerm D x) (a : Ambient (d+1)) {s : ℝ} (hs : 0 < s)
    (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) :
    HasFlatGerm (exitSimilarity a hs L '' D) (exitSimilarity a hs L x) := by
  obtain ⟨e,hFr,r,hr,hEq⟩ := h
  let E := exitSimilarity a hs L
  let O := e.toRealAffineIsometryEquiv.linearIsometryEquiv.trans L
  let e' := O.toIsometryEquiv.trans (IsometryEquiv.addLeft (E (e 0)))
  have hMap (y : Ambient (d+1)) : E (e y) = e' (s • y) := by
    have he := e.toRealAffineIsometryEquiv.map_vadd (0 : Ambient (d+1)) y
    change e (y + 0) = e.toRealAffineIsometryEquiv.linearIsometryEquiv y + e 0 at he
    simp only [add_zero] at he
    rw [he]
    change a + s • L (e.toRealAffineIsometryEquiv.linearIsometryEquiv y + e 0) =
      (a + s • L (e 0)) + L (e.toRealAffineIsometryEquiv.linearIsometryEquiv (s • y))
    simp only [map_add, map_smul, smul_add]
    abel
  have hS : (fun y : Ambient (d+1) => s • y) '' upperHalfSpace d = upperHalfSpace d := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change 0 < (s • z) (Fin.last d)
      rw [PiLp.smul_apply,smul_eq_mul]
      exact mul_pos hs hz
    · intro hy
      refine ⟨s⁻¹ • y,?_,?_⟩
      · change 0 < (s⁻¹ • y) (Fin.last d)
        rw [PiLp.smul_apply,smul_eq_mul]
        exact mul_pos (inv_pos.mpr hs) hy
      · change s • (s⁻¹ • y) = y
        rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hImage : E '' (e '' upperHalfSpace d) = e' '' upperHalfSpace d := by
    rw [image_image,funext hMap,← image_image,hS]
  have hFront : E x ∈ frontier (e' '' upperHalfSpace d) := by
    rw [← hImage,← E.image_frontier]
    exact mem_image_of_mem E hFr
  refine ⟨e',hFront,s*r,mul_pos hs hr,?_⟩
  change (E '' D) ∩ ball (E x) (s*r) = (e' '' upperHalfSpace d) ∩ ball (E x) (s*r)
  rw [← image_ball_exitSimilarity,← hImage]
  change (E '' D) ∩ (E '' ball x r) = (E '' (e '' upperHalfSpace d)) ∩ (E '' ball x r)
  rw [← Set.image_inter E.injective,← Set.image_inter E.injective,hEq]

end

end ABG5.HighSeedReference
