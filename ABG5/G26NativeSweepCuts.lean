module

public import ABG5.G26NativeRampRecords

/-! Literal codimension-two cuts over each native predecessor seam. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped InnerProductSpace

noncomputable section

def nativeCutShear {d : ℕ} (v : Ambient d) : (Ambient d × ℝ) ≃ₗ[ℝ] Ambient (d+1) :=
  ((LinearEquiv.prodComm ℝ (Ambient d) ℝ).trans
      (((LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ (Ambient d))
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v)).trans
          (LinearEquiv.prodComm ℝ ℝ (Ambient d)))).trans (splitLinear d).symm

private theorem nativeCutShear_apply {d : ℕ} (v u : Ambient d) (t : ℝ) :
    nativeCutShear v (u,t) = horizontalLayer t (u+t • v) := rfl

/-- Sweeping a native affine cut through any affine-amplitude segment
gives an actual affine cut with the same orthogonal codimension. -/
def TerminalAffineCut.affineSweep {d : ℕ} (C : TerminalAffineCut d) (c : Ambient d)
    (α β : ℝ) : TerminalAffineCut (d+1) where
  direction := (C.direction.prod ⊤).map (nativeCutShear (α • C.anchor)).toLinearMap
  anchor := horizontalLayer 0 (c+β • C.anchor)
  codim := by
    let T := nativeCutShear (α • C.anchor)
    let A := C.direction.prod (⊤ : Submodule ℝ ℝ)
    have hA : Module.finrank ℝ A = Module.finrank ℝ C.direction+1 := by
      rw [(Submodule.prodEquiv C.direction (⊤ : Submodule ℝ ℝ)).finrank_eq,
        Module.finrank_prod,finrank_top,Module.finrank_self]
    have hMap := LinearEquiv.finrank_map_eq T A
    have hNew := Submodule.finrank_add_finrank_orthogonal (A.map T.toLinearMap)
    have hOld := Submodule.finrank_add_finrank_orthogonal C.direction
    have hCut := C.codim
    have hDim := (splitLinear d).finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at hDim
    change 2 ≤ Module.finrank ℝ (A.map T.toLinearMap)ᗮ
    omega

/-- At every height, the physical sweep of a native seam lies in its
literal transported cut. This also includes the two ends of a branch. -/
theorem TerminalAffineCut.mem_affineSweep {d : ℕ} (C : TerminalAffineCut d) (c : Ambient d)
    (α β t : ℝ) {x : Ambient d} (hx : x ∈ C.points) :
    horizontalLayer t (c+(α*t+β) • x) ∈ (C.affineSweep c α β).points := by
  change horizontalLayer t (c+(α*t+β) • x) - horizontalLayer 0 (c+β • C.anchor) ∈
    (C.direction.prod ⊤).map (nativeCutShear (α • C.anchor)).toLinearMap
  refine Submodule.mem_map.mpr ⟨((α*t+β) • (x-C.anchor),t),
    ⟨C.direction.smul_mem _ hx,Submodule.mem_top⟩,?_⟩
  change nativeCutShear (α • C.anchor) ((α*t+β) • (x-C.anchor),t) = _
  rw [nativeCutShear_apply]
  apply (splitLinear d).injective
  rw [map_sub]
  have hSplit (y : ℝ) (v : Ambient d) : splitLinear d (horizontalLayer y v) = (v,y) :=
    Prod.ext (dropLast_horizontalLayer y v) (horizontalLayer_height y v)
  simp only [hSplit,Prod.mk_sub_mk,sub_zero]
  congr 1
  rw [smul_sub,smul_smul,mul_comm t α,add_smul (α*t) β C.anchor]
  abel

/-- Place one fixed prototype cut by the literal active old word. -/
def TerminalAffineCut.placedWordImage {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (C : TerminalAffineCut (d+1)) (G : ResetMotion (d+1) X J) (u : X)
    (h : ∀ j, 0 < G.ratio u j) (w : List J) : TerminalAffineCut (d+1) :=
  C.map ((G.wordTurn w).toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero (K := ℝ) (M := Ambient (d+1))
      (G.siteWidth u w) (G.positive_word_width u h w).ne')) (G.wordMap u w 0)

theorem TerminalAffineCut.points_placedWordImage {d : ℕ} {X J : Type*} [TopologicalSpace X]
    (C : TerminalAffineCut (d+1)) (G : ResetMotion (d+1) X J) (u : X)
    (h : ∀ j, 0 < G.ratio u j) (w : List J) :
    (C.placedWordImage G u h w).points = G.placedWord u h w '' C.points := by
  rw [placedWordImage,points_map]
  congr 1

/-- The actual affine cut attached to one ramp record and one inherited
native seam in old physical coordinates. -/
def G26NativeRampRecord.cut {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (q : G26NativeRampRecord G u l c m e N) (C : TerminalAffineCut (n+1)) (tip W : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    TerminalAffineCut (n+1+1) :=
  let j := q.1.2.1
  let Q := sweepSignedOrientation (σ j) (flip j)
  (C.map Q.toLinearEquiv 0).affineSweep (sweepPredecessorCenter (g26LatticeOrigin n) l j) W⁻¹ (-tip/W)

theorem G26NativeRampRecord.mem_cut {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (q : G26NativeRampRecord G u l c m e N) (C : TerminalAffineCut (n+1))
    {tip W : ℝ} (hl : 0 < l) (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (y : ℝ) {v : Ambient (n+1)} (hv : v ∈ C.points) :
    let j := q.1.2.1
    horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin n) l j +
      (l*((y-tip)/(W*l))) • sweepSignedOrientation (σ j) (flip j) v) ∈ (q.cut C tip W σ flip).points := by
  intro j
  let Q := sweepSignedOrientation (σ j) (flip j)
  let C' := C.map Q.toLinearEquiv 0
  have hv' : Q v ∈ C'.points := by
    change Q v ∈ (C.map Q.toLinearEquiv 0).points
    rw [TerminalAffineCut.points_map]
    exact ⟨v,hv,by simp only [zero_add,LinearIsometryEquiv.coe_toLinearEquiv]⟩
  have hScale : l*((y-tip)/(W*l)) = W⁻¹*y+(-tip/W) := by
    field_simp [hl.ne',hW.ne']
    ring
  rw [hScale]
  exact C'.mem_affineSweep _ W⁻¹ (-tip/W) y hv'

/-- Record a rising-ramp sweep of a true compact native seam in the
ball at its actual word and segment center. -/
theorem G26NativeRampRecord.mem_recording_ball {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (q : G26NativeRampRecord G u l c m e N)
    (t : (Σ a, Fin (N a)) → ℝ) {tip W D R : ℝ} (hl : 0 < l) (hW : 0 < W)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    {y : ℝ} (hy : y ∈ terminalRampBand tip W l (q.1.1.1 : ℕ))
    (ht : |y-t q.1.1| ≤ terminalBlockSide l e/2)
    {v : Ambient (n+1)} (hCenter : ‖G.wordMap u q.1.2.2 0‖ ≤ R)
    (hDist : dist v (G.wordMap u q.1.2.2 0) ≤ D*G.siteWidth u q.1.2.2) :
    let j := q.1.2.1
    horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin n) l j +
      (l*((y-tip)/(W*l))) • sweepSignedOrientation (σ j) (flip j) v) ∈
        ball (q.center t tip W σ flip) ((D+(1+R/W)/2+1)*terminalBlockSide l e) := by
  intro j
  let a := (q.1.1.1 : ℕ)
  let b := e-a
  have hIndex : a+b = e := Nat.add_sub_of_le (Fin.is_le q.1.1.1)
  have ht' : |y-t q.1.1| ≤ terminalBlockSide l (a+b)/2 := hIndex.symm ▸ ht
  have hRadius : dist v (G.wordMap u q.1.2.2 0) ≤ D*resetOctadicSide b :=
    hDist.trans (mul_le_mul_of_nonneg_left q.2.2.2 hD)
  have hh := g26_ramp_point_in_native_recording_ball hl hW hD hR hy ht'
    (sweepPredecessorCenter (g26LatticeOrigin n) l j) (G.wordMap u q.1.2.2 0) v
    hCenter hRadius (sweepSignedOrientation (σ j) (flip j))
  have he : (q.1.1.1:ℕ)+b = e := hIndex
  rw [he] at hh
  exact hh

/-- Reflection of the transverse sweep coordinate, preserving the
predecessor coordinates and all recording radii. -/
def nativeRampReflection (d : ℕ) : Ambient (d+1) ≃ᵢ Ambient (d+1) :=
  (LinearIsometryEquiv.piLpCongrRight 2
    (Fin.lastCases (LinearIsometryEquiv.neg ℝ) (fun _ : Fin d ↦ LinearIsometryEquiv.refl ℝ ℝ))).toIsometryEquiv

@[simp] theorem nativeRampReflection_horizontalLayer {d : ℕ} (y : ℝ) (v : Ambient d) :
    nativeRampReflection d (horizontalLayer y v) = horizontalLayer (-y) v := by
  apply WithLp.ofLp_injective 2
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
    simp [nativeRampReflection,horizontalLayer,LinearIsometryEquiv.piLpCongrRight_apply]

/-- The falling-ramp record is the reflected rising-ramp record at the
negative of the upper tip, with its genuine cut and its actual ball. -/
theorem G26NativeRampRecord.mem_falling_record {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (q : G26NativeRampRecord G u l c m e N) (C : TerminalAffineCut (n+1))
    (t : (Σ a, Fin (N a)) → ℝ) {tip W D R : ℝ} (hl : 0 < l) (hW : 0 < W)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    {y : ℝ} (hy : -y ∈ terminalRampBand (-tip) W l (q.1.1.1 : ℕ))
    (ht : |-y-t q.1.1| ≤ terminalBlockSide l e/2)
    {v : Ambient (n+1)} (hv : v ∈ C.points) (hCenter : ‖G.wordMap u q.1.2.2 0‖ ≤ R)
    (hDist : dist v (G.wordMap u q.1.2.2 0) ≤ D*G.siteWidth u q.1.2.2) :
    let j := q.1.2.1
    let J := nativeRampReflection (n+1)
    horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin n) l j +
      (l*((tip-y)/(W*l))) • sweepSignedOrientation (σ j) (flip j) v) ∈
        ((q.cut C (-tip) W σ flip).isometricImage J).points ∩
          ball (J (q.center t (-tip) W σ flip)) ((D+(1+R/W)/2+1)*terminalBlockSide l e) := by
  intro j J
  have hAff : -y- -tip = tip-y := by ring
  let z := horizontalLayer (-y) (sweepPredecessorCenter (g26LatticeOrigin n) l j +
    (l*((tip-y)/(W*l))) • sweepSignedOrientation (σ j) (flip j) v)
  have hCut := q.mem_cut C hl hW σ flip (-y) hv (tip := -tip)
  have hBall := q.mem_recording_ball t hl hW hD hR σ flip hy ht hCenter hDist
  rw [hAff] at hCut hBall
  have hJ : J z = horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin n) l j +
      (l*((tip-y)/(W*l))) • sweepSignedOrientation (σ j) (flip j) v) := by
    change nativeRampReflection (n+1) z = _
    simp [z]
  rw [← hJ]
  refine ⟨?_,?_⟩
  · rw [TerminalAffineCut.points_isometricImage]
    exact mem_image_of_mem J hCut
  · rw [mem_ball,J.dist_eq]
    exact mem_ball.mp hBall

/-- Reflecting recording balls preserves the same levelwise overlap. -/
theorem recording_overlap_nativeRampReflection {d : ℕ} {I : Type*}
    (c : I → Ambient (d+1)) (r : ℝ) (Q : ℕ)
    (hQ : ∀ x, ({i : I | x ∈ ball (c i) r} : Set I).ncard ≤ Q) :
    ∀ x, ({i : I | x ∈ ball (nativeRampReflection d (c i)) r} : Set I).ncard ≤ Q := by
  intro x
  let J := nativeRampReflection d
  have hSet : {i : I | x ∈ ball (J (c i)) r} = {i : I | J.symm x ∈ ball (c i) r} := by
    ext i
    change dist x (J (c i)) < r ↔ dist (J.symm x) (c i) < r
    rw [← J.dist_eq (J.symm x) (c i),J.apply_symm_apply]
  change {i : I | x ∈ ball (J (c i)) r}.ncard ≤ Q
  rw [hSet]
  exact hQ _

end

end ABG5
