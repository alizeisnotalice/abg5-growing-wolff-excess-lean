module

public import ABG5.G26ActualSweepSlice
public import ABG5.FiniteAffineSet

/-! The signed affine test of each native face on an actual sweep branch. -/

@[expose] public section

namespace ABG5

open Harmonic Set

noncomputable section

/-- Under a positive affine slice scale, the old native affine half-space
test becomes the stated affine functional in the physical swept space. -/
theorem g26NativeSweptFace_affine_test
    {d : ℕ} (L : Ambient d →L[ℝ] ℝ) (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (c w v : Ambient d) {l p α β : ℝ} (hl : 0 < l) (hp : 0 < p)
    (x : Ambient (d+1))
    (hBranch : p = α*x (Fin.last d)+β)
    (hLift : dropLast x = exitSimilarity c (mul_pos hl hp) Q w) :
    let A := L.comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let M := A.comp (finiteAffineDrop d)-(l*α*L v) • EuclideanSpace.proj (Fin.last d)
    let level := A c+l*β*L v
    M x-level = (l*p)*L (w-v) := by
  intro A M level
  change L (Q.symm (dropLast x))-(l*α*L v)*x (Fin.last d) -
    (L (Q.symm c)+l*β*L v) = (l*p)*L (w-v)
  rw [hLift,exitSimilarity_apply,map_add,map_smul,Q.symm_apply_apply,map_add,map_smul,map_sub]
  rw [hBranch]
  change L (Q.symm c)+l*(α*x (Fin.last d)+β)*L w-(l*α*L v)*x (Fin.last d)-
    (L (Q.symm c)+l*β*L v) = l*(α*x (Fin.last d)+β)*(L w-L v)
  ring

/-- The transported affine support plane is genuine whenever the native
face has a nonzero normal. Restriction to transverse coordinate zero
recovers the native linear functional in the signed coordinates. -/
theorem g26NativeSweptFace_normal_ne_zero
    {d : ℕ} {L : Ambient d →L[ℝ] ℝ} (hL : L ≠ 0)
    (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) (v : Ambient d) (l α : ℝ) :
    let A := L.comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let M := A.comp (finiteAffineDrop d)-(l*α*L v) • EuclideanSpace.proj (Fin.last d)
    M ≠ 0 := by
  intro A M hM
  apply hL
  apply ContinuousLinearMap.ext
  intro w
  have h := DFunLike.congr_fun hM (horizontalLayer 0 (Q w))
  change L (Q.symm (dropLast (horizontalLayer 0 (Q w)))) -
    (l*α*L v)*(horizontalLayer 0 (Q w)) (Fin.last d) = 0 at h
  have hDrop : dropLast (horizontalLayer 0 (Q w)) = Q w := dropLast_horizontalLayer _ _
  rw [hDrop,Q.symm_apply_apply,horizontalLayer_height,mul_zero,sub_zero] at h
  exact h

/-- Pulling a displacement back through a positive affine-amplitude
branch loses only its physical amplitude and the absolute slope factor.
The radius bound on the old comparison point is independent of depth. -/
theorem g26NativeSweptFace_old_dist_le
    {d : ℕ} (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) (c u v : Ambient d)
    {l α β : ℝ} (x y : Ambient (d+1))
    (hxPos : 0 < l*(α*x (Fin.last d)+β))
    (hx : dropLast x = c+(l*(α*x (Fin.last d)+β)) • Q u)
    (hy : dropLast y = c+(l*(α*y (Fin.last d)+β)) • Q v) :
    (l*(α*x (Fin.last d)+β))*dist u v ≤ (1+|l*α| * ‖v‖)*dist x y := by
  let tx := l*(α*x (Fin.last d)+β)
  let ty := l*(α*y (Fin.last d)+β)
  change tx*dist u v ≤ _
  have hDiff : tx • (Q u-Q v) = (dropLast x-dropLast y)-(tx-ty) • Q v := by
    rw [hx,hy]
    change tx • (Q u-Q v) = (c+tx • Q u-(c+ty • Q v))-(tx-ty) • Q v
    rw [smul_sub,sub_smul]
    abel
  have hScale : |tx-ty| ≤ |l*α| * dist x y := by
    have hAffine : tx-ty = (l*α)*(x (Fin.last d)-y (Fin.last d)) := by
      dsimp [tx,ty]
      ring
    rw [hAffine,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.dist_eq] using PiLp.dist_apply_le x y (Fin.last d)
  calc
    tx*dist u v = ‖tx • (Q u-Q v)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hxPos,← dist_eq_norm,Q.dist_map]
    _ ≤ dist (dropLast x) (dropLast y)+|tx-ty| * ‖v‖ := by
      rw [hDiff,dist_eq_norm]
      simpa only [norm_smul,Real.norm_eq_abs,Q.norm_map] using
        norm_sub_le (dropLast x-dropLast y) ((tx-ty) • Q v)
    _ ≤ (1+|l*α| * ‖v‖)*dist x y := by
      calc
        _ ≤ dist x y+(|l*α| * dist x y)*‖v‖ := add_le_add (dropLast_dist_le x y)
          (mul_le_mul_of_nonneg_right hScale (norm_nonneg v))
        _ = _ := by ring

/-- A sign test on a retained old facet gives the exact sign test in its
physical microcell. A rising ramp, middle segment or falling ramp is used
through its own affine amplitude relation. -/
theorem g26FrozenMicrocell_native_face_test
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i)
    (L : Ambient (n+1) →L[ℝ] ℝ) (w v : Ambient (n+1)) {α β : ℝ} :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let p := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    let Q := sweepSignedOrientation (σ i) (flip i)
    let A := L.comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let M := A.comp (finiteAffineDrop (n+1))-(l*α*L v) • EuclideanSpace.proj (Fin.last (n+1))
    let level := A (F.centers i)+l*β*L v
    ∀ hp : 0 < p, p = α*x (Fin.last (n+1))+β →
      dropLast x = exitSimilarity (F.centers i) (mul_pos hl hp) Q w →
      (w ∈ G.widthCutoff u m ↔ 0 < L (w-v)) →
      (x ∈ F.domain ↔ 0 < M x-level) := by
  intro F p Q A M level hp hBranch hLift hFace
  have hEq := g26FrozenMicrocell_exact_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip i x hx hp
  let E := exitSimilarity (F.centers i) (mul_pos hl hp) Q
  change (x ∈ F.domain ↔ dropLast x ∈ E '' G.widthCutoff u m) at hEq
  rw [hEq,hLift,E.injective.mem_set_image,hFace]
  have h := g26NativeSweptFace_affine_test L Q (F.centers i) w v hl hp x hBranch hLift
  change M x-level = _ at h
  rw [h,mul_pos_iff_of_pos_left (mul_pos hl hp)]

/-- The old local chart window lifts to an open physical window on each
open positive-amplitude branch of an actual microcell. Its physical
phase is precisely the lifted affine sign test throughout that window. -/
theorem g26FrozenMicrocell_native_face_window
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c)
    (L : Ambient (n+1) →L[ℝ] ℝ) (v : Ambient (n+1))
    {U : Set (Ambient (n+1))} (hU : IsOpen U)
    (hFace : ∀ w ∈ U, w ∈ G.widthCutoff u m ↔ 0 < L (w-v))
    {I : Set ℝ} (hI : IsOpen I) {α β : ℝ} :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let Q := sweepSignedOrientation (σ i) (flip i)
    let A := L.comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let M := A.comp (finiteAffineDrop (n+1))-(l*α*L v) • EuclideanSpace.proj (Fin.last (n+1))
    let level := A (F.centers i)+l*β*L v
    let old (x : Ambient (n+1+1)) :=
      (l*(α*x (Fin.last (n+1))+β))⁻¹ • Q.symm (dropLast x-F.centers i)
    let V := {x : Ambient (n+1+1) | x (Fin.last (n+1)) ∈ I ∧
      dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i ∧ old x ∈ U}
    (∀ y ∈ I, 0 < α*y+β ∧ capAmplitude F.lo F.hi F.width y = α*y+β) →
    IsOpen V ∧ ∀ x ∈ V, x ∈ F.domain ↔ 0 < M x-level := by
  intro F Q A M level old V hBranch
  let H (x : Ambient (n+1+1)) := x (Fin.last (n+1))
  have hH : Continuous H := PiLp.continuous_apply 2 _ _
  let S := H ⁻¹' I ∩ (dropLast ∘ dropLast) ⁻¹' sweepMicrocell (g26LatticeOrigin n) l i
  have hS : IsOpen S := (hI.preimage hH).inter
    ((isOpen_sweepMicrocell _ _ _).preimage ((continuous_dropLast n).comp (continuous_dropLast (n+1))))
  have hDen : Continuous fun x : Ambient (n+1+1) ↦ l*(α*H x+β) :=
    continuous_const.mul ((continuous_const.mul hH).add continuous_const)
  have hNonzero : ∀ x ∈ S, l*(α*H x+β) ≠ 0 := fun x hx ↦
    (mul_pos hl (hBranch (H x) hx.1).1).ne'
  have hOld : ContinuousOn old S := (hDen.continuousOn.inv₀ hNonzero).smul
    (Q.symm.continuous.comp ((continuous_dropLast (n+1)).sub continuous_const)).continuousOn
  have hV : V = S ∩ old ⁻¹' U := Set.ext fun _ ↦ and_assoc.symm
  refine ⟨hV ▸ hOld.isOpen_inter_preimage hS hU,?_⟩
  intro x hx
  have h := hBranch (H x) hx.1
  have hp : 0 < capAmplitude F.lo F.hi F.width (H x) := h.2.symm ▸ h.1
  have hLift : dropLast x = exitSimilarity (F.centers i) (mul_pos hl hp) Q (old x) := by
    rw [exitSimilarity_apply]
    change dropLast x = F.centers i + (l*capAmplitude F.lo F.hi F.width (H x)) •
      Q ((l*(α*H x+β))⁻¹ • Q.symm (dropLast x-F.centers i))
    rw [h.2,map_smul,Q.apply_symm_apply,smul_smul,mul_inv_cancel₀ (mul_pos hl h.1).ne',one_smul]
    abel
  exact g26FrozenMicrocell_native_face_test G u P hK hb hb₁ hn m hl c hW σ flip i x
    hx.2.1 L (old x) v hp h.2 hLift (hFace _ hx.2.2)

end

end ABG5
