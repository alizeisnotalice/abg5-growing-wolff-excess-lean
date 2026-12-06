module

public import ABG5.InitialFramePlanarMass

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

set_option maxHeartbeats 1200000

/-- Fixed geometric data of the prototype before attenuation. The terminal
sites can be countably many. Each lies near one of finitely many marked
affine edges, with distance controlled by its terminal side. -/
structure FixedTerminalPrototype (d : ℕ) (Sites Edges : Type*) (L : ℝ) where
  support : Sites → Set (Ambient (d+1))
  side : Sites → ℝ
  direction : Edges → Submodule ℝ (Ambient (d+1))
  anchor : Edges → Ambient (d+1)
  codim : ∀ j, 2 ≤ Module.finrank ℝ (direction j)ᗮ
  inside : ∀ i, support i ⊆ frameCylinder (initialRootBox d)
  near_edge : ∀ i z, z ∈ support i → ∃ j q, q-anchor j ∈ direction j ∧ dist z q < L*side i

def centralAttenuationPlacement (x : ℝ) (z : Ambient (d+1)) : Ambient (d+1) :=
  horizontalLayer 0 (WithLp.toLp 2 fun _ => initialFrameOffset x) + x • z

/-- A zero-amplitude prototype has no active terminal supports. -/
def centralPrototypeSmallSupports {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype d Sites Edges L) (x u : ℝ) : Set (Ambient (d+1)) :=
  if 0 < x then
    ⋃ i : {i // x*P.side i ≤ u}, centralAttenuationPlacement x '' P.support i.val
  else ∅

@[simp] theorem centralPrototypeSmallSupports_zero {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype d Sites Edges L) (u : ℝ) :
    centralPrototypeSmallSupports P 0 u = ∅ := by simp [centralPrototypeSmallSupports]

theorem centralPrototypeSmallSupports_subset {Sites Edges : Type*} {L : ℝ}
    (P : FixedTerminalPrototype d Sites Edges L) (x u : ℝ) :
    centralPrototypeSmallSupports P x u ⊆ frameCylinder (initialCenterBox x d) := by
  by_cases hx : 0 < x
  · rw [centralPrototypeSmallSupports, ite_eq_left hx]
    rintro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := hi
    have hpRoot := P.inside i.val hp
    intro j
    have hpj := hpRoot j
    change 0 < p j.castSucc ∧ p j.castSucc < 0+1 at hpj
    simp only [zero_add] at hpj
    change initialFrameOffset x < (centralAttenuationPlacement x p) j.castSucc ∧
      (centralAttenuationPlacement x p) j.castSucc < initialFrameOffset x+x
    simp only [centralAttenuationPlacement, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      horizontalLayer, Fin.snoc_castSucc]
    constructor
    · linarith [mul_pos hx hpj.1]
    · linarith [mul_lt_mul_of_pos_left hpj.2 hx]
  · rw [centralPrototypeSmallSupports, ite_eq_right hx]
    exact empty_subset _

theorem initialCenterBox_pitch (x : ℝ) : pitch (initialCenterBox x (n+1)) = x :=
  Finset.inf'_eq_of_forall _ _ (fun _ _ => rfl)

/-- The terminal-site estimate is for the actual surrounding domain.
The scaled prototype enters only through its physical supports and
literal affine edge cover. -/
theorem uniform_centralPrototype_planar_tail {K M τ η L : ℝ}
    {Sites Edges : Type*} [Fintype Edges] (P : FixedTerminalPrototype (n+1) Sites Edges L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hL : 0 < L) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        {x u : ℝ} (_hx : 0 < x) (_hu : 0 < u)
        (_hHeight : FrameHeightEnvelope D η (initialCenterBox x (n+1))),
        planarEntranceMeasure hD (centralPrototypeSmallSupports P x u) ≤
          ENNReal.ofReal (C*(u/x)^γ)*
            planarEntranceMeasure hD (frameCylinder (initialCenterBox x (n+1))) := by
  obtain ⟨C, γ, hC, hγ, hTail⟩ :=
    uniform_frameCylinder_affine_tail (n := n) Edges hK hM hτ hτK hη hL
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro D hD shape x u hx hu hHeight
  refine hTail hD shape (initialCenterBox x (n+1)) hx (fun _ => rfl) hHeight
    (centralPrototypeSmallSupports P x u) hu (centralPrototypeSmallSupports_subset P x u)
    P.direction (fun j => centralAttenuationPlacement x (P.anchor j)) P.codim ?_
  intro y hy
  rw [centralPrototypeSmallSupports, ite_eq_left hx] at hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨z, hz, rfl⟩ := hi
  obtain ⟨j, q, hq, hDist⟩ := P.near_edge i.val z hz
  have hScaled : centralAttenuationPlacement x q - centralAttenuationPlacement x (P.anchor j) ∈
      P.direction j := by
    unfold centralAttenuationPlacement
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    exact (P.direction j).smul_mem x hq
  refine ⟨j, ?_⟩
  have hMem : centralAttenuationPlacement x q ∈
      {p | p - centralAttenuationPlacement x (P.anchor j) ∈ P.direction j} := hScaled
  apply (infDist_le_dist_of_mem hMem).trans_lt
  calc
    _ = x * dist z q := by
      rw [centralAttenuationPlacement, centralAttenuationPlacement, dist_add_left, dist_smul₀,
        Real.norm_eq_abs, abs_of_pos hx]
    _ < x*(L*P.side i.val) := mul_lt_mul_of_pos_left hDist hx
    _ ≤ L*u := by
      rw [show x*(L*P.side i.val) = L*(x*P.side i.val) by ring]
      exact mul_le_mul_of_nonneg_left i.property hL.le

end

end ABG5
