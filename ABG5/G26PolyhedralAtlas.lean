module

public import ABG5.G26AffineCutoff
public import ABG5.PolyhedralTerminalAtlas

/-! The finite Boolean descriptions of the physical G26 cutoffs supply
the explicit affine tests for their true terminal frontier atlases. -/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic Metric Set

/-- Extract an actual finite list of affine sign tests. No tests are added
by complementation, and a binary operation concatenates its two lists. -/
theorem FiniteAffineSet.exists_terminalSignRealization {d : ℕ} {D : Set (Ambient d)}
    (hD : FiniteAffineSet D) :
    ∃ m : ℕ, ∃ T : Fin m → TerminalAffineTest d, TerminalSignRealization T D := by
  induction hD with
  | empty => exact ⟨0, Fin.elim0, fun _ _ _ => Iff.rfl⟩
  | sublevel L t =>
      refine ⟨1, fun _ => ⟨L, t⟩, fun x y h => ?_⟩
      have hxy := h 0
      change compare (L x - t) 0 = compare (L y - t) 0 at hxy
      change L x < t ↔ L y < t
      simpa only [compare_lt_iff_lt, sub_neg] using
        (show compare (L x - t) 0 = .lt ↔ compare (L y - t) 0 = .lt by rw [hxy])
  | compl _ ih =>
      obtain ⟨m, T, hT⟩ := ih
      exact ⟨m, T, fun x y h => not_congr (hT x y h)⟩
  | union _ _ ih₁ ih₂ =>
      obtain ⟨m, S, hS⟩ := ih₁
      obtain ⟨n, T, hT⟩ := ih₂
      refine ⟨m+n, Fin.addCases S T, fun x y h => or_congr (hS x y ?_) (hT x y ?_)⟩
      · intro i
        simpa using h (Fin.castAdd n i)
      · intro i
        simpa using h (Fin.natAdd m i)
  | inter _ _ ih₁ ih₂ =>
      obtain ⟨m, S, hS⟩ := ih₁
      obtain ⟨n, T, hT⟩ := ih₂
      refine ⟨m+n, Fin.addCases S T, fun x y h => and_congr (hS x y ?_) (hT x y ?_)⟩
      · intro i
        simpa using h (Fin.castAdd n i)
      · intro i
        simpa using h (Fin.natAdd m i)

/-- For any open, exterior-corkscrew G26 fluid with a finite affine
description, construct the charts and their actual codimension-two seams.
The fluid may be globally unbounded. -/
theorem FiniteAffineSet.exists_tiltedTerminal_atlas {n : ℕ} (hn : 0 < n)
    {D W : Set (Ambient (n+1))} (hAffine : FiniteAffineSet D)
    (hD : IsOpen D) (hC : HasExteriorCorkscrews D) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) :
    ∃ m : ℕ, ∃ T : Fin m → TerminalAffineTest (n+1),
      ∃ c : TerminalFacetIndex T D W → TiltedTerminalChart n,
        (∀ p, Bornology.IsBounded (c p).patch) ∧
        (∀ p, (c p).physicalPatch = {z ∈ W | ∀ i, (T i).sign z = p.1 i}) ∧
        Pairwise (fun p q => Disjoint (c p).physicalPatch (c q).physicalPatch) ∧
        (⋃ p, (c p).physicalPatch) = (frontier D ∩ W) \ ⋃ j, (terminalSeam T j).points ∧
        (∀ p, ∃ V : Set (Ambient (n+1)), IsOpen V ∧ (c p).physicalPatch ⊆ V ∧
          ∀ y ∈ V, (y ∈ D ↔ 0 < ((c p).pose.symm y) (Fin.last n))) := by
  obtain ⟨m, T, hT⟩ := hAffine.exists_terminalSignRealization
  exact ⟨m, T, ABG5.exists_tiltedTerminal_atlas hn hT hD hC hW hWb⟩


/-- A common signed open neighborhood supplies the inward germs consumed
by the existing normalized placement lemmas. -/
theorem TiltedTerminalChart.insidePositive_of_open_neighborhood {d : ℕ}
    {c : TiltedTerminalChart d} {D V : Set (Ambient (d+1))}
    (hV : IsOpen V) (hPatch : c.physicalPatch ⊆ V)
    (hHalf : ∀ y ∈ V, y ∈ D ↔ 0 < (c.pose.symm y) (Fin.last d)) :
    c.InsidePositive D := by
  intro v hv
  have hOpen : IsOpen (c.pose ⁻¹' V) := hV.preimage c.pose.continuous
  have hBase : resetFrameBasePoint v ∈ c.pose ⁻¹' V := hPatch ⟨v, hv, rfl⟩
  obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp hOpen _ hBase
  refine ⟨r, hr, fun z hz => ?_⟩
  simpa only [c.pose.symm_apply_apply] using hHalf (c.pose z) (hR hz)

/-- The actual witnessed G26 sweep admits complete finite terminal
marking in every open bounded window. The common ramp threshold and phase
constant precede the cutoff, pitch, signs, and observation window. -/
theorem exists_g26_witnessed_terminal_atlas
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n)
    (hBase : FiniteAffineSet G.base) (hProto : FiniteAffineSet G.prototype) :
    ∃ (W₀ U : ℝ) (hW₀ : 0 < W₀), 3 ≤ U ∧
      ∀ (m : ℕ) {l c W : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4)
        (hW : W₀ ≤ W)
        (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l c → Fin n → Bool)
        (V : Set (Ambient (n+1+1))), IsOpen V → Bornology.IsBounded V →
        let D := (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c
          (hW₀.trans_le hW) σ flip).withG26Witness l c
        UniformPhaseModel D U ∧
        ∃ k : ℕ, ∃ T : Fin k → TerminalAffineTest (n+1+1),
          ∃ chart : TerminalFacetIndex T D V → TiltedTerminalChart (n+1),
            (∀ p, Bornology.IsBounded (chart p).patch) ∧
            (∀ p, (chart p).InsidePositive D) ∧
            Pairwise (fun p q => Disjoint (chart p).physicalPatch (chart q).physicalPatch) ∧
            (⋃ p, (chart p).physicalPatch) = (frontier D ∩ V) \ ⋃ j, (terminalSeam T j).points := by
  obtain ⟨W₀,U,hW₀,hU,hPhases⟩ := exists_g26_witnessed_frozen_uniform G u P hK hb hb₁ hn
  refine ⟨W₀,U,hW₀,hU,?_⟩
  intro m l c W hl hlc hc hW σ flip V hV hVb D
  obtain ⟨hClear,_⟩ := g26WitnessCenter_clearance n hl hlc hc
  have hModel : UniformPhaseModel D U := by
    apply hPhases m hl c hW σ flip (g26WitnessCenter n c)
      (show (1/2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num,by norm_num⟩)
    linarith
  have hAffine : FiniteAffineSet D := g26FrozenMicrocell_affine_witnessed G u P
    (by linarith) hb hb₁ hn m hl c (hW₀.trans_le hW) σ flip hBase hProto
  have hC : HasExteriorCorkscrews D :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (by positivity) hModel.corkscrews
  obtain ⟨k,T,chart,hbChart,_,hDis,hCover,hSide⟩ :=
    hAffine.exists_tiltedTerminal_atlas (Nat.succ_pos n) hModel.isOpen hC hV hVb
  refine ⟨hModel,k,T,chart,hbChart,?_ ,hDis,hCover⟩
  intro p
  obtain ⟨S,hS,hPatch,hHalf⟩ := hSide p
  exact (chart p).insidePositive_of_open_neighborhood hS hPatch hHalf

end

end ABG5
