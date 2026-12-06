module

public import ABG5.G26PhysicalSlicePacking

/-! Actual activated-word centers on the separated ramp recordings. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- A retained predecessor word, its actual microcell, and its transverse
recording segment. At effective level `e`, the segment age `a` forces
the old width bin to be `e-a`. -/
def G26NativeRampRecord {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (l c : ℝ) (m e : ℕ) (N : Fin (e+1) → ℕ) :=
  {q : (Σ a, Fin (N a)) × (g26CellIndices n l c) × List J //
    resetOctadicSide m ≤ G.siteWidth u q.2.2 ∧
      resetOctadicSide (e-(q.1.1:ℕ)+1) < G.siteWidth u q.2.2 ∧
      G.siteWidth u q.2.2 ≤ resetOctadicSide (e-(q.1.1:ℕ))}

instance {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (l c : ℝ) (m e : ℕ) (N : Fin (e+1) → ℕ) :
    Finite (G26NativeRampRecord G u l c m e N) := by
  let A := {v : List J | resetOctadicSide m ≤ G.siteWidth u v}
  have hA : A.Finite := G.finite_widthCutoff_words u m
  let _ : Finite A := hA.to_subtype
  let f (q : G26NativeRampRecord G u l c m e N) :
      (Σ a, Fin (N a)) × (g26CellIndices n l c) × A := ⟨q.1.1,q.1.2.1,⟨q.1.2.2,q.2.1⟩⟩
  refine Finite.of_injective f fun p q h ↦ Subtype.ext ?_
  have hSeg := congrArg Prod.fst h
  have hCell := congrArg (fun t ↦ t.2.1) h
  have hWord := congrArg (fun t ↦ (t.2.2 : List J)) h
  exact Prod.ext hSeg (Prod.ext hCell hWord)

/-- Literal physical native word center in the ramp slice of its
recorded midpoint. -/
def G26NativeRampRecord.center {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (t : (Σ a, Fin (N a)) → ℝ) (tip W : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (q : G26NativeRampRecord G u l c m e N) : Ambient (n+1+1) :=
  let j := q.1.2.1
  horizontalLayer (t q.1.1) (sweepPredecessorCenter (g26LatticeOrigin n) l j +
    (l*((t q.1.1-tip)/(W*l))) • sweepSignedOrientation (σ j) (flip j) (G.wordMap u q.1.2.2 0))

/-- The records centered at actual retained words have a uniform
enlarged-ball overlap at each effective level of the rising ramp. A
fixed number of native edge types can be recorded at each such center. -/
theorem exists_g26_native_ramp_record_overlap {n : ℕ} {X J Edge : Type*} [TopologicalSpace X] [Fintype Edge]
    (G : ResetMotion (n+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hn : 0 < n) (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP ⊆
      resetDoublePyramid (sweepUnitBase n) bP)
    (hDis : Pairwise fun j k ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP)
      (G.placedWord u h [k] '' resetDoublePyramid (sweepUnitBase n) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase n) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {tip W l : ℝ} (hl : 0 < l) (hW : (8:ℝ)/7 ≤ W) (c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    ∃ Q : ℕ, ∀ e, ∃ (N : Fin (e+1) → ℕ) (t : (Σ a, Fin (N a)) → ℝ),
      (∀ a : Fin (e+1), ∀ y ∈ terminalRampBand tip W l (a : ℕ),
        ∃ j : Fin (N a), |y-t ⟨a,j⟩| ≤ terminalBlockSide l e/2) ∧
      (∀ j : (Σ a, Fin (N a)), t j ∈ terminalRampBand tip W l (j.1 : ℕ)) ∧
      ∀ m x, ({q : G26NativeRampRecord G u l c m e N × Edge |
        x ∈ ball (q.1.center t tip W σ flip) (R*terminalBlockSide l e)} : Set _).ncard ≤
        Q*Fintype.card Edge := by
  let δ := min 1 bP/4/64
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hW' : 0 < W := by linarith
  obtain ⟨Q,hMesh⟩ := exists_g26_global_ramp_overlap (tip := tip) hl hW hδ hR (n+1)
  refine ⟨Q,fun e ↦ ?_⟩
  obtain ⟨N,t,hCover,hIn,hOvl⟩ := hMesh e
  refine ⟨N,t,hCover,hIn,fun m ↦ ?_⟩
  let F := G26NativeRampRecord G u l c m e N
  let _ : Fintype F := Fintype.ofFinite F
  let index (q : F) := q.1.1
  let oldCenter (q : F) := dropLast (q.center t tip W σ flip)
  have hSep (i j : F) (hne : i ≠ j) (hSame : index i = index j) :
      δ*terminalBlockSide l e ≤ dist (oldCenter i) (oldCenter j) := by
    let a := (i.1.1.1 : ℕ)
    let p := (t (index i)-tip)/(W*l)
    have hp := (mem_terminalRampBand_iff hl hW' a).mp (hIn (index i))
    have hp' : 0 < p := (resetOctadicSide_pos _).trans hp.1
    have hp₁ : p ≤ 1 := hp.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hjAge : (j.1.1.1:ℕ) = a := congrArg (fun s ↦ (s.1:ℕ)) hSame.symm
    have hjBin : resetOctadicSide (e-a+1) < G.siteWidth u j.1.2.2 ∧
        G.siteWidth u j.1.2.2 ≤ resetOctadicSide (e-a) := by
      simpa [hjAge] using j.2.2
    have hPair : i.1.2 ≠ j.1.2 := fun h ↦ hne (Subtype.ext (Prod.ext hSame h))
    have hh := g26_actual_slice_word_centers_separated G u h hn hq hbP hPiece hInside hDis hFlat
      hl hp' hp₁ hp.1.le c σ flip i.1.2.1 j.1.2.1 i.1.2.2 j.1.2.2 i.2.2 hjBin hPair
    have he : a+(e-a) = e := Nat.add_sub_of_le (Fin.is_le i.1.1.1)
    rw [he] at hh
    have hDrop (q : F) : oldCenter q = sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1 +
        (l*((t (index q)-tip)/(W*l))) •
          sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1) (G.wordMap u q.1.2.2 0) :=
      dropLast_horizontalLayer _ _
    rw [hDrop,hDrop,← hSame]
    simpa only [exitSimilarity_apply] using hh
  have hCenter (q : F) : horizontalLayer (t (index q)) (oldCenter q) = q.center t tip W σ flip := by
    unfold oldCenter G26NativeRampRecord.center
    rw [show dropLast (horizontalLayer (t (index q)) _) = _ from dropLast_horizontalLayer _ _]
  have hBall (x : Ambient (n+1+1)) :
      ({q : F | x ∈ ball (q.center t tip W σ flip) (R*terminalBlockSide l e)} : Set F).ncard ≤ Q := by
    simpa only [hCenter] using hOvl index oldCenter hSep x
  exact recording_overlap_with_edge_types (fun q : F ↦ q.center t tip W σ flip) _ Q hBall

end

end ABG5
