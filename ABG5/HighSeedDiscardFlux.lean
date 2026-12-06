module

public import ABG5.HighSeedDiscardGeometry

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

abbrev InitialWall := Fin 2 × Bool

def initialRetainedCell (i : InitialCell l c) (u : ℝ) : Set (Ambient 3) :=
  {z | ∀ k : Fin 2, u*l ≤ pyramidWallGap (initialCenter i) l k z}

def initialDiscard (F : Set (Ambient 3)) (l c w u : ℝ) : Set (Ambient 3) :=
  doublePyramidRoot F 0 1 (1/4) ∩
    (pyramidWallStrip 0 1 w ∪ (⋃ i : InitialCell l c, initialRetainedCell i u)ᶜ)

theorem initialCenter_separated (hl : 0 < l) (i j : InitialCell l c) (hij : i ≠ j) :
    l ≤ dist (initialCenter i) (initialCenter j) := by
  classical
  have h : ¬ ∀ k, i.val k = j.val k := fun h => hij (Subtype.ext (funext h))
  obtain ⟨k,hk⟩ := not_forall.mp h
  have hd := PiLp.dist_apply_le (initialCenter i) (initialCenter j) k.castSucc
  rw [Real.dist_eq, initialCenter_coord, initialCenter_coord] at hd
  simp only [sweepLatticeCenter, WithLp.ofLp_toLp] at hd
  rw [show g26LatticeOrigin 2 k + ((i.val k:ℝ)+1/2)*l -
      (g26LatticeOrigin 2 k + ((j.val k:ℝ)+1/2)*l) =
      ((i.val k:ℝ)-(j.val k:ℝ))*l by ring, abs_mul, abs_of_pos hl] at hd
  have hi : (1:ℝ) ≤ |(i.val k:ℝ)-(j.val k:ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hl.le :
    l ≤ |(i.val k:ℝ)-(j.val k:ℝ)| * l).trans hd

theorem initialCenter_enclosing (hl : 0 < l) (hl₁ : l ≤ 1) (hc : 0 ≤ c)
    (i : InitialCell l c) : ball (initialCenter i) (2*(5*l)) ⊆ ball 0 15 := by
  have hThin : initialCenter i ∈ closedThinPyramid (0 : Ambient 3) 1 0 := by
    intro k
    constructor
    · simp only [pyramidWallGap, PiLp.zero_apply, sub_zero, initialCenter_coord]
      exact sub_nonneg.mpr (g26LatticeCenter_middle hl hc i k)
    · change |planarHeight (initialCenter i) - planarHeight 0| ≤ _
      rw [initialCenter_height]
      simp [planarHeight]
  have hi : dist (initialCenter i) 0 < 4 := by
    have h := closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
      (le_refl (0:ℝ)) hThin
    have h' : dist (initialCenter i) 0 < (2+2:ℝ) := by simpa using mem_ball.mp h
    linarith
  intro y hy
  exact mem_ball.mpr ((dist_triangle y (initialCenter i) 0).trans_lt
    (by linarith [mem_ball.mp hy]))

theorem initialDiscard_tube_cover (B : GeneratorBounds t) (hl : 0 < l)
    (hc : 0 < c) (hc₁ : c ≤ 1/4) {w u : ℝ} (hw : c+l < w) (hu : 0 < u)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) (m : ℕ) :
    initialDiscard (initialArray B hl (collarWitness c) σ flip m) l c w u ⊆
      (⋃ e : InitialWall, entryTube (pyramidWallEdge 0 1 e.1 e.2) (w*5) ∩ ball 0 5) ∪
      ⋃ j : InitialCell l c × InitialWall,
        entryTube (pyramidWallEdge (initialCenter j.1) l j.2.1 j.2.2) (u*(5*l)) ∩
          ball (initialCenter j.1) (5*l) := by
  intro z hz
  by_cases hWall : z ∈ pyramidWallStrip 0 1 w
  · apply Or.inl
    have hThin := initialArray_root_thin B hl hc hc₁ σ flip m hz.1
    obtain ⟨k,hk⟩ := hWall
    obtain ⟨e,he⟩ := thin_pyramid_wall_tube (by norm_num : (0:ℝ) ≤ 1/8) hThin k hk
    have hB := closedThinPyramid_subset_ball (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1)
      (show (0:ℝ) ≤ 1/8 by norm_num) hThin
    refine mem_iUnion.mpr ⟨(k,e), ?_, (ball_subset_ball (by norm_num) hB)⟩
    exact lt_of_lt_of_le he (by linarith : (1+(1:ℝ)/8)*w ≤ w*5)
  · apply Or.inr
    have hRet := hz.2.resolve_left hWall
    obtain ⟨i,hi⟩ := exists_initialClosedCell hl hw hWall
    have hzCollar : dropLast z ∉ initialCollar c := by
      intro hz'
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz'.2
      have hg : w ≤ pyramidWallGap 0 1 k z := le_of_not_gt fun h => hWall ⟨k,h⟩
      simp only [pyramidWallGap, PiLp.zero_apply, sub_zero] at hg
      change 1/2-c < |z k.castSucc| at hk
      linarith
    have hLocal := initialArray_closed_cell_thin B hl hc hc₁ σ flip m i hz.1.1 hzCollar hi
    have hzStrip : ∃ k : Fin 2, pyramidWallGap (initialCenter i) l k z < u*l := by
      by_contra! hh
      exact hRet (mem_iUnion.mpr ⟨i,hh⟩)
    obtain ⟨k,hk⟩ := hzStrip
    obtain ⟨e,he⟩ := thin_pyramid_wall_tube (by norm_num : (0:ℝ) ≤ 1/8) hLocal k hk
    have hb := closedThinPyramid_subset_ball (by decide : 0 < 2) hl
      (show (0:ℝ) ≤ 1/8 by norm_num) hLocal
    have hBound : (2+2:ℝ)*((1+1/8)*l) ≤ 5*l := by linarith
    refine mem_iUnion.mpr ⟨(i,k,e), ?_, ball_subset_ball hBound hb⟩
    exact lt_of_lt_of_le he (by nlinarith [mul_nonneg hu.le hl.le] : (1+(1:ℝ)/8)*(u*l) ≤ u*(5*l))

/-- The collar decay and the pitch-relative seam decay hold with one set
of constants through all sufficiently small pitches and all cutoff depths. -/
theorem uniform_initialDiscard_planar_flux (B : GeneratorBounds t) :
    ∃ A₀ A₁ γ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 0 < γ ∧
      ∀ {l c w u : ℝ} (hl : 0 < l), l ≤ 1 → 0 < c → c ≤ 1/4 →
        c+l < w → w < 1 → 0 < u → u < 1 →
        ∀ (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
          (m : ℕ),
          planarEntranceMeasure (isOpen_initialArray B hl (collarWitness_uniform c).isOpen σ flip m)
            (initialDiscard (initialArray B hl (collarWitness c) σ flip m) l c w u) ≤
            ENNReal.ofReal (A₀*w^γ + A₁*u^γ) := by
  obtain ⟨K,hK,hModel⟩ := exists_initialArray_collarWitness_phase B
  let K' := 80*K^2
  let M := (K'+3)*(32*K')
  have hK' : 1 ≤ K' := by dsimp [K']; nlinarith
  obtain ⟨A,γ,hA,hγ,hTube⟩ := uniform_phase_recorded_seam_decay (n := 1)
    hK' (le_refl M) (le_refl (0:ℝ)) (by positivity) (H := 1/10) (by norm_num)
    0 (R₀ := 15) (by norm_num)
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound 3 (δ := 1) (R := 10)
    (by norm_num) (by norm_num)
  let Q₀ := Fintype.card InitialWall
  let A₀ := A*(Q₀:ℝ)
  let A₁ := A*((Q+1)*Q₀:ℕ)
  have hQ₀ : (0:ℝ) < Q₀ := by norm_num [Q₀, Fintype.card_prod]
  refine ⟨A₀,A₁,γ,by positivity,by positivity,hγ,?_⟩
  intro l c w u hl hl₁ hc hc₁ hw hw₁ hu hu₁ σ flip m
  let F := initialArray B hl (collarWitness c) σ flip m
  let hF := isOpen_initialArray B hl (collarWitness_uniform c).isOpen σ flip m
  let μ := planarEntranceMeasure hF
  have hShape : OutwardPhaseModels 2 K' M 0 F := hModel hl hc hc₁ σ flip m
  have hFloor : ∀ z ∈ F, -(1/10) ≤ planarHeight z := by
    intro z hz
    have hb : max (l/10) (c/256) ≤ 1/10 := max_le (by linarith) (by linarith)
    exact (neg_le_neg hb).trans (initialArray_floor B hl hc.le σ flip m z hz)
  have hOuter := hTube hF hShape hFloor (fun e : InitialWall => pyramidWallDirection e.1)
    (fun e => pyramidWallDirection_codim e.1) (fun e => pyramidWallOrigin 0 1 e.1 e.2)
    (fun _ => 0) 5 (by norm_num) (fun _ => ball_subset_ball (by norm_num)) Q₀
    (fun _ => (Set.ncard_le_ncard (subset_univ _)).trans_eq (by simp [Q₀])) w (by linarith) hw₁
  let ct := initialCenter (l := l) (c := c)
  have hCount x : ({i : InitialCell l c | x ∈ ball (ct i) (2*(5*l))} : Set (InitialCell l c)).ncard ≤ Q+1 := by
    have hs (i j : InitialCell l c) (hij : i ≠ j) : 1*l ≤ dist (ct i) (ct j) := by
      rw [one_mul]
      exact initialCenter_separated hl i j hij
    have hh := hQ ct hl hs x
    rw [show 2*(5*l) = 10*l by ring]
    exact hh.trans (Nat.le_succ Q)
  have hSeam := hTube hF hShape hFloor
    (fun j : InitialCell l c × InitialWall => pyramidWallDirection j.2.1)
    (fun j => pyramidWallDirection_codim j.2.1)
    (fun j => pyramidWallOrigin (ct j.1) l j.2.1 j.2.2) (fun j => ct j.1)
    (5*l) (by positivity) (fun j => initialCenter_enclosing hl hl₁ hc.le j.1)
    ((Q+1)*Q₀) (recording_overlap_with_edge_types ct (2*(5*l)) (Q+1) hCount) u hu hu₁
  have hCover := initialDiscard_tube_cover B hl hc hc₁ hw hu σ flip m
  refine (measure_mono (μ := μ) hCover).trans ((measure_union_le _ _).trans ?_)
  apply (add_le_add hOuter hSeam).trans_eq
  have hwPos : 0 < w := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The discarded mass can be made arbitrarily small with fixed collar
width and relative seam width. Every pitch in the stated interval works. -/
theorem exists_initialDiscard_planar_flux_lt (B : GeneratorBounds t)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ w u : ℝ, 0 < w ∧ w < 1/2 ∧ 0 < u ∧ u ≤ 1/2 ∧
      ∀ {l : ℝ} (hl : 0 < l), l < w/2 →
        ∀ (σ : InitialCell l (w/2) → Equiv.Perm (Fin 2))
          (flip : InitialCell l (w/2) → Fin 2 → Bool) (m : ℕ),
          planarEntranceMeasure (isOpen_initialArray B hl (collarWitness_uniform (w/2)).isOpen σ flip m)
            (initialDiscard (initialArray B hl (collarWitness (w/2)) σ flip m) l (w/2) w u) < ε := by
  obtain ⟨A₀,A₁,γ,_,_,hγ,hFlux⟩ := uniform_initialDiscard_planar_flux B
  obtain ⟨w,u,hw,hw₁,hu,hu₁,hBudget,_⟩ :=
    exists_frozen_lattice_widths_for_budget (A₀ := A₀) (A₁ := A₁) hγ hγ (by norm_num : (0:ℝ) < 1) hε
  refine ⟨w,u,hw,by simpa using hw₁,hu,hu₁,?_⟩
  intro l hl hlw σ flip m
  have hw' : w < 1/2 := by simpa using hw₁
  exact (hFlux hl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    hu (by linarith) σ flip m).trans_lt (by simpa only [div_one] using hBudget)

end
end ABG5.HighSeedReference
