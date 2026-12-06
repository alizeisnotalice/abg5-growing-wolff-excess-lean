module

public import ABG5.PhysicalTerminalTail
public import ABG5.SimilarityReturnWindows

/-! Uniform separation across the actual octadic ramp bands. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

universe u

private theorem monotone_terminalBlockSide_of_nonnegative {l : ℝ} (hl : 0 ≤ l) :
    Antitone (terminalBlockSide l) := by
  intro a b hab
  have he : b = a+(b-a) := (Nat.add_sub_of_le hab).symm
  unfold terminalBlockSide
  apply mul_le_mul_of_nonneg_left _ hl
  rw [he, resetOctadicSide, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- At fixed effective depth `k`, all rising-ramp bands whose age is at
most `k` have an exact finite subdivision. The separation is uniform
even between segments in distinct adjoining bands. -/
theorem exists_g26_global_ramp_midpoints {tip W l : ℝ} (hl : 0 < l) (hW : (8:ℝ)/7 ≤ W) (k : ℕ) :
    ∃ (N : Fin (k+1) → ℕ) (t : (Σ a, Fin (N a)) → ℝ),
      (∀ a, 0 < N a) ∧
      (∀ a : Fin (k+1), ∀ y ∈ terminalRampBand tip W l (a : ℕ),
        ∃ j : Fin (N a), |y-t ⟨a,j⟩| ≤ terminalBlockSide l k/2) ∧
      (∀ i : (Σ a, Fin (N a)), t i ∈ terminalRampBand tip W l (i.1 : ℕ)) ∧
      ∀ i j : (Σ a, Fin (N a)), i ≠ j → terminalBlockSide l k/2 ≤ |t i-t j| := by
  let s := terminalBlockSide l k
  let left (a : Fin (k+1)) := tip + W*terminalBlockSide l ((a : ℕ)+1)
  let right (a : Fin (k+1)) := tip + W*terminalBlockSide l (a : ℕ)
  have hW₀ : 0 < W := by linarith
  have hs : 0 < s := terminalBlockSide_pos hl k
  have hData (a : Fin (k+1)) : ∃ (N : ℕ) (d : ℝ), 0 < N ∧ s/2 ≤ d ∧ d ≤ s ∧
      left a+(N:ℝ)*d = right a ∧
      (∀ y ∈ terminalRampBand tip W l (a:ℕ), ∃ j : Fin N, |y-(left a+((j:ℝ)+1/2)*d)| ≤ d/2) ∧
      ∀ i j : Fin N, i ≠ j → s/2 ≤ |(left a+((i:ℝ)+1/2)*d)-(left a+((j:ℝ)+1/2)*d)| := by
    have ha : (a : ℕ) ≤ k := Nat.le_of_lt_succ a.isLt
    have he : (a : ℕ)+(k-(a:ℕ)) = k := Nat.add_sub_of_le ha
    obtain ⟨N,d,hN,hMin,hMax,hEnd,hCover,hSep⟩ := exists_terminalRampBand_midpoints
      (tip := tip) hl hW (a : ℕ) (k-(a:ℕ))
    rw [he] at hMin hMax hSep
    exact ⟨N,d,hN,hMin,hMax,hEnd,hCover,hSep⟩
  choose N d hN hMin hMax hEnd hCover hSep using hData
  let t (i : (Σ a, Fin (N a))) := left i.1+((i.2:ℝ)+1/2)*d i.1
  have hd (a : Fin (k+1)) : 0 < d a := (half_pos hs).trans_le (hMin a)
  have hFromLeft (i : (Σ a, Fin (N a))) : left i.1+d i.1/2 ≤ t i := by
    have hi : 0 ≤ (i.2 : ℝ) := Nat.cast_nonneg _
    dsimp [t]
    nlinarith [mul_nonneg hi (hd i.1).le]
  have hFromRight (i : (Σ a, Fin (N a))) : t i+d i.1/2 ≤ right i.1 := by
    have hi : (i.2 : ℝ)+1 ≤ N i.1 := by
      exact_mod_cast (Nat.succ_le_of_lt i.2.isLt)
    rw [← hEnd]
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_right hi (hd i.1).le]
  have hAcross (i j : (Σ a, Fin (N a))) (h : i.1 < j.1) : s/2 ≤ t i - t j := by
    have hj : (i.1 : ℕ)+1 ≤ (j.1 : ℕ) := Nat.succ_le_of_lt h
    have hB : right j.1 ≤ left i.1 := by
      dsimp [left,right]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (monotone_terminalBlockSide_of_nonnegative hl.le hj) hW₀.le) _
    linarith [hFromLeft i,hFromRight j,hMin i.1,hMin j.1]
  refine ⟨N,t,hN,?_,?_,?_⟩
  · intro a y hy
    obtain ⟨j,hj⟩ := hCover a y hy
    exact ⟨j,hj.trans (by linarith [hMax a])⟩
  · intro i
    change left i.1 < t i ∧ t i ≤ right i.1
    exact ⟨by linarith [hFromLeft i,hd i.1], by linarith [hFromRight i,hd i.1]⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ hij
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hAcross ⟨a,i⟩ ⟨b,j⟩ h).trans (le_abs_self _)
    · exact hSep _ i j (fun h ↦ hij (by rw [h]))
    · rw [abs_sub_comm]
      exact (hAcross ⟨b,j⟩ ⟨a,i⟩ h).trans (le_abs_self _)

/-- The actual rising ramp's enlarged recording balls have one overlap
bound over all depths. In each segment only the old-coordinate center
separation remains as input, even if many distinct bands are present. -/
theorem exists_g26_global_ramp_overlap {tip W l δ R : ℝ}
    (hl : 0 < l) (hW : (8:ℝ)/7 ≤ W) (hδ : 0 < δ) (hR : 0 ≤ R) (d : ℕ) :
    ∃ Q : ℕ, ∀ k, ∃ (N : Fin (k+1) → ℕ) (t : (Σ a, Fin (N a)) → ℝ),
      (∀ a : Fin (k+1), ∀ y ∈ terminalRampBand tip W l (a : ℕ),
        ∃ j : Fin (N a), |y-t ⟨a,j⟩| ≤ terminalBlockSide l k/2) ∧
      (∀ j : (Σ a, Fin (N a)), t j ∈ terminalRampBand tip W l (j.1 : ℕ)) ∧
      ∀ {I : Type u} [Fintype I] (segment : I → (Σ a, Fin (N a))) (c : I → Ambient d),
        (∀ i j, i ≠ j → segment i = segment j → δ*terminalBlockSide l k ≤ dist (c i) (c j)) →
        ∀ x : Ambient (d+1), ({i : I | x ∈ ball (horizontalLayer (t (segment i)) (c i))
          (R*terminalBlockSide l k)} : Set I).ncard ≤ Q := by
  let δ' := min δ (1/2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound (d+1) hδ' hR
  refine ⟨Q,fun k ↦ ?_⟩
  obtain ⟨N,t,_,hMesh,hIn,hSep⟩ := exists_g26_global_ramp_midpoints (tip := tip) hl hW k
  refine ⟨N,t,hMesh,hIn,?_⟩
  intro I _ segment c hBase x
  have hs := terminalBlockSide_pos hl k
  have hTrans (i j : (Σ a, Fin (N a))) (hne : i ≠ j) :
      δ' * terminalBlockSide l k ≤ |t i - t j| := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right δ (1/2)) hs.le
    rw [one_div_mul_eq_div] at hh
    exact hh.trans (hSep i j hne)
  have hBase' (i j : I) (hne : i ≠ j) (he : segment i = segment j) :
      δ' * terminalBlockSide l k ≤ dist (c i) (c j) :=
    (mul_le_mul_of_nonneg_right (min_le_left δ (1/2)) hs.le).trans (hBase i j hne he)
  exact hQ (fun i ↦ horizontalLayer (t (segment i)) (c i)) hs
    (swept_recording_centers_separated segment t c hTrans hBase') x

/-- Inside a common cap slice, two disjoint transported old apertures in
the same width bin have centers separated at the effective recording
side. This applies in different microcells as soon as their contracted
supports are disjoint. -/
theorem g26_slice_site_centers_separated {d : ℕ} {l p δ : ℝ}
    (hl : 0 < l) (hp : 0 < p) (hδ : 0 < δ) {a b : ℕ}
    (hBand : resetOctadicSide (a+1) ≤ p) {s₁ s₂ : ℝ}
    (hs₁ : resetOctadicSide (b+1) ≤ s₁) (hs₂ : resetOctadicSide (b+1) ≤ s₂)
    (c₁ c₂ u₁ u₂ : Ambient d) (Q₁ Q₂ : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (A₁ A₂ : Set (Ambient d))
    (hIn₁ : exitSimilarity c₁ (mul_pos hl hp) Q₁ '' ball u₁ (δ*s₁) ⊆ A₁)
    (hIn₂ : exitSimilarity c₂ (mul_pos hl hp) Q₂ '' ball u₂ (δ*s₂) ⊆ A₂)
    (hDis : Disjoint A₁ A₂) :
    (δ/64)*terminalBlockSide l (a+b) ≤
      dist (exitSimilarity c₁ (mul_pos hl hp) Q₁ u₁) (exitSimilarity c₂ (mul_pos hl hp) Q₂ u₂) := by
  let E₁ := exitSimilarity c₁ (mul_pos hl hp) Q₁
  let E₂ := exitSimilarity c₂ (mul_pos hl hp) Q₂
  have hs₂₀ := (resetOctadicSide_pos (b+1)).trans_le hs₂
  have h2 : E₂ u₂ ∈ A₂ := hIn₂ ⟨u₂,mem_ball_self (mul_pos hδ hs₂₀),rfl⟩
  have hScale : resetOctadicSide (a+1)*resetOctadicSide (b+1) = resetOctadicSide (a+b)/64 := by
    simp only [resetOctadicSide,pow_succ,pow_add]
    ring
  have hRadius : (δ/64)*terminalBlockSide l (a+b) ≤ l*p*(δ*s₁) := by
    calc
      _ = l * (resetOctadicSide (a+1)*resetOctadicSide (b+1))*δ := by
        rw [hScale,terminalBlockSide]
        ring
      _ ≤ l*(p*s₁)*δ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hBand hs₁ (resetOctadicSide_pos _).le hp.le) hl.le) hδ.le
      _ = _ := by ring
  apply hRadius.trans
  by_contra! hDist
  have hMem : E₂ u₂ ∈ ball (E₁ u₁) (l*p*(δ*s₁)) := by
    change dist (E₂ u₂) (E₁ u₁) < _
    rwa [dist_comm]
  have hOne : E₂ u₂ ∈ E₁ '' ball u₁ (δ*s₁) := by
    rw [image_ball_exitSimilarity]
    exact hMem
  exact Set.disjoint_left.mp hDis (hIn₁ hOne) h2

/-- Every swept point within a native chart radius is recorded in an
actual segment-midpoint ball at effective depth `a+b`. This ties the
transverse subdivision to the physical homothetic sweep. -/
theorem g26_ramp_point_in_native_recording_ball {d : ℕ} {tip W l D R : ℝ}
    (hl : 0 < l) (hW : 0 < W) (hD : 0 ≤ D) (hR : 0 ≤ R)
    {a b : ℕ} {t y : ℝ} (hy : y ∈ terminalRampBand tip W l a)
    (ht : |y-t| ≤ terminalBlockSide l (a+b)/2)
    (c u v : Ambient d) (hu : ‖u‖ ≤ R) (hv : dist v u ≤ D*resetOctadicSide b)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    horizontalLayer y (c+(l*((y-tip)/(W*l))) • O v) ∈
      ball (horizontalLayer t (c+(l*((t-tip)/(W*l))) • O u))
        ((D+(1+R/W)/2+1)*terminalBlockSide l (a+b)) := by
  obtain ⟨hLow,hHigh⟩ := (mem_terminalRampBand_iff hl hW a).mp hy
  have hP := (resetOctadicSide_pos (a+1)).trans hLow
  have ht' : |y-t| ≤ (1/2)*terminalBlockSide l (a+b) := by linarith
  have h := affine_ramp_recording_ball hl hW hD hR (by norm_num : (0:ℝ) ≤ 1/2)
    a b tip y t c (O u) (O v) (by simpa only [O.norm_map] using hu)
    (by simpa only [O.dist_map] using hv) hP.le hHigh ht'
  apply mem_ball.mpr (h.trans_lt ?_)
  nlinarith only [terminalBlockSide_pos hl (a+b)]

/-- A product-junction seam over an old codimension-one face lies in an
actual codimension-two affine plane, with the second equation fixing the
transverse coordinate. -/
theorem g26_middleJunction_affineCut {d : ℕ} (L : Ambient d →ₗ[ℝ] ℝ)
    (hL : Function.Surjective L) (γ y : ℝ) :
    ∃ V : Submodule ℝ (Ambient (d+1)), ∃ o : Ambient (d+1),
      Module.finrank ℝ Vᗮ = 2 ∧
      ∀ x, L x = γ → horizontalLayer y x - o ∈ V := by
  let F := (L.comp (LinearMap.fst ℝ (Ambient d) ℝ)).prod (LinearMap.snd ℝ (Ambient d) ℝ)
  let M : Ambient (d+1) →ₗ[ℝ] (ℝ × ℝ) := F.comp (splitLinear d).toLinearMap
  have hM (u : Ambient d) (t : ℝ) : M (horizontalLayer t u) = (L u,t) := by
    have hSplit : splitLinear d (horizontalLayer t u) = (u,t) :=
      Prod.ext (dropLast_horizontalLayer t u) (horizontalLayer_height t u)
    change F (splitLinear d (horizontalLayer t u)) = _
    rw [hSplit]
    rfl
  have hSurj : Function.Surjective M := by
    intro p
    obtain ⟨u,hu⟩ := hL p.1
    exact ⟨horizontalLayer p.2 u, (hM u p.2).trans (Prod.ext hu rfl)⟩
  have hRank := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_prod,Module.finrank_self] at hRank
  have hOrth := Submodule.finrank_add_finrank_orthogonal M.ker
  obtain ⟨u,hu⟩ := hL γ
  refine ⟨M.ker,horizontalLayer y u,by omega,?_⟩
  intro x hx
  rw [LinearMap.mem_ker,map_sub,hM,hM,hx,hu,sub_self]

end

end ABG5
