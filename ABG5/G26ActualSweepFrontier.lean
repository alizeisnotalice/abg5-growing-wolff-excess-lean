module

public import ABG5.G26ActualSweepSlice

/-! Native predecessor provenance on the positive part of each microcell. -/

@[expose] public section

namespace ABG5

open Harmonic Set

noncomputable section

/-- The frontier in the open interior of an actual microcell at positive
amplitude is precisely the corresponding old cutoff frontier. This also
holds at the two internal ramp junctions. -/
theorem g26FrozenMicrocell_frontier_iff_positive_slice
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let p := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    let Q := sweepSignedOrientation (σ i) (flip i)
    ∀ hp : 0 < p,
      x ∈ frontier F.domain ↔
      dropLast x ∈ (exitSimilarity (F.centers i) (mul_pos hl hp) Q) '' frontier (G.widthCutoff u m) := by
  intro F p Q hp
  let C := sweepMicrocell (g26LatticeOrigin n) l i
  let B := (dropLast ∘ dropLast) ⁻¹' C
  have hB : IsOpen B := (isOpen_sweepMicrocell _ _ _).preimage
    ((continuous_dropLast n).comp (continuous_dropLast (n+1)))
  let hgt (z : Ambient (n+1+1)) := z (Fin.last (n+1))
  have hhgt : Continuous hgt := PiLp.continuous_apply 2 _ _
  let amp (z : Ambient (n+1+1)) := capAmplitude F.lo F.hi F.width (hgt z)
  have hAmp : Continuous amp := by
    unfold amp capAmplitude
    exact ((((hhgt.sub continuous_const).min (continuous_const.sub hhgt)).div_const _).min
      continuous_const).max continuous_const
  let δ := p/2
  have hδ : 0 < δ := half_pos hp
  let S := B ∩ {z | δ < amp z}
  have hS : IsOpen S := hB.inter (isOpen_lt continuous_const hAmp)
  have hxS : x ∈ S := ⟨hx,half_lt_self hp⟩
  let old (z : Ambient (n+1+1)) :=
    (l*max (amp z) δ)⁻¹ • Q.symm (dropLast z-F.centers i)
  have hOld : Continuous old :=
    ((continuous_const.mul (hAmp.max continuous_const)).inv₀
      (fun z ↦ (mul_pos hl (hδ.trans_le (le_max_right (amp z) δ))).ne')).smul
      (Q.symm.continuous.comp ((continuous_dropLast (n+1)).sub continuous_const))
  have hLift (z : Ambient (n+1+1)) (hz : z ∈ S) :
      let hpz := hδ.trans hz.2
      dropLast z = exitSimilarity (F.centers i) (mul_pos hl hpz) Q (old z) := by
    intro hpz
    rw [exitSimilarity_apply]
    change dropLast z = F.centers i + (l*amp z) •
      Q ((l*max (amp z) δ)⁻¹ • Q.symm (dropLast z-F.centers i))
    rw [max_eq_left hz.2.le,map_smul,Q.apply_symm_apply,smul_smul,mul_inv_cancel₀ (mul_pos hl hpz).ne',one_smul]
    abel
  let E := exitSimilarity (F.centers i) (mul_pos hl hp) Q
  have hX : dropLast x = E (old x) := hLift x hxS
  constructor
  · intro hFr
    have hSet : F.domain ∩ S = old ⁻¹' G.widthCutoff u m ∩ S := by
      ext z
      apply and_congr_left
      intro hz
      have hpz : 0 < amp z := hδ.trans hz.2
      have he := g26FrozenMicrocell_exact_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip i z hz.1 hpz
      let E' := exitSimilarity (F.centers i) (mul_pos hl hpz) Q
      change (z ∈ F.domain ↔ dropLast z ∈ E' '' G.widthCutoff u m) at he
      rw [he,hLift z hz,E'.injective.mem_set_image]
      rfl
    have hFrS : frontier F.domain ∩ S = frontier (old ⁻¹' G.widthCutoff u m) ∩ S := by
      rw [← frontier_inter_open_inter hS,hSet,frontier_inter_open_inter hS]
    have hO : old x ∈ frontier (G.widthCutoff u m) :=
      hOld.frontier_preimage_subset _ (show x ∈ frontier (old ⁻¹' G.widthCutoff u m) ∩ S from
        hFrS ▸ ⟨hFr,hxS⟩).1
    exact ⟨old x,hO,hX.symm⟩
  · rintro ⟨w,hw,he⟩
    let g (v : Ambient (n+1)) := horizontalLayer (hgt x) (E v)
    have hG : Continuous g := continuous_horizontalLayer.comp (continuous_const.prodMk E.continuous)
    have hGheight (v : Ambient (n+1)) : hgt (g v) = hgt x := horizontalLayer_height _ _
    have hGdrop (v : Ambient (n+1)) : dropLast (g v) = E v := dropLast_horizontalLayer _ _
    have hwG : g w = x := by
      apply WithLp.ofLp_injective 2
      funext j
      refine Fin.lastCases (hGheight w) (fun k ↦ ?_) j
      exact congrFun (congrArg WithLp.ofLp ((hGdrop w).trans he)) k
    let T := g ⁻¹' B
    have hT : IsOpen T := hB.preimage hG
    have hwT : w ∈ T := by
      change g w ∈ B
      rwa [hwG]
    have hSet : g ⁻¹' F.domain ∩ T = G.widthCutoff u m ∩ T := by
      ext v
      apply and_congr_left
      intro hv
      have hpv : 0 < amp (g v) := by
        change 0 < capAmplitude F.lo F.hi F.width (hgt (g v))
        rwa [hGheight]
      have he' := g26FrozenMicrocell_exact_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip i (g v) hv hpv
      have hAmpEq : amp (g v) = p := congrArg (capAmplitude F.lo F.hi F.width) (hGheight v)
      change (g v ∈ F.domain ↔ dropLast (g v) ∈
        exitSimilarity (F.centers i) (mul_pos hl hpv) Q '' G.widthCutoff u m) at he'
      have hE' : exitSimilarity (F.centers i) (mul_pos hl hpv) Q = E := by
        apply Homeomorph.ext
        intro q
        simp only [E,exitSimilarity_apply,hAmpEq]
      change g v ∈ F.domain ↔ v ∈ G.widthCutoff u m
      rw [he',hGdrop,hE',E.injective.mem_set_image]
    have hFrT : frontier (g ⁻¹' F.domain) ∩ T = frontier (G.widthCutoff u m) ∩ T := by
      rw [← frontier_inter_open_inter hT,hSet,frontier_inter_open_inter hT]
    have hF := hG.frontier_preimage_subset F.domain
      (show w ∈ frontier (g ⁻¹' F.domain) ∩ T from hFrT.symm ▸ ⟨hw,hwT⟩).1
    exact hwG ▸ hF

end

end ABG5
