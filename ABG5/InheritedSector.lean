module

public import ABG5.LateralExit
public import ABG5.RadialTransverse

/-!
# Ordinary harmonic measure in the inherited sector

In the canonical Euclidean coordinates the underlying Wiener paths satisfy
annular absolute continuity. The lateral patch can be covered by countably
many smaller windows with positive inner radius.
-/

@[expose] public section
namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal NNReal

/-- The canonical radial Wiener comparison in the interface used by the
local first-exit theorem. -/
theorem annularPathAC_oldSectorCoordinates {k : ℕ} (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    AnnularPathAC (sectorProject (oldSectorCoordinates (k+2)) R)
      (meridionalRadius (oldSectorCoordinates (k+2)) R) a b :=
  sector_annularPathAC (k+2) R ha

/-- The canonical meridional image of the lateral exit law is absolutely
continuous with respect to the ordinary old harmonic measure. Each positive
radius is covered by a window on which the annular comparison applies. -/
theorem inherited_sector_projected_harmonicMeasure_restrict_ac {k : ℕ} {R : ℝ}
    {U W L : Set (Space (k+1))} {G : Set (Space k)} {p : Space (k+1)} {g : Space k}
    (hU : IsOpen U) (hW : IsOpen W) (hG : IsOpen G) (hGc : IsPreconnected G)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hp : p ∈ U) (hg : g ∈ G) (hL : MeasurableSet L) (hLW : L ⊆ W)
    (hWindow : U ∩ W = sectorProjection (k+2) R ⁻¹' G ∩ W)
    (hPos : ∀ v ∈ L, 0 < sectorRadius (k+2) R (sectorProjection (k+2) R v)) :
    ((harmonicMeasure U p).restrict L).map (sectorProjection (k+2) R) ≪ harmonicMeasure G g := by
  let project := sectorProjection (k+2) R
  let radius := sectorRadius (k+2) R
  let inner (j : ℕ) := 1 / ((j : ℝ) + 1)
  let outer (j : ℕ) := (j : ℝ) + 1
  let annulus (j : ℕ) := (radius ∘ project) ⁻¹' Ioo (inner j) (outer j)
  let window (j : ℕ) := W ∩ annulus j
  let patch (j : ℕ) := L ∩ annulus j
  have hRadius : Continuous radius :=
    (continuous_fst.comp (oldSectorCoordinates (k+2)).continuous).add continuous_const
  have hAnnulus (j : ℕ) : IsOpen (annulus j) :=
    isOpen_Ioo.preimage (hRadius.comp project.continuous)
  have hPatch (j : ℕ) : MeasurableSet (patch j) := hL.inter (hAnnulus j).measurableSet
  have hCover : L ⊆ ⋃ j, patch j := by
    intro v hv
    let r := radius (project v)
    have hr : 0 < r := hPos v hv
    obtain ⟨j, hj⟩ := exists_nat_gt (max r (1/r))
    have hjOuter : max r (1/r) < outer j := hj.trans (by dsimp [outer]; linarith)
    have hInv : 1/r < outer j := (le_max_right r (1/r)).trans_lt hjOuter
    have hOuter : r < outer j := (le_max_left r (1/r)).trans_lt hjOuter
    have hInner : inner j < r := by
      change 1 / outer j < r
      exact (div_lt_iff₀ (hr.trans hOuter)).2 (mul_comm (outer j) r ▸ (div_lt_iff₀ hr).1 hInv)
    exact mem_iUnion.2 ⟨j, hv, hInner, hOuter⟩
  have hAC (j : ℕ) : ((harmonicMeasure U p).restrict (patch j)).map project ≪
      harmonicMeasure G g := by
    have hInner : 0 < inner j := by dsimp [inner]; positivity
    have hAC : AnnularPathAC project radius (inner j) (outer j) :=
      annularPathAC_oldSectorCoordinates R hInner
    have hWindow' : U ∩ window j = project ⁻¹' G ∩ window j := by
      simpa only [window, ← inter_assoc] using congrArg (fun A => A ∩ annulus j) hWindow
    exact projected_harmonicMeasure_restrict_ac_of_annular_path (by omega) hRadius hAC
      hU (hW.inter (hAnnulus j)) hG hGc hGF hp hg (hPatch j)
      (fun _ h => ⟨hLW h.1, h.2⟩) hWindow' inter_subset_right
  refine Measure.AbsolutelyContinuous.mk fun E hE hZero => ?_
  have hm := project.continuous.measurable
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hE.preimage hm)]
  have hNull (j : ℕ) : harmonicMeasure U p (project ⁻¹' E ∩ patch j) = 0 := by
    have h := hAC j hZero
    rwa [Measure.map_apply hm hE, Measure.restrict_apply (hE.preimage hm)] at h
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hNull)
  rintro v ⟨hvE, hvL⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCover hvL)
  exact mem_iUnion.2 ⟨j, hvE, hj⟩

/-- The glued domain has the isolated calibrated root's score in canonical
Euclidean coordinates, given the window, boundary patch, and dimension
hypotheses for the gluing. -/
theorem wolff_eq_isolated_active_score_inherited_sector {k : ℕ}
    {U V W S L F Wl : Set (Space (k+1))} {G : Set (Space k)}
    {p q : Space (k+1)} {g : Space k} {R : ℝ} {B : ℝ≥0}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hG : IsOpen G)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V) (hGC : IsPreconnected G)
    (hUF : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener _ x, exitTime U γ ≠ ⊤)
    (hVF : ∀ x ∈ V, ∀ᵐ γ ∂euclideanWiener _ x, exitTime V γ ≠ ⊤)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hWindow : U ∩ W = V ∩ W) (hS : MeasurableSet S)
    (hSW : S ⊆ W) (hSU : S ⊆ Uᶜ) (hSV : S ⊆ Vᶜ) (hp : p ∈ U) (hq : q ∈ V) (hg : g ∈ G)
    (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hfull : harmonicMeasure U p (S ∪ L ∪ F)ᶜ = 0)
    (hpos : ∀ v ∈ L, 0 < (sectorCoordinates (oldSectorCoordinates (k+2)) v).1.1 + R)
    (hrad : ∀ v ∈ L, sectorRadius (k+2) R (sectorProjection (k+2) R v) ≤ B)
    (hWl : IsOpen Wl) (hLWl : L ⊆ Wl)
    (hLateral : U ∩ Wl = sectorProjection (k+2) R ⁻¹' G ∩ Wl)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure V q))
    (hFlat : dimH F ≤ upperHausdorffDimension (harmonicMeasure V q))
    (hActive : upperHausdorffDimension ((harmonicMeasure V q).restrict S) =
      upperHausdorffDimension (harmonicMeasure V q)) :
    wolff U p = wolff V q := by
  let base := oldSectorCoordinates (k+2)
  have hRadius (v : Space (k+1)) :
      sectorRadius (k+2) R (sectorProjection (k+2) R v) =
        Real.sqrt (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) :=
    meridionalRadius_sectorProject base R v
  have hProjected := inherited_sector_projected_harmonicMeasure_restrict_ac hU hWl hG hGC
    hGF hp hg hL hLWl hLateral (fun v hv => by
      rw [hRadius]
      exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (hpos v hv) 2) (sq_nonneg _)))
  exact wolff_eq_isolated_active_score base hU hV hW hG hUC hVC hUF hVF hWindow
    hS hSW hSU hSV hp hq hL hF hfull hpos
    (fun v hv => hRadius v ▸ hrad v hv) hProjected hInherited hFlat hActive

end ABG5
