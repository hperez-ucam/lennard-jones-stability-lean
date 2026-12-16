import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace LJ

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Integral in the plane orthogonal to the axis, in polar coordinates. -/
lemma plane_integral (W : ℝ → ℝ) (hW : Continuous W)
    (hi : IntegrableOn (fun k => k * W k) (Ioi 0)) {z : ℝ} (hz : z ≠ 0) :
    ∫ w : E2, W (√(z ^ 2 + ‖w‖ ^ 2)) = 2 * π * ∫ k in Ioi |z|, k * W k := by
  have h1 := integral_fun_norm_addHaar (volume : Measure E2) (fun ρ => W (√(z ^ 2 + ρ ^ 2)))
  rw [h1]
  have hball : (volume : Measure E2).real (Metric.ball 0 1) = π := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  have hpos : ∀ ρ : ℝ, 0 < z ^ 2 + ρ ^ 2 := fun ρ => by positivity
  have hsub : ∫ ρ in Ioi (0:ℝ), ρ * W (√(z ^ 2 + ρ ^ 2)) = ∫ k in Ioi |z|, k * W k := by
    have hD : ∀ ρ : ℝ, HasDerivAt (fun ρ => √(z ^ 2 + ρ ^ 2)) (ρ / √(z ^ 2 + ρ ^ 2)) ρ := by
      intro ρ
      have h : HasDerivAt (fun ρ : ℝ => z ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_add (z ^ 2)
      have := h.sqrt (hpos ρ).ne'
      convert this using 1
      field_simp
    have hd : ∀ ρ ∈ Ioi (0:ℝ), HasDerivWithinAt (fun ρ => √(z ^ 2 + ρ ^ 2))
        (ρ / √(z ^ 2 + ρ ^ 2)) (Ioi ρ) ρ := fun ρ _ => (hD ρ).hasDerivWithinAt
    have hcont : Continuous (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) := by fun_prop
    have htend : Filter.Tendsto (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (f := fun ρ => ρ) (fun ρ => ?_) Filter.tendsto_id
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z])
    have hmem : (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) '' Ici 0 ⊆ Ici |z| := by
      rintro _ ⟨ρ, _, rfl⟩
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ρ])
    have hz0 : √(z ^ 2 + (0:ℝ) ^ 2) = |z| := by simp [Real.sqrt_sq_eq_abs]
    have key := integral_comp_mul_deriv_Ioi (a := 0) (g := fun k => k * W k)
      (f := fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) (f' := fun ρ => ρ / √(z ^ 2 + ρ ^ 2))
      hcont.continuousOn htend hd (by fun_prop) ?_ ?_
    · rw [hz0] at key
      rw [← key]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
      have : √(z ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos ρ)).ne'
      simp only [Function.comp]
      field_simp
    · refine IntegrableOn.mono_set ?_ hmem
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hi.mono_set (Ioi_subset_Ioi (abs_nonneg z))
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hinj : InjOn (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) (Ioi 0) := by
        intro a ha b hb hab
        have h2 := (Real.sqrt_inj (hpos a).le (hpos b).le).1 hab
        exact (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 (by linarith)
      have hd' : ∀ ρ ∈ Ioi (0:ℝ), HasDerivWithinAt (fun ρ => √(z ^ 2 + ρ ^ 2))
          (ρ / √(z ^ 2 + ρ ^ 2)) (Ioi 0) ρ := fun ρ _ =>
        (hD ρ).hasDerivWithinAt
      have himg : (fun ρ : ℝ => √(z ^ 2 + ρ ^ 2)) '' Ioi 0 ⊆ Ioi 0 := by
        rintro _ ⟨ρ, _, rfl⟩; exact Real.sqrt_pos.2 (hpos ρ)
      have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd' hinj
        (fun k => k * W k)).1 (hi.mono_set himg)
      refine this.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
      have h0 : 0 ≤ ρ / √(z ^ 2 + ρ ^ 2) := div_nonneg (le_of_lt hρ) (Real.sqrt_nonneg _)
      simp only [abs_of_nonneg h0, smul_eq_mul, Function.comp]
      ring
  simp only [finrank_euclideanSpace, Fintype.card_fin, hball, smul_eq_mul, nsmul_eq_mul]
  norm_num
  rw [hsub]; ring

/-- Split of `E3` into the first axis and the orthogonal plane. -/
noncomputable def split : E3 ≃ᵐ ℝ × E2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma split_preserving : MeasurePreserving split (volume : Measure E3) volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact (((MeasurePreserving.id volume).prod h3).comp h2).comp h1

lemma split_fst (ξ : E3) : (split ξ).1 = ξ 0 := rfl

lemma split_norm (ξ : E3) : √((split ξ).1 ^ 2 + ‖(split ξ).2‖ ^ 2) = ‖ξ‖ := by
  have h : ‖(split ξ).2‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rfl
  rw [split_fst, h, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Rotation to the first axis. -/
lemma rotate (W : ℝ → ℝ) (x : E3) :
    ∫ ξ : E3, W ‖ξ‖ * cos ⟪x, ξ⟫ = ∫ ξ : E3, W ‖ξ‖ * cos (‖x‖ * ξ 0) := by
  set e : E3 := ‖x‖ • EuclideanSpace.single 0 1 with he
  have hn : ‖e‖ = ‖x‖ := by simp [he, norm_smul]
  set T := Submodule.reflection (ℝ ∙ (e - x))ᗮ with hT
  have hTe : T e = x := Submodule.reflection_sub hn
  rw [← T.measurePreserving.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
    (g := fun ξ : E3 => W ‖ξ‖ * cos ⟪x, ξ⟫)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : ⟪x, T ξ⟫ = ‖x‖ * ξ 0 := by
    conv_lhs => rw [← hTe]
    rw [T.inner_map_map, he, inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have h2 : (T.toHomeomorph.toMeasurableEquiv) ξ = T ξ := rfl
  simp only [h2, T.norm_map, h1]

lemma slab_cos {r : ℝ} (hr : r ≠ 0) {k : ℝ} (hk : 0 < k) :
    ∫ z, (Ioo (-k) k).indicator (fun z => cos (r * z)) z = 2 * sin (r * k) / r := by
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left (fun z => cos z) hr, integral_cos]
  simp only [mul_neg, sin_neg, smul_eq_mul]
  field_simp; ring

theorem radial_fourier (W : ℝ → ℝ) (hW : Continuous W)
    (h1 : IntegrableOn (fun k => k * W k) (Ioi 0))
    (h2 : IntegrableOn (fun k => k ^ 2 * W k) (Ioi 0)) {x : E3} (hx : x ≠ 0) :
    ∫ ξ : E3, W ‖ξ‖ * cos ⟪x, ξ⟫
      = 4 * π / ‖x‖ * ∫ k in Ioi 0, k * sin (‖x‖ * k) * W k := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [rotate]
  set r := ‖x‖
  -- pass to the product
  let F : ℝ × E2 → ℝ := fun p => W (√(p.1 ^ 2 + ‖p.2‖ ^ 2)) * cos (r * p.1)
  have hF : ∀ ξ : E3, F (split ξ) = W ‖ξ‖ * cos (r * ξ 0) := fun ξ => by
    simp only [F, split_norm]; rfl
  have hWint : Integrable (fun ξ : E3 => W ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3)]
    simpa using h2
  have hI3 : Integrable (fun ξ : E3 => W ‖ξ‖ * cos (r * ξ 0)) := by
    refine hWint.mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun ξ : E3 => cos (r * ξ 0)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by simpa using abs_cos_le_one _
  have hFi : Integrable F (volume.prod volume) := by
    have := (split_preserving.integrable_comp_emb split.measurableEmbedding (g := F)).1
      (by simpa only [Function.comp_def, hF] using hI3)
    exact this
  have e1 : ∫ ξ : E3, W ‖ξ‖ * cos (r * ξ 0) = ∫ p, F p ∂(volume.prod volume) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hF)]
    exact split_preserving.integral_comp' F
  rw [e1, integral_prod F hFi]
  -- inner plane integral
  let G : ℝ → ℝ → ℝ := fun z k => (Ioo (-k) k).indicator (fun z => cos (r * z)) z * (k * W k)
  have e2 : ∀ᵐ z : ℝ, ∫ w : E2, F (z, w) = 2 * π * ∫ k in Ioi 0, G z k := by
    have : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with z hz
    simp only [F]
    rw [integral_mul_const, plane_integral W hW h1 hz]
    have : ∫ k in Ioi 0, G z k = ∫ k in Ioi |z|, cos (r * z) * (k * W k) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; ext k
      by_cases hk : |z| < k
      · have h0 : 0 < k := (abs_nonneg z).trans_lt hk
        have hm : z ∈ Ioo (-k) k := abs_lt.1 hk
        simp [G, hk, h0, hm]
      · have hm : z ∉ Ioo (-k) k := fun h => hk (abs_lt.2 h)
        have h0 : G z k = 0 := by simp only [G, indicator_of_notMem hm, zero_mul]
        simp [h0, hk, indicator]
    rw [this, integral_const_mul]; ring
  rw [integral_congr_ae e2, integral_const_mul]
  have hGi : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry G)
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hs : MeasurableSet {p : ℝ × ℝ | -p.2 < p.1 ∧ p.1 < p.2} :=
        (measurableSet_lt (measurable_snd.neg) measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd)
      have : Function.uncurry G = {p : ℝ × ℝ | -p.2 < p.1 ∧ p.1 < p.2}.indicator
          (fun p => cos (r * p.1) * (p.2 * W p.2)) := by
        ext ⟨z, k⟩
        by_cases h : -k < z ∧ z < k <;> simp [G, indicator, h]
      rw [this]
      exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        cos (r * p.1) * (p.2 * W p.2)).measurable.indicator hs).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    have hb : ∀ k : ℝ, Integrable (fun z => (Ioo (-k) k).indicator (fun z => cos (r * z)) z) := by
      intro k
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact ((by fun_prop : Continuous fun z => cos (r * z)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    refine ⟨Filter.Eventually.of_forall fun k => (hb k).mul_const (k * W k), ?_⟩
    refine Integrable.mono' (g := fun k => 2 * ‖k ^ 2 * W k‖) (h2.norm.const_mul 2)
      hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk : 0 < k := hk
    have hle : ∫ z, ‖(Ioo (-k) k).indicator (fun z => cos (r * z)) z‖ ≤ 2 * k := by
      calc _ ≤ ∫ z, (Ioo (-k) k).indicator (fun _ => (1:ℝ)) z := by
            refine integral_mono (hb k).norm ?_ fun z => ?_
            · exact (integrable_indicator_iff measurableSet_Ioo).2 (by simp)
            · by_cases h : z ∈ Ioo (-k) k <;> simp [indicator, h, abs_cos_le_one]
        _ = 2 * k := by
            rw [integral_indicator measurableSet_Ioo]; simp [hk.le]; ring
    have hn : (0:ℝ) ≤ ∫ z, ‖(Ioo (-k) k).indicator (fun z => cos (r * z)) z‖ :=
      integral_nonneg fun _ => norm_nonneg _
    simp only [Function.uncurry, G, norm_mul, integral_mul_const]
    have hkn : ‖k‖ = k := Real.norm_of_nonneg hk.le
    simp only [norm_norm, norm_pow, hkn, Real.norm_of_nonneg hn]
    nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hk.le (norm_nonneg (W k)))]
  rw [integral_integral_swap hGi, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
  simp only [G]
  rw [integral_mul_const, slab_cos hr hk]
  field_simp; ring

end LJ
