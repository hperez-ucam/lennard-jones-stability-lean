import LJStability.Radial
import LJStability.Moments

/-!
# A lower bound for the three-dimensional Lennard-Jones energy per particle

For `V(r) = r⁻¹² - 2 r⁻⁶` and any `N` distinct points of `ℝ³`,
`∑_{i<j} V(|xᵢ - xⱼ|) ≥ -9.1773 N`.

Method: linear-programming (Cohn–Elkies, Cohn–Kumar) bound with a positive-definite minorant.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace LJ

/-- Lennard-Jones potential, minimum `-1` at `r = 1`. -/
noncomputable def V (r : ℝ) : ℝ := 1 / r ^ 12 - 2 / r ^ 6

/-- Radial weight on the Fourier side. -/
noncomputable def W (k : ℝ) : ℝ := ev qc k * exp (-k)

lemma ev_continuous (l : List ℤ) : Continuous (ev l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

lemma W_continuous : Continuous W := by
  unfold W; exact (ev_continuous _).mul (by fun_prop)

lemma W_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ W k := by
  have h : ev qc k = k ^ 2 * ev pc k := by simp [qc]; ring
  unfold W; rw [h]
  have := p_nonneg hk
  positivity

/-- `G(l, n, r) = ∑ a_j (n+j+1)! S_{n+j+2}(r²)/(1+r²)^{n+j+2}`, in integral form. -/
lemma int_list (l : List ℤ) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    IntegrableOn (fun k : ℝ => k ^ n * ev l k * exp (-k) * f k) (Ioi 0) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have h1 := (int_pow_exp_bdd n hf hb).const_mul (a : ℝ)
    have h2 : IntegrableOn (fun k : ℝ => (a : ℝ) * (k ^ n * exp (-k) * f k)
        + k ^ (n + 1) * ev l k * exp (-k) * f k) (Ioi 0) := Integrable.add h1 (ih (n + 1))
    refine h2.congr_fun (fun k _ => ?_) measurableSet_Ioi
    simp only [ev_cons]; ring

lemma sin_list (r : ℝ) (l : List ℤ) (n : ℕ) :
    (∫ k in Ioi 0, k ^ (n + 1) * ev l k * exp (-k) * sin (r * k)) * (1 + r ^ 2) ^ (n + l.length + 1)
      = r * ev (sumG l n) (r ^ 2) := by
  induction l generalizing n with
  | nil => simp [sumG]
  | cons a l ih =>
    have hs : ∀ m, Integrable (fun k => k ^ m * ev l k * exp (-k) * sin (r * k))
        (volume.restrict (Ioi 0)) := fun m => int_list l m (by fun_prop) fun _ => abs_sin_le_one _
    have e : ∫ k in Ioi 0, k ^ (n + 1) * ev (a :: l) k * exp (-k) * sin (r * k)
        = a * Js r (n + 1) + ∫ k in Ioi 0, k ^ (n + 1 + 1) * ev l k * exp (-k) * sin (r * k) := by
      rw [Js, ← integral_const_mul, ← integral_add ((is r (n + 1)).const_mul _) (hs _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [ev_cons]; ring
    have h1 := (closed r (n + 1)).2
    have h2 := ih (n + 1)
    have hp : ev [1, 1] (r ^ 2) = 1 + r ^ 2 := by simp
    rw [e, sumG]
    simp only [ev_add, ev_smul, ev_mul, ev_pow, hp, List.length_cons]
    push_cast
    have x1 : (1 + r ^ 2) ^ (n + (l.length + 1) + 1)
        = (1 + r ^ 2) ^ (n + 1 + 1) * (1 + r ^ 2) ^ l.length := by ring
    have x2 : (1 + r ^ 2) ^ (n + (l.length + 1) + 1)
        = (1 + r ^ 2) ^ (n + 1 + l.length + 1) := by ring
    rw [add_mul]
    nth_rewrite 1 [x1]
    rw [x2, h2]
    linear_combination (a : ℝ) * (1 + r ^ 2) ^ l.length * h1

lemma orig_list (l : List ℤ) (n : ℕ) :
    ∫ k in Ioi (0:ℝ), k ^ (n + 2) * ev l k * exp (-k) = orig l n := by
  induction l generalizing n with
  | nil => simp [orig]
  | cons a l ih =>
    have hs : Integrable (fun k => k ^ (n + 1 + 2) * ev l k * exp (-k))
        (volume.restrict (Ioi 0)) := by
      have h : IntegrableOn (fun k => k ^ (n + 1 + 2) * ev l k * exp (-k)) (Ioi 0) := by
        simpa using int_list l (n + 1 + 2) (f := fun _ => 1) continuous_const (by simp)
      exact h
    rw [orig]; push_cast
    rw [← ih (n + 1), ← moment0, ← integral_const_mul,
      ← integral_add ((int_pow_exp (n + 2)).const_mul _) hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [ev_cons]; ring

lemma W_int (m : ℕ) : IntegrableOn (fun k => k ^ m * W k) (Ioi 0) := by
  refine (int_list qc m (f := fun _ => 1) continuous_const (by simp)).congr_fun
    (fun k _ => ?_) measurableSet_Ioi
  simp only [W]; ring

/-- The positive-definite function. -/
noncomputable def H (x : E3) : ℝ := ∫ ξ : E3, W ‖ξ‖ * cos ⟪x, ξ⟫

lemma W_integrable : Integrable (fun ξ : E3 => W ‖ξ‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure E3)]
  simpa using W_int 2

lemma H_zero : H 0 = 4 * π * orig qc 0 := by
  have h := integral_fun_norm_addHaar (volume : Measure E3) W
  have hb : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three]
    positivity
  have hm := orig_list qc 0
  simp only [H, inner_zero_left, cos_zero, mul_one]
  rw [h, hb]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have : ∫ y in Ioi (0:ℝ), y ^ (3 - 1) * W y = orig qc 0 := by
    rw [← hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [W]; ring
  rw [this]; push_cast; ring

/-- The minorant inequality `g ≤ V`, with `s = 11/10`. -/
lemma H_le {x : E3} (hx : x ≠ 0) : H x ≤ 4 * π * den * V (11 / 10 * ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := radial_fourier W W_continuous (by simpa using W_int 1) (W_int 2) hx
  rw [H, h]
  set r := ‖x‖
  have hI : ∫ k in Ioi 0, k * sin (r * k) * W k
      = ∫ k in Ioi 0, k ^ (0 + 1) * ev qc k * exp (-k) * sin (r * k) :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by simp only [W]; ring)
  have hs := sin_list r qc 0
  rw [← hI] at hs
  set I := ∫ k in Ioi 0, k * sin (r * k) * W k
  have hQ := Q_nonneg (sq_nonneg r)
  have hp : ev [1, 1] (r ^ 2) = 1 + r ^ 2 := by simp
  simp only [bigQ, ev_add, ev_smul, ev_mul, ev_pow, hp] at hQ
  set T := ev (sumG qc 0) (r ^ 2)
  set m := qc.length + 1 with hm
  have hm' : 0 + qc.length + 1 = m := by omega
  rw [hm'] at hs
  have hP : 0 < (1 + r ^ 2) ^ m := by positivity
  have hIr : I / r * (1 + r ^ 2) ^ m = T := by
    rw [div_mul_eq_mul_div, hs]; field_simp
  have key : I / r ≤ den * V (11 / 10 * r) := by
    have e : (den * V (11 / 10 * r) - I / r) * ((1 + r ^ 2) ^ m * (11 ^ 12 * r ^ 12))
        = den * (10 ^ 12 - 2 * 10 ^ 6 * 11 ^ 6 * r ^ 6) * (1 + r ^ 2) ^ m
          - 11 ^ 12 * r ^ 12 * T := by
      rw [← hIr]
      have : (den * V (11 / 10 * r)) * (11 ^ 12 * r ^ 12)
          = den * (10 ^ 12 - 2 * 10 ^ 6 * 11 ^ 6 * r ^ 6) := by
        unfold V; field_simp
      linear_combination (1 + r ^ 2) ^ m * this
    have hq : 0 ≤ (den * V (11 / 10 * r) - I / r) * ((1 + r ^ 2) ^ m * (11 ^ 12 * r ^ 12)) := by
      rw [e]
      simp only [ev_cons, ev_nil] at hQ
      push_cast at hQ
      refine hQ.trans_eq ?_
      ring
    have := nonneg_of_mul_nonneg_left hq (by positivity)
    linarith
  calc 4 * π / r * I = 4 * π * (I / r) := by ring
    _ ≤ 4 * π * (den * V (11 / 10 * r)) := by gcongr
    _ = _ := by ring

lemma H_integrable (x : E3) : Integrable (fun ξ : E3 => W ‖ξ‖ * cos ⟪x, ξ⟫) :=
  W_integrable.mul_bdd (c := 1)
    (by fun_prop : Continuous fun ξ : E3 => cos ⟪x, ξ⟫).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simpa using abs_cos_le_one _)

/-- `H` is positive definite. -/
lemma H_posdef {N : ℕ} (y : Fin N → E3) : 0 ≤ ∑ i, ∑ j, H (y i - y j) := by
  have e : ∑ i, ∑ j, H (y i - y j)
      = ∫ ξ : E3, W ‖ξ‖ * ((∑ i, cos ⟪y i, ξ⟫) ^ 2 + (∑ i, sin ⟪y i, ξ⟫) ^ 2) := by
    simp only [H]
    have h1 : ∀ i, ∑ j, ∫ ξ : E3, W ‖ξ‖ * cos ⟪y i - y j, ξ⟫
        = ∫ ξ : E3, ∑ j, W ‖ξ‖ * cos ⟪y i - y j, ξ⟫ := fun i =>
      (integral_finsetSum _ fun j _ => H_integrable (y i - y j)).symm
    simp_rw [h1]
    rw [← integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => H_integrable (y i - y j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [inner_sub_left, cos_sub, ← Finset.mul_sum, Finset.sum_add_distrib, sq,
      Finset.sum_mul_sum]
  rw [e]
  exact integral_nonneg fun ξ => mul_nonneg (W_nonneg (norm_nonneg _)) (by positivity)

/-- **Main theorem.** The Lennard-Jones energy of `N` distinct points of `ℝ³` is at least
`-9.1773 N`; each pair is counted once. -/
theorem lennardJones_energy_ge {N : ℕ} (x : Fin N → E3) (hx : Function.Injective x) :
    -(91773 / 10000 : ℝ) * N ≤ ∑ i, ∑ j ∈ Finset.Ioi i, V (dist (x i) (x j)) := by
  set y : Fin N → E3 := fun i => (10 / 11 : ℝ) • x i with hy
  have hden : (0:ℝ) < den := by exact_mod_cast (by decide +kernel : (0:ℤ) < den)
  have hpair : ∀ i j, i ≠ j → H (y i - y j) ≤ 4 * π * den * V (dist (x i) (x j)) := by
    intro i j hij
    have hne : y i - y j ≠ 0 := by
      rw [hy, ← smul_sub]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.2 (hx.ne hij))
    have h := H_le hne
    have hn : 11 / 10 * ‖y i - y j‖ = dist (x i) (x j) := by
      rw [hy, ← smul_sub, norm_smul, dist_eq_norm, Real.norm_of_nonneg (by norm_num)]
      ring
    rwa [hn] at h
  have hdiag : ∑ i, ∑ j, H (y i - y j)
      = N * H 0 + ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H (y j - y i) := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, H (y j - y i) = H 0 + ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H (y j - y i) := by
      intro i
      rw [← Finset.sum_add_sum_compl ({i} : Finset (Fin N))]; simp
    simp_rw [this, Finset.sum_add_distrib]; simp
  have hoff : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), H (y j - y i)
      ≤ ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), 4 * π * den * V (dist (x j) (x i)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      hpair j i (by simpa using hj)
  have hsym : ∑ i, ∑ j ∈ ({i}ᶜ : Finset (Fin N)), 4 * π * den * V (dist (x j) (x i))
      = 4 * π * den * (2 * ∑ i, ∑ j ∈ Finset.Ioi i, V (dist (x i) (x j))) := by
    rw [← Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag
      (fun j i => 4 * π * den * V (dist (x j) (x i)))]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dist_comm (x j) (x i)]; ring
  have hpos := H_posdef y
  rw [hdiag, H_zero] at hpos
  set E := ∑ i, ∑ j ∈ Finset.Ioi i, V (dist (x i) (x j))
  have h1 : 0 ≤ 4 * π * (N * orig qc 0 + 2 * den * E) := by
    have := hoff.trans_eq hsym
    linarith
  have h2 : 0 ≤ (N:ℝ) * orig qc 0 + 2 * den * E :=
    nonneg_of_mul_nonneg_right h1 (by positivity)
  have h3 : (10000:ℝ) * orig qc 0 ≤ 2 * 91773 * den := by exact_mod_cast orig_le
  have h4 : 0 ≤ (den:ℝ) * (91773 / 10000 * N + E) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) N)]
  have := nonneg_of_mul_nonneg_right h4 hden
  linarith

#print axioms lennardJones_energy_ge

end LJ
