import LJStability.Cert
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Radial integrals `∫ κ^n e^{-κ} sin(rκ)` and the closed form of the transform. -/

open MeasureTheory Set Real

namespace LJ

/-- `∫₀^∞ κ^n e^{-κ}·(cos, sin)(rκ)`. -/
noncomputable def Jc (r : ℝ) (n : ℕ) : ℝ := ∫ k in Ioi 0, k ^ n * exp (-k) * cos (r * k)
noncomputable def Js (r : ℝ) (n : ℕ) : ℝ := ∫ k in Ioi 0, k ^ n * exp (-k) * sin (r * k)

lemma int_pow_exp (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := n + 1) (by positivity)
  refine h.congr_fun (fun k _ => ?_) measurableSet_Ioi
  simp [mul_comm]

lemma int_pow_exp_bdd (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * f k) (Ioi 0) :=
  (int_pow_exp n).mul_bdd (c := 1) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)

lemma ic (r : ℝ) (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * cos (r * k)) (Ioi 0) :=
  int_pow_exp_bdd n (by fun_prop) fun _ => abs_cos_le_one _
lemma is (r : ℝ) (n : ℕ) : IntegrableOn (fun k : ℝ => k ^ n * exp (-k) * sin (r * k)) (Ioi 0) :=
  int_pow_exp_bdd n (by fun_prop) fun _ => abs_sin_le_one _

lemma tend0 (n : ℕ) {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) :
    Filter.Tendsto (fun k : ℝ => k ^ n * exp (-k) * f k) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Filter.eventually_ge_atTop 0] with k hk
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hb k)

/-- Integration by parts, cosine: `J_c(n+1) = (n+1) J_c(n) - r J_s(n+1)`; same for the sine. -/
lemma stepc (r : ℝ) (n : ℕ) : Jc r (n + 1) = (n + 1) * Jc r n - r * Js r (n + 1) := by
  have hd : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ (n + 1) * exp (-k) * cos (r * k))
      ((n + 1) * (k ^ n * exp (-k) * cos (r * k)) - k ^ (n + 1) * exp (-k) * cos (r * k)
        - r * (k ^ (n + 1) * exp (-k) * sin (r * k))) k := by
    intro k _
    have h1 := hasDerivAt_pow (n + 1) k
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => cos (r * k)) (-sin (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).cos
    convert (h1.mul h2).mul h3 using 1
    simp only [Pi.mul_apply, Nat.add_sub_cancel]
    push_cast; ring
  have hi := (((ic r n).const_mul (n + 1 : ℝ)).sub (ic r (n + 1))).sub ((is r (n + 1)).const_mul r)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (tend0 (n + 1) fun _ => abs_cos_le_one _)
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul] at h
  · simp only [Jc, Js]; simp at h; linarith
  · exact (ic r n).const_mul _
  · exact ic r (n + 1)
  · exact ((ic r n).const_mul _).sub (ic r (n + 1))
  · exact (is r (n + 1)).const_mul _

lemma steps (r : ℝ) (n : ℕ) : Js r (n + 1) = (n + 1) * Js r n + r * Jc r (n + 1) := by
  have hd : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ (n + 1) * exp (-k) * sin (r * k))
      ((n + 1) * (k ^ n * exp (-k) * sin (r * k)) - k ^ (n + 1) * exp (-k) * sin (r * k)
        + r * (k ^ (n + 1) * exp (-k) * cos (r * k))) k := by
    intro k _
    have h1 := hasDerivAt_pow (n + 1) k
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => sin (r * k)) (cos (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).sin
    convert (h1.mul h2).mul h3 using 1
    simp only [Pi.mul_apply, Nat.add_sub_cancel]
    push_cast; ring
  have hi := (((is r n).const_mul (n + 1 : ℝ)).sub (is r (n + 1))).add ((ic r (n + 1)).const_mul r)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi (tend0 (n + 1) fun _ => abs_sin_le_one _)
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul] at h
  · simp only [Jc, Js]; simp at h; linarith
  · exact (is r n).const_mul _
  · exact is r (n + 1)
  · exact ((is r n).const_mul _).sub (is r (n + 1))
  · exact (ic r (n + 1)).const_mul _

lemma base (r : ℝ) : Jc r 0 = 1 / (1 + r ^ 2) ∧ Js r 0 = r / (1 + r ^ 2) := by
  have hd1 : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ 0 * exp (-k) * cos (r * k))
      (-(k ^ 0 * exp (-k) * cos (r * k)) - r * (k ^ 0 * exp (-k) * sin (r * k))) k := by
    intro k _
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => cos (r * k)) (-sin (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).cos
    simp only [pow_zero, one_mul]
    convert h2.mul h3 using 1; ring
  have hd2 : ∀ k ∈ Ici (0:ℝ), HasDerivAt (fun k : ℝ => k ^ 0 * exp (-k) * sin (r * k))
      (-(k ^ 0 * exp (-k) * sin (r * k)) + r * (k ^ 0 * exp (-k) * cos (r * k))) k := by
    intro k _
    have h2 : HasDerivAt (fun k : ℝ => exp (-k)) (-exp (-k)) k := by
      simpa using (hasDerivAt_neg k).exp
    have h3 : HasDerivAt (fun k : ℝ => sin (r * k)) (cos (r * k) * r) k := by
      simpa using ((hasDerivAt_id k).const_mul r).sin
    simp only [pow_zero, one_mul]
    convert h2.mul h3 using 1; ring
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' hd1 ((ic r 0).neg.sub ((is r 0).const_mul r))
    (tend0 0 fun _ => abs_cos_le_one _)
  have e2 := integral_Ioi_of_hasDerivAt_of_tendsto' hd2 ((is r 0).neg.add ((ic r 0).const_mul r))
    (tend0 0 fun _ => abs_sin_le_one _)
  have n1 : IntegrableOn (fun k : ℝ => -(k ^ 0 * exp (-k) * cos (r * k))) (Ioi 0) := (ic r 0).neg
  have n2 : IntegrableOn (fun k : ℝ => -(k ^ 0 * exp (-k) * sin (r * k))) (Ioi 0) := (is r 0).neg
  rw [integral_sub n1 ((is r 0).const_mul r), integral_neg, integral_const_mul] at e1
  rw [integral_add n2 ((ic r 0).const_mul r), integral_neg, integral_const_mul] at e2
  change -Jc r 0 - r * Js r 0 = _ at e1
  change -Js r 0 + r * Jc r 0 = _ at e2
  simp at e1 e2
  have hp : (1 + r ^ 2) ≠ 0 := by positivity
  constructor
  · rw [eq_div_iff hp]; linear_combination (-1 : ℝ) * e1 + r * e2
  · rw [eq_div_iff hp]; linear_combination (-r) * e1 - e2

/-- Closed form of the moments through the polynomials `SC`. -/
lemma closed (r : ℝ) (n : ℕ) :
    Jc r n * (1 + r ^ 2) ^ (n + 1) = fact n * ev (SC (n + 1)).2 (r ^ 2) ∧
    Js r n * (1 + r ^ 2) ^ (n + 1) = fact n * (r * ev (SC (n + 1)).1 (r ^ 2)) := by
  have hp : (1 + r ^ 2) ≠ 0 := by positivity
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := base r
    rw [h1, h2]
    constructor <;> simp [SC, fact, add, smul] <;> field_simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have sc := stepc r n
    have ss := steps r n
    have a1 : Jc r (n + 1) * (1 + r ^ 2) = (n + 1) * (Jc r n - r * Js r n) := by
      linear_combination sc - r * ss
    have a2 : Js r (n + 1) * (1 + r ^ 2) = (n + 1) * (Js r n + r * Jc r n) := by
      linear_combination ss + r * sc
    have e1 : ev (SC (n + 2)).2 (r ^ 2) = ev (SC (n + 1)).2 (r ^ 2)
        - r ^ 2 * ev (SC (n + 1)).1 (r ^ 2) := by
      rw [SC]; simp only [ev_add, ev_cons, ev_smul]; push_cast; ring
    have e2 : ev (SC (n + 2)).1 (r ^ 2) = ev (SC (n + 1)).1 (r ^ 2)
        + ev (SC (n + 1)).2 (r ^ 2) := by
      rw [SC]; simp only [ev_add]
    have f : (fact (n + 1) : ℝ) = (n + 1) * fact n := by simp [fact]
    constructor
    · rw [e1, f]
      linear_combination (1 + r ^ 2) ^ (n + 1) * a1 + (n + 1) * h1 - (n + 1) * r * h2
    · rw [e2, f]
      linear_combination (1 + r ^ 2) ^ (n + 1) * a2 + (n + 1) * h2 + (n + 1) * r * h1

lemma moment0 (n : ℕ) : ∫ k in Ioi (0:ℝ), k ^ n * exp (-k) = fact n := by
  have h := (closed 0 n).1
  have hs : ∀ m, ev (SC m).2 0 = 1 := by
    intro m
    induction m with
    | zero => simp [SC]
    | succ m ih => rw [SC]; simp [ih]
  simpa [Jc, hs] using h

end LJ
