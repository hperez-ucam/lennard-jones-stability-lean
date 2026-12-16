import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Integer polynomials as lists (low degree first), with a kernel-computable positivity test. -/

namespace LJ

/-- Value of the polynomial `l` at `x`. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: smul c p

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

def pow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

@[simp] lemma ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] lemma ev_cons (a : ℤ) (l : List ℤ) (x : ℝ) : ev (a :: l) x = a + x * ev l x := rfl

@[simp] lemma ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_smul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (smul c p) x = c * ev p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_mul (p q : List ℤ) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp only [mul, ev_add, ev_smul, ev_cons, ih]; push_cast; ring

@[simp] lemma ev_pow (p : List ℤ) (n : ℕ) (x : ℝ) : ev (pow p n) x = ev p x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, ev_mul, ih]; ring

def nonneg : List ℤ → Bool
  | [] => true
  | a :: l => decide (0 ≤ a) && nonneg l

lemma ev_nonneg {l : List ℤ} (h : nonneg l = true) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ev l u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have h2 := ih h.2
    rw [ev_cons]; positivity

/-- Homogeneous substitution `x = num/den`: returns `(den^len * p(num/den), den^len)`. -/
def hom (num den : List ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a :: l =>
    let r := hom num den l
    (add (smul a (mul den r.2)) (mul num r.1), mul den r.2)

lemma hom_spec (num den l : List ℤ) (u x : ℝ) (hx : ev num u = x * ev den u) :
    ev (hom num den l).2 u = ev den u ^ l.length ∧
    ev (hom num den l).1 u = ev den u ^ l.length * ev l x := by
  induction l with
  | nil => simp [hom]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp only [hom, ev_mul, h1, List.length_cons]; ring
    · simp only [hom, ev_add, ev_smul, ev_mul, h1, h2, hx, ev_cons, List.length_cons]; ring

/-- Is `p ≥ 0` on `[A/C, B/E)` (with `E = 0` meaning `+∞`)?  Sufficient test. -/
def testIv (p : List ℤ) (A C B E : ℤ) : Bool := nonneg (hom [A, B] [C, E] p).1

lemma testIv_sound {p : List ℤ} {A C B E : ℤ} (h : testIv p A C B E = true)
    (hC : 0 < C) (hE : 0 ≤ E) {x : ℝ} (hA : (A:ℝ) ≤ x * C) (hB : x * E < B) : 0 ≤ ev p x := by
  have hd : (0:ℝ) < B - x * E := by linarith
  set u : ℝ := (x * C - A) / (B - x * E) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hue : u * (B - x * E) = x * C - A := div_mul_cancel₀ _ hd.ne'
  have hx : ev [A, B] u = x * ev [C, E] u := by
    simp only [ev_cons, ev_nil]; linarith
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hE' : (0:ℝ) ≤ E := by exact_mod_cast hE
  have hden : 0 < ev [C, E] u := by simp only [ev_cons, ev_nil]; nlinarith [mul_nonneg hu0 hE']
  have h1 := ev_nonneg h hu0
  rw [(hom_spec _ _ p u x hx).2] at h1
  exact nonneg_of_mul_nonneg_right h1 (pow_pos hden _)

/-- `p ≥ 0` on `[A/C, ∞)`, cutting at the listed points `B/E`. -/
def check (p : List ℤ) (A C : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (0 < C) && testIv p A C 1 0
  | (B, E) :: l => decide (0 < C) && decide (0 < E) && testIv p A C B E && check p B E l

theorem check_sound {p : List ℤ} {cuts : List (ℤ × ℤ)} {A C : ℤ} (h : check p A C cuts = true)
    {x : ℝ} (hA : (A:ℝ) ≤ x * C) : 0 ≤ ev p x := by
  induction cuts generalizing A C with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact testIv_sound h.2 h.1 le_rfl hA (by simp)
  | cons be l ih =>
    obtain ⟨B, E⟩ := be
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hC, hE⟩, ht⟩, hr⟩ := h
    by_cases hx : x * E < B
    · exact testIv_sound ht hC hE.le hA hx
    · exact ih hr (not_lt.1 hx)

end LJ
