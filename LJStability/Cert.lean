import LJStability.Data

/-! The algebraic half of the proof: two polynomial inequalities checked by the kernel. -/

namespace LJ

/-- Full list for the radial weight: `κ² p(κ)`. -/
def qc : List ℤ := 0 :: 0 :: pc

/-- `(S_m, C_m)` as polynomials in `Y = r²`, where `(1 + i r)^m = C_m + i r S_m`. -/
def SC : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | m + 1 => let t := SC m; (add t.1 t.2, add t.2 (0 :: smul (-1) t.1))

def fact : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sumG : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a :: l, n => add (smul (a * fact (n + 1)) (mul (SC (n + 2)).1 (pow [1, 1] l.length)))
      (sumG l (n + 1))

def orig : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: l, n => a * fact (n + 2) + orig l (n + 1)

/-- Numerator of `V(s r) - g(r)`, with `s = 11/10`, `Y = r²`. -/
def bigQ : List ℤ :=
  add (smul den (mul [10 ^ 12, 0, 0, -2 * 10 ^ 6 * 11 ^ 6] (pow [1, 1] (qc.length + 1))))
    (smul (-11 ^ 12) (mul [0, 0, 0, 0, 0, 0, 1] (sumG qc 0)))

theorem check_p : check pc 0 1 cutsP = true := by decide +kernel
theorem check_Q : check bigQ 0 1 cutsQ = true := by decide +kernel
theorem orig_le : 10000 * orig qc 0 ≤ 2 * 91773 * den := by decide +kernel

/-- Control: the same test must reject a slightly smaller constant. -/
theorem orig_control : ¬ 10000 * orig qc 0 ≤ 2 * 91772 * den := by decide +kernel

theorem p_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev pc x := check_sound check_p (by simpa using hx)
theorem Q_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev bigQ x := check_sound check_Q (by simpa using hx)

#print axioms Q_nonneg
end LJ
