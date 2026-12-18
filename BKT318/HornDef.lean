module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The five-cycle Horn form

Subtract the minimum of the five coordinates. What remains is a form on a path,
a square plus four times the product of its endpoints.
-/

@[expose] public section

noncomputable section

namespace BKT

/-- Coordinate exponent vector. -/
def e (i j : Fin 5) : ℚ := if j = i then 1 else 0

/-- Horn's matrix in cyclic order. -/
def horn (i j : Fin 5) : ℝ := if i + 1 = j ∨ j + 1 = i then -1 else 1

theorem horn_symm (i j : Fin 5) : horn i j = horn j i := by
  simp only [horn, or_comm]

/-- The expanded five-cycle quadratic form. -/
theorem horn_eq (x : Fin 5 → ℝ) :
    (∑ i, ∑ j, horn i j * x i * x j) =
      (x 0 + x 1 + x 2 + x 3 + x 4)^2 -
        4 * (x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 0) := by
  norm_num [Fin.sum_univ_succ, horn, Fin.reduceFinMk]
  ring

theorem horn_nonneg (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i, ∑ j, horn i j * x i * x j := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  have hm (j : Fin 5) : 0 ≤ x j - x i := sub_nonneg.mpr (hi j (Finset.mem_univ _))
  have hs : 0 ≤ ∑ j, (x j - x i) := Finset.sum_nonneg fun j _ ↦ hm j
  have he : (∑ j, ∑ k, horn j k * x j * x k) =
      (x (i+1) - x (i+2) + x (i+3) - x (i+4))^2 +
      4 * (x (i+1) - x i) * (x (i+4) - x i) +
      2 * x i * (∑ j, (x j - x i)) + 5 * x i ^ 2 := by
    rw [horn_eq]
    fin_cases i <;> norm_num [Fin.sum_univ_succ, Fin.reduceFinMk] <;> ring
  rw [he]
  have := hx i
  have := hm (i+1)
  have := hm (i+4)
  positivity

end BKT
