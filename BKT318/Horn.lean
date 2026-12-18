module

public import BKT318.HornDef
public import BKT318.HornSupport
public import BKT318.HornFermat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Horn's form is not a sum of squares in the rational group ring

We use the same odd-cycle argument as Example 3.4. The coefficients in the
group ring are tested against arbitrary functions, a format well suited to the
finite-dimensional separation argument.
-/

public section
noncomputable section

open Finset

namespace BKT
namespace Horn

variable {ι : Type} [Fintype ι] {m : ℕ} {r : ℝ} {q : ι → Exp} {c : Fin m → ι → ℝ}

private def power (d : ℕ) (u : ℚ) : ℕ := ((d : ℚ) * u).num.toNat

private def Cleared (d : ℕ) (q : Exp) : Prop :=
  ∀ i, (power d (q i) : ℚ) = (d : ℚ) * q i

private theorem cleared_of_dvd {d : ℕ} {u : ℚ} (hu : 0 ≤ u) (hd : u.den ∣ d) :
    (power d u : ℚ) = (d : ℚ) * u := by
  obtain ⟨k, rfl⟩ := hd
  have he : ((u.den * k : ℕ) : ℚ) * u = ((u.num.toNat * k : ℕ) : ℚ) := by
    have hu' : (u.num.toNat : ℚ) = (u.num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hu)]
    rw [Nat.cast_mul, Nat.cast_mul, hu', ← Rat.mul_den_eq_num]
    ring
  simp only [power, he, Rat.num_natCast, Int.toNat_natCast]

private theorem cleared_e (d : ℕ) (i : Fin 5) : Cleared d (e i) := by
  intro j
  by_cases h : j = i <;> simp [power, e, h]

private theorem cleared_add {d : ℕ} {a b : Exp} (ha : Cleared d a) (hb : Cleared d b) (i : Fin 5) :
    power d ((a + b) i) = power d (a i) + power d (b i) := by
  have h : (d : ℚ) * (a + b) i = ((power d (a i) + power d (b i) : ℕ) : ℚ) := by
    rw [Pi.add_apply, mul_add, Nat.cast_add, ha, hb]
  conv_lhs => unfold power; rw [h, Rat.num_natCast, Int.toNat_natCast]

private def mono (d : ℕ) (x : Fin 5 → ℝ) (a : Exp) : ℝ := ∏ j, x j ^ power d (a j)

private theorem mono_e (d : ℕ) (x : Fin 5 → ℝ) (i : Fin 5) : mono d x (e i) = x i ^ d := by
  unfold mono
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ ?_)]
  · simp [power, e]
  · simp [power, e, hj]

private theorem mono_add {d : ℕ} {a b : Exp} (ha : Cleared d a) (hb : Cleared d b)
    (x : Fin 5 → ℝ) : mono d x (a+b) = mono d x a * mono d x b := by
  simp only [mono, cleared_add ha hb, pow_add, prod_mul_distrib]

/-- Clear all rational denominators in a hypothetical sum-of-squares identity. -/
private theorem polynomial_identity (hq : Function.Injective q) (hs : Identity q c r) :
    ∃ (d : ℕ) (a : ι → Fin 5 → ℕ), 0 < d ∧
      (∀ k t, c k t ≠ 0 → ∑ i, a t i = d) ∧
      ∀ x : Fin 5 → ℝ, r * (∑ i, ∑ j, horn i j * x i ^ d * x j ^ d) =
        ∑ k, (∑ t, c k t * ∏ j, x j ^ a t j) ^ 2 := by
  let d := ∏ t, ∏ i, (q t i).den
  let a := fun t i ↦ power d (q t i)
  have hc (k : Fin m) (t : ι) (ht : c k t ≠ 0) : Cleared d (q t) := by
    intro i
    exact cleared_of_dvd ((support hq hs k t ht).1 i)
      (dvd_trans (dvd_prod_of_mem (fun j ↦ (q t j).den) (mem_univ i))
        (dvd_prod_of_mem (fun v ↦ ∏ j, (q v j).den) (mem_univ t)))
  refine ⟨d, a, prod_pos (fun _ _ ↦ prod_pos (fun _ _ ↦ Rat.den_pos _)), ?_, ?_⟩
  · intro k t ht
    apply Nat.cast_injective (R := ℚ)
    have H := hc k t ht
    unfold Cleared at H
    simp only [a, Nat.cast_sum, H, ← mul_sum, (support hq hs k t ht).2, mul_one]
  intro x
  have hL (i j : Fin 5) : horn i j * mono d x (e i + e j) =
      horn i j * x i ^ d * x j ^ d := by
    rw [mono_add (cleared_e _ _) (cleared_e _ _), mono_e, mono_e, mul_assoc]
  have hR (k : Fin m) (i j : ι) : c k i * c k j * mono d x (q i + q j) =
      c k i * mono d x (q i) * (c k j * mono d x (q j)) := by
    by_cases hi : c k i = 0
    · simp [hi]
    by_cases hj : c k j = 0
    · simp [hj]
    rw [mono_add (hc k i hi) (hc k j hj)]
    ring
  have h := hs (mono d x)
  simp only [hL, hR, ← mul_sum, ← sum_mul] at h
  simpa only [mono, a, pow_two] using h

private def triple (i : Fin 5) (x y z : ℝ) (j : Fin 5) : ℝ :=
  if j = i then x else if j = i+1 then y else if j = i+2 then z else 0

private def vertex (i j : Fin 5) : ℝ := if j = i then 1 else 0

private theorem triple_one (i : Fin 5) : triple i 1 0 0 = vertex i := by
  ext j
  simp [triple, vertex]

private theorem triple_two (i : Fin 5) : triple i 0 1 0 = vertex (i+1) := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [triple, vertex, Fin.reduceFinMk]

private theorem triple_pow {d : ℕ} (hd : 0 < d) (i : Fin 5) (x y z : ℝ) :
    (∑ j, ∑ k, horn j k * triple i x y z j ^ d * triple i x y z k ^ d) =
      (x^d - y^d + z^d)^2 := by
  rw [horn_eq (fun j ↦ triple i x y z j ^ d)]
  fin_cases i <;> norm_num [triple, Fin.reduceFinMk, zero_pow hd.ne'] <;> ring

private theorem triple_prod (a : Fin 5 → ℕ) (i : Fin 5) (x y z : ℝ) :
    (∏ j, triple i x y z j ^ a j) =
      (0 : ℝ) ^ a (i+3) * 0 ^ a (i+4) * x ^ a i * y ^ a (i+1) * z ^ a (i+2) := by
  fin_cases i <;> norm_num [Fin.prod_univ_succ, triple, Fin.reduceFinMk] <;> ring

private theorem no_polynomial {d : ℕ} (hd : 0 < d) (a : ι → Fin 5 → ℕ)
    (ht : ∀ k t, c k t ≠ 0 → ∑ i, a t i = d)
    (h : ∀ x : Fin 5 → ℝ, r * (∑ i, ∑ j, horn i j * x i ^ d * x j ^ d) =
        ∑ k, (∑ t, c k t * ∏ j, x j ^ a t j) ^ 2) : r = 0 := by
  let g (k : Fin m) (x : Fin 5 → ℝ) := ∑ t, c k t * ∏ j, x j ^ a t j
  have hedge (k : Fin m) (i : Fin 5) : g k (vertex i) + g k (vertex (i+1)) = 0 := by
    let u (t : ι) := c k t * (0 : ℝ) ^ a t (i+3) * 0 ^ a t (i+4)
    have htr (x y z : ℝ) : g k (triple i x y z) =
        ∑ t, u t * x ^ a t i * y ^ a t (i+1) * z ^ a t (i+2) := by
      exact sum_congr rfl fun t _ ↦ by rw [triple_prod]; unfold u; ring
    rw [← triple_one i, ← triple_two i, htr, htr]
    simp only [one_pow, mul_one]
    apply fermat_edge hd (fun t ↦ a t i) (fun t ↦ a t (i+1)) (fun t ↦ a t (i+2)) u
    · intro t hu
      have hct := ht k t (fun h₀ ↦ hu (by simp [u, h₀]))
      have h₃ : a t (i+3) = 0 := by
        by_contra h₀
        exact hu (by simp [u, zero_pow h₀])
      have h₄ : a t (i+4) = 0 := by
        by_contra h₀
        exact hu (by simp [u, zero_pow h₀])
      fin_cases i <;> norm_num [Fin.sum_univ_succ, Fin.reduceFinMk] at hct h₃ h₄ ⊢ <;> omega
    · intro x z hx
      have he := h (triple i x 1 z)
      rw [triple_pow hd, one_pow, show x ^ d - 1 + z ^ d = 0 by linarith] at he
      have hh : (∑ l, g l (triple i x 1 z) ^ 2) = 0 := by
        unfold g
        rw [← he]
        ring
      have hz := sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hh k (mem_univ k))
      simpa only [htr, one_pow, mul_one] using hz
  have hz (k : Fin m) : g k (vertex 0) = 0 := by
    have h₀ := hedge k 0
    have h₁ := hedge k 1
    have h₂ := hedge k 2
    have h₃ := hedge k 3
    have h₄ := hedge k 4
    norm_num [Fin.reduceFinMk] at h₀ h₁ h₂ h₃ h₄
    linarith
  have he := h (triple 0 1 0 0)
  rw [triple_pow hd, triple_one] at he
  change r * ((1 : ℝ)^d - 0^d + 0^d)^2 = ∑ k, g k (vertex 0) ^ 2 at he
  simpa [hz] using he

end Horn

/-- Example 3.4 in a homogeneous separation form. No positive multiple of
Horn's form is an SOS in the rational group ring, and no nontrivial SOS is zero. -/
theorem horn_no_sos {ι : Type} [Fintype ι] (q : ι → Fin 5 → ℚ) (hq : Function.Injective q)
    (m : ℕ) (c : Fin m → ι → ℝ) (r : ℝ) (_hr : 0 ≤ r)
    (hs : ∀ F : (Fin 5 → ℚ) → ℝ, r * (∑ i, ∑ j, horn i j * F (e i + e j)) =
      ∑ k, ∑ i, ∑ j, c k i * c k j * F (q i + q j)) : r = 0 ∧ c = 0 := by
  obtain ⟨d, a, hd, ht, h⟩ := Horn.polynomial_identity hq (c := c) (r := r) hs
  have hz := Horn.no_polynomial hd a ht h
  subst r
  exact ⟨rfl, Horn.zero_coeff hq hs⟩

end BKT
