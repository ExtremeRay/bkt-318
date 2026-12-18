module

public import BKT318.HornMoment
public import BKT318.Ultra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Rat

/-!
# An ultrapower-valued separating moment sequence

Every finite-support real separator only needs to handle a finite part of
the rational exponent group. Exhaust that group and pass to an ultrapower
to solve all finite non-strict moment conditions simultaneously.
-/

public section

open Filter Finset

namespace BKT

/-- Repeated labels are allowed when the conclusion is positive
semidefiniteness. Combine all coefficients having the same label. -/
private theorem repeated_nonneg {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ι → ι → ℝ)
    (h : ∀ c : ι → ℝ, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * M i j * c j)
    (g : κ → ι) (c : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * M (g i) (g j) * c j := by
  classical
  let d : ι → ℝ := fun x ↦ ∑ i with g i = x, c i
  have hd (p : ι → ℝ) : ∑ x, d x * p x = ∑ i, c i * p (g i) := by
    refine Eq.trans ?_ (univ.sum_fiberwise g (fun i ↦ c i * p (g i)))
    apply sum_congr rfl
    intro x _
    unfold d
    rw [sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  have he : (∑ x, ∑ y, d x * M x y * d y) = ∑ i, ∑ j, c i * M (g i) (g j) * c j := by
    simp only [mul_assoc, ← mul_sum]
    rw [hd (fun x ↦ ∑ y, M x y * d y)]
    refine sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
    simpa only [mul_comm] using hd (fun y ↦ M (g i) y)
  rw [← he]
  by_cases hn : ∃ i, d i ≠ 0
  · exact (h d hn).le
  · push Not at hn
    simp [hn]

private theorem exhaust : ∃ s : ℕ → Finset (Fin 5 → ℚ),
    ∀ x, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x ∈ s n := by
  obtain ⟨p, hp⟩ := exists_surjective_nat (Fin 5 → ℚ)
  refine ⟨fun n ↦ (range n).image p, fun x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hp x
  exact ((eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono
    fun n hn ↦ mem_image_of_mem p (mem_range.mpr hn)

/-- The order on the ultrapower simultaneously certifies positivity on every
finite sequence and strict negativity on the fixed Horn form. -/
theorem ultra_moment :
    ∃ f : (Fin 5 → ℚ) → Up ℝ, f 0 = 1 ∧
      (∑ i, ∑ j, Germ.const (horn i j) * f (e i + e j)) < 0 ∧
      ∀ {κ : Type} [Fintype κ] (a : κ → (Fin 5 → ℚ)) (c : κ → Up ℝ),
        0 ≤ ∑ i, ∑ j, c i * f (a i + a j) * c j := by
  obtain ⟨s, hs⟩ := exhaust
  choose f hf0 hf hp using fun n ↦ exists_moment (s n)
  refine ⟨fun x ↦ seq (fun n ↦ f n x), ?_, ?_, ?_⟩
  · exact (seq_eq (x := fun n ↦ f n 0) (y := fun _ ↦ 1)).mpr (Eventually.of_forall hf0)
  · change (∑ i, ∑ j, seq (fun n ↦ horn i j * f n (e i + e j))) < seq (fun _ ↦ 0)
    simp only [seq_sum]
    exact seq_lt.mpr (Eventually.of_forall hf)
  · intro κ _ a c
    obtain ⟨d, hd⟩ := seq_pi c
    simp only [← hd]
    change seq (fun _ ↦ 0) ≤ (∑ i, ∑ j, seq (fun n ↦ d i n * f n (a i + a j) * d j n))
    simp only [seq_sum]
    apply seq_le.mpr
    have h : ∀ᶠ n in U, ∀ i, a i ∈ s n := eventually_all.mpr fun i ↦ hs (a i)
    exact h.mono fun n hn ↦ repeated_nonneg (fun i j : s n ↦ f n (i.val + j.val))
      (hp n) (fun i ↦ ⟨a i, hn i⟩) (fun i ↦ d i n)

end BKT
