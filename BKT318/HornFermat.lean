module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An elementary vanishing lemma for the Fermat curve

For a polynomial of degree less than d in x, the terms x^i Pᵢ(y) have distinct
orders at (0,1) on x^d + y^d = 1. This gives the particular consequence of
Zariski density used in Example 3.4, without invoking the Nullstellensatz.
-/

public section
noncomputable section

open Polynomial Filter Finset
open scoped Topology

namespace BKT.Horn

private theorem eval_limit {y : ℝ → ℝ} (hy : Tendsto y (𝓝[>] 0) (𝓝 1)) (p : ℝ[X]) :
    Tendsto (fun x ↦ p.eval (y x)) (𝓝[>] 0) (𝓝 (p.eval 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simp only [eval_monomial]; exact tendsto_const_nhds.mul (hy.pow _)

private theorem fermat_branch {d : ℕ} (hd : 0 < d) :
    ∃ y u : ℝ → ℝ, Tendsto y (𝓝[>] 0) (𝓝 1) ∧ Tendsto u (𝓝[>] 0) (𝓝 (-1 / (d : ℝ))) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ^ d + y x ^ d = 1 ∧ y x - 1 = x ^ d * u x := by
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hy : ∀ x : ℝ, ∃ y : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 ∧ y ^ d = 1 - x ^ d := by
    intro x
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · have hp := pow_le_one₀ h.1.le h.2.le (n := d)
      have hi : 1 - x^d ∈ Set.Icc ((0 : ℝ)^d) (1^d) := by
        rw [zero_pow hd.ne', one_pow]
        exact ⟨sub_nonneg.mpr hp, sub_le_self _ (pow_nonneg h.1.le d)⟩
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        (continuous_id.pow d).continuousOn hi
      exact ⟨y, fun _ ↦ ⟨hy, he⟩⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose y hy using hy
  have hI : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hty : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have ht' : Tendsto (fun x : ℝ ↦ 1 - x^d) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa only [zero_pow hd.ne', sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow d)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds
    · filter_upwards [hI] with x hx
      obtain ⟨⟨hp, hl⟩, he⟩ := hy x hx
      exact he ▸ pow_le_of_le_one hp hl hd.ne'
    · exact hI.mono fun x hx ↦ (hy x hx).1.2
  let G (x : ℝ) := ∑ i ∈ range d, y x ^ i
  have hg : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (d : ℝ)) := by
    simpa only [one_geom_sum] using tendsto_finsetSum (f := fun i x ↦ y x ^ i)
      (a := fun i ↦ (1 : ℝ)^i) (range d) (fun i _ ↦ hty.pow i)
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine ⟨y, fun x ↦ -1 / G x, hty, tendsto_const_nhds.div hg hd', ?_⟩
  filter_upwards [hI, hg.eventually_ne hd'] with x hx hne
  have hp := (hy x hx).2
  refine ⟨hx.1, by linarith, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hne, mul_comm, show G x = _ from rfl, geom_sum_mul]
  linarith

theorem fermat_vanish {d : ℕ} (hd : 0 < d) (P : Fin d → ℝ[X])
    (h : ∀ x y : ℝ, x ^ d + y ^ d = 1 → (∑ i : Fin d, x ^ (i : ℕ) * (P i).eval y) = 0) :
    ∀ i, P i = 0 := by
  classical
  by_contra! hne
  obtain ⟨j, hj⟩ := hne
  let s := univ.filter (fun i ↦ P i ≠ 0)
  let m (i : Fin d) := rootMultiplicity 1 (P i)
  let w (i : Fin d) := i.val + d * m i
  have hw : Function.Injective w := by
    intro i j hij
    apply Fin.ext
    have := congrArg (· % d) hij
    simpa only [w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      using this
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image w ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hex : ∀ i : Fin d, ∃ Q : ℝ[X], i ∈ s →
      P i = (X - C 1) ^ m i * Q ∧ Q.eval 1 ≠ 0 := by
    intro i
    by_cases hi : P i = 0
    · exact ⟨0, fun h' ↦ ((mem_filter.mp h').2 hi).elim⟩
    obtain ⟨Q, hQ, hn⟩ := (P i).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hi 1
    exact ⟨Q, fun _ ↦ ⟨hQ, fun h₀ ↦ hn (dvd_iff_isRoot.mpr h₀)⟩⟩
  choose Q hQ using hex
  obtain ⟨y, u, hy, hu, he⟩ := fermat_branch hd
  let f (i : Fin d) (x : ℝ) := x ^ (w i - w a) * u x ^ m i * (Q i).eval (y x)
  let v (i : Fin d) := (0 : ℝ) ^ (w i - w a) * (-1 / (d : ℝ)) ^ m i * (Q i).eval 1
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun x ↦ ∑ i ∈ s, f i x) (𝓝[>] 0) (𝓝 (∑ i ∈ s, v i)) :=
    tendsto_finsetSum s fun i _ ↦ ((ht.pow _).mul (hu.pow _)).mul (eval_limit hy _)
  have heq : ∀ᶠ x in 𝓝[>] (0 : ℝ), (∑ i ∈ s, f i x) = 0 := by
    filter_upwards [he] with x hx
    apply mul_left_cancel₀ (pow_ne_zero (w a) hx.1.ne')
    rw [mul_zero, ← h x (y x) hx.2.1, Finset.mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset (filter_subset _ _) ?_)
    · intro i hi
      simp only [f, (hQ i hi).1, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hx.2.2, mul_pow]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (hmin i hi)]
      simp only [w, pow_add, pow_mul]
      ring
    · intro i _ hi
      have hpi : P i = 0 := by simpa [s] using hi
      simp [hpi]
  have hz : (∑ i ∈ s, v i) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds heq
  rw [sum_eq_single_of_mem a ha (fun i hi hne ↦ ?_)] at hz
  · have hn := (hQ a ha).2
    have hd' : (d : ℝ) ≠ 0 := by positivity
    simp [v, hn, hd'] at hz
  · have hn : w i - w a ≠ 0 :=
      (Nat.sub_pos_of_lt (lt_of_le_of_ne (hmin i hi) (Ne.symm (hw.ne hne)))).ne'
    simp [v, zero_pow hn]

end BKT.Horn

namespace BKT.Horn

/-- At three consecutive vertices the Horn form is a square. A degree d
polynomial vanishing on this square's zero set takes opposite values on
the first two coordinate vectors. -/
theorem fermat_edge {d : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι]
    (a b c : ι → ℕ) (u : ι → ℝ)
    (ht : ∀ t, u t ≠ 0 → a t + b t + c t = d)
    (hz : ∀ x z : ℝ, x ^ d + z ^ d = 1 → (∑ t, u t * x ^ a t * z ^ c t) = 0) :
    (∑ t, u t * (0 : ℝ) ^ b t * 0 ^ c t) + (∑ t, u t * 0 ^ a t * 0 ^ c t) = 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  let P (i : Fin d) (t : ι) : ℝ[X] :=
    if a t = d then
      if i = 0 then C (u t) * (1 - X ^ d) else 0
    else
      if i.val = a t then C (u t) * X ^ c t else 0
  have he (x z : ℝ) (hx : x^d + z^d = 1) (t : ι) :
      (∑ i : Fin d, x ^ i.val * (P i t).eval z) = u t * x ^ a t * z ^ c t := by
    by_cases hu : u t = 0
    · simp [P, hu]
    have ht' := ht t hu
    by_cases ha : a t = d
    · have hc : c t = 0 := by omega
      rw [sum_eq_single (0 : Fin d)]
      · simp [P, ha, hc, show 1 - z^d = x^d by linarith]
      · intro i _ hi
        simp [P, ha, hi]
      · simp
    · let i : Fin d := ⟨a t, by omega⟩
      rw [sum_eq_single i]
      · simp [P, ha, i]
        ring
      · intro j _ hj
        have hne : j.val ≠ a t := fun h ↦ hj (Fin.ext h)
        simp [P, ha, hne]
      · simp
  have hP := fermat_vanish hd (fun i ↦ ∑ t, P i t) (by
    intro x z hx
    simp only [eval_finsetSum, mul_sum]
    rw [sum_comm]
    simpa only [he x z hx] using hz x z hx) (0 : Fin d)
  have he₀ := congrArg (eval (0 : ℝ)) hP
  rw [eval_zero, eval_finsetSum] at he₀
  rw [← sum_add_distrib]
  refine Eq.trans ?_ he₀
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases hu : u t = 0
  · simp [P, hu]
  have ht' := ht t hu
  by_cases ha : a t = d
  · have hb : b t = 0 := by omega
    have hc : c t = 0 := by omega
    simp [P, ha, hb, hc, zero_pow hd.ne']
  by_cases hc : c t = 0
  · have hb : b t ≠ 0 := by omega
    by_cases ha' : a t = 0
    · simp [P, ha', hc, zero_pow hb, hd.ne'.symm]
    · simp [P, ha, Ne.symm ha', hc, zero_pow hb, zero_pow ha']
  · by_cases ha' : a t = 0
    · simp [P, hd.ne'.symm, zero_pow hc, ha']
    · simp [P, ha, zero_pow hc, Ne.symm ha']

end BKT.Horn
