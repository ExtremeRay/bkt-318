module

public import BKT318.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Strict positive definiteness of the Cauchy kernel

The Schur complement of a symmetric Cauchy matrix is, up to invertible
diagonal scaling, again a symmetric Cauchy matrix. Thus positivity holds
over any ordered field, including nonarchimedean fields.
-/

public section

namespace BKT
namespace Lift

variable {ι L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]

theorem definite_cauchy_finset (s : Finset ι) (a : ι → L) (ha : ∀ i, 0 < a i)
    (hi : Function.Injective a) : definite s (fun i j ↦ 1 / (a i + a j)) := by
  classical
  let A (i j : ι) := 1 / (a i + a j)
  change definite s A
  induction s using Finset.induction_on with
  | empty => intro x hx; simp at hx
  | @insert p s hp ih =>
    have hpp : 0 < A p p := one_div_pos.mpr (add_pos (ha p) (ha p))
    apply definite_of_schur hp (fun i j ↦ by unfold A; rw [add_comm]) hpp
    let d (i : ι) := (a i - a p) / (a i + a p)
    have hne (i : ι) (h : i ∈ s) : d i ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hi.ne (by rintro rfl; contradiction)))
        (add_pos (ha _) (ha _)).ne'
    have hsum (i j : ι) : a i + a j ≠ 0 := (add_pos (ha i) (ha j)).ne'
    have he (i j : ι) : schur A p i j = A p p * d i * A i j * d j := by
      unfold schur A d
      rw [add_comm (a p) (a i), add_comm (a p) (a j)]
      have hppne := (ha p).ne'
      field_simp [hsum]
      ring
    intro x hx
    have hne' : ∃ i ∈ s, d i * x i ≠ 0 := by
      obtain ⟨i, hi', hn⟩ := hx
      rcases eq_or_ne i p with rfl | ne
      · exact False.elim (hp hi')
      exact ⟨i, hi', mul_ne_zero (hne _ hi') hn⟩
    convert mul_pos hpp (ih (fun i ↦ d i * x i) hne') using 1
    unfold quad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [he]; ring

end Lift

theorem definite_cauchy {ι L : Type} [Fintype ι] [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] (a : ι → L) (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    (x : ι → L) (hx : ∃ i, x i ≠ 0) : 0 < ∑ i, ∑ j, x i * (1 / (a i + a j)) * x j :=
  Lift.definite_cauchy_finset Finset.univ a ha hi x (by simpa using hx)

end BKT

namespace BKT

/-- Strictify a positive semidefinite kernel without losing a strict separating
inequality. Use a Cauchy kernel whose pole is larger than every exponent. -/
theorem strictify {V L : Type} [AddCommGroup V] [Module ℚ V] [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] (j : V →+ L) (hj : Function.Injective j) (b : L)
    (hb : ∀ x, j x < b) (ℓ : (V → L) →ₗ[L] L) (f : V → L) (hf0 : f 0 = 1)
    (hneg : ℓ f < 0)
    (hpsd : ∀ {κ : Type} [Fintype κ] (a : κ → V) (c : κ → L),
      0 ≤ ∑ i, ∑ k, c i * f (a i + a k) * c k) :
    ∃ u : V → L, u 0 = 1 ∧ ℓ u < 0 ∧ (∀ x, u x ≠ 0) ∧
    (∀ {κ : Type} [Fintype κ] (a : κ → V), Function.Injective a →
      ∀ c : κ → L, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ k, c i * u (a i + a k) * c k) := by
  let q : V → L := fun x ↦ 1 / (b + b - j x)
  have hq0 : 0 < q 0 := by
    have hb' : 0 < b := by simpa using hb 0
    simpa [q] using one_div_pos.mpr (add_pos hb' hb')
  obtain ⟨t,ht,ht'⟩ : ∃ t : L, 0 < t ∧ ℓ f + t * ℓ q < 0 := by
    by_cases h : 0 < ℓ q
    · refine ⟨-ℓ f / (2 * ℓ q),div_pos (neg_pos.mpr hneg) (mul_pos (by norm_num) h),?_⟩
      have he : -ℓ f / (2 * ℓ q) * ℓ q = -ℓ f / 2 := by field_simp
      rw [he]
      linarith
    · exact ⟨1,one_pos,by linarith⟩
  let w := f + t • q
  have hw : 0 < w 0 := by
    change 0 < f 0 + t * q 0
    rw [hf0]
    exact add_pos one_pos (mul_pos ht hq0)
  let u := (w 0)⁻¹ • w
  have hu {κ : Type} [Fintype κ] (a : κ → V) (ha : Function.Injective a)
      (c : κ → L) (hc : ∃ i, c i ≠ 0) :
      0 < ∑ i, ∑ k, c i * u (a i + a k) * c k := by
    have hq : 0 < ∑ i, ∑ k, c i * q (a i + a k) * c k := by
      convert definite_cauchy (fun i ↦ b - j (a i)) (fun i ↦ sub_pos.mpr (hb _))
        (fun i k h ↦ ha (hj (sub_right_inj.mp h))) c hc using 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      unfold q
      rw [map_add,show b+b-(j (a i)+j (a k)) = b-j (a i) + (b-j (a k)) by ring]
    convert mul_pos (inv_pos.mpr hw)
      (add_pos_of_nonneg_of_pos (hpsd a c) (mul_pos ht hq)) using 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u,w,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  refine ⟨u,?_,?_,?_,hu⟩
  · exact inv_mul_cancel₀ hw.ne'
  · unfold u
    rw [map_smul,smul_eq_mul]
    apply mul_neg_of_pos_of_neg (inv_pos.mpr hw)
    simpa only [w,map_add,map_smul,smul_eq_mul] using
      (show ℓ (f + t • q) < 0 by rwa [map_add,map_smul,smul_eq_mul])
  · intro x
    have hxx : (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • x = x := by
      rw [← add_smul,show (1/2 : ℚ) + 1/2 = 1 by norm_num,one_smul]
    have h := hu (fun _ : Unit ↦ (1 / 2 : ℚ) • x) (fun _ _ _ ↦ rfl)
      (fun _ ↦ 1) ⟨(),one_ne_zero⟩
    simp only [hxx] at h
    exact (show 0 < u x by simpa using h).ne'

end BKT
