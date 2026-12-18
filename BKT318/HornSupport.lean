module

public import BKT318.HornDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Newton polytope bound for Horn's form

An extreme exponent occurring in one of the proposed square roots has
nonzero doubled coefficient in the sum of squares. We expose it by a linear
functional, breaking ties by maximizing the sum of the squares of its entries.
-/

public section
noncomputable section

open Finset

namespace BKT

namespace Horn

abbrev Exp := Fin 5 → ℚ

private def normSq (a : Exp) : ℚ := ∑ i, a i ^ 2

private theorem eq_of_midpoint {a b u : Exp} (ha : normSq a ≤ normSq u)
    (hb : normSq b ≤ normSq u) (h : a + b = u + u) : a = u ∧ b = u := by
  have he : (∑ i, (a i - u i) ^ 2) + (∑ i, (b i - u i) ^ 2) =
      normSq a + normSq b - (normSq u + normSq u) := by
    unfold normSq
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : a i + b i = u i + u i := congrFun h i
    rw [show b i = u i + u i - a i by linarith]
    ring
  have hnn (v : Exp) : 0 ≤ ∑ i, (v i - u i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have aux (v : Exp) (hv : (∑ i, (v i - u i)^2) = 0) : v = u := by
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv i (mem_univ i)))
  exact ⟨aux a (by linarith [hnn a, hnn b]), aux b (by linarith [hnn a, hnn b])⟩

variable {ι : Type} [Fintype ι] {m : ℕ} {r : ℝ} {q : ι → Exp} {c : Fin m → ι → ℝ}

/-- Identity of finite formal sums, tested against arbitrary functions. -/
@[expose] def Identity (q : ι → Exp) (c : Fin m → ι → ℝ) (r : ℝ) : Prop :=
  ∀ F : Exp → ℝ, r * (∑ i, ∑ j, horn i j * F (e i + e j)) =
    ∑ k, ∑ i, ∑ j, c k i * c k j * F (q i + q j)

private theorem support_bound (hq : Function.Injective q) (hs : Identity q c r)
    (f : Exp → ℚ) (hf : ∀ a b, f (a + b) = f a + f b) (b : ℚ)
    (he : ∀ i, f (e i) ≤ b ∨ r = 0) (k : Fin m) (t : ι) (ht : c k t ≠ 0) :
    f (q t) ≤ b := by
  classical
  by_contra! h
  let s := univ.filter (fun i ↦ ∃ l, c l i ≠ 0)
  have mem (l : Fin m) (i : ι) (hc : c l i ≠ 0) : i ∈ s :=
    mem_filter.mpr ⟨mem_univ _, l, hc⟩
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j ↦ f (q j)) ⟨_, mem k t ht⟩
  let s' := s.filter (fun j ↦ f (q j) = f (q i))
  obtain ⟨u, hu, hnorm⟩ := s'.exists_max_image (fun j ↦ normSq (q j))
    ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  obtain ⟨hus, huf⟩ := mem_filter.mp hu
  obtain ⟨l, hl⟩ := (mem_filter.mp hus).2
  have hpair (p v : ι) (hp : p ∈ s) (hv : v ∈ s) (heq : q p + q v = q u + q u) :
      p = u ∧ v = u := by
    have H := congrArg f heq
    rw [hf, hf] at H
    have hp' := hmax p hp
    have hv' := hmax v hv
    have hp'' : p ∈ s' := mem_filter.mpr ⟨hp, by linarith⟩
    have hv'' : v ∈ s' := mem_filter.mpr ⟨hv, by linarith⟩
    obtain ⟨a, d⟩ := eq_of_midpoint (hnorm _ hp'') (hnorm _ hv'') heq
    exact ⟨hq a, hq d⟩
  let F : Exp → ℝ := fun v ↦ if v = q u + q u then 1 else 0
  have hz : r * (∑ i, ∑ j, horn i j * F (e i + e j)) = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    have h' : b < f (q u) := huf.symm ▸ h.trans_le (hmax t (mem k t ht))
    have hzero (a d : Fin 5) : F (e a + e d) = 0 := by
      apply ite_eq_right
      intro hx
      have hh := congrArg f hx
      rw [hf, hf] at hh
      linarith [(he a).resolve_right hr, (he d).resolve_right hr]
    simp [hzero]
  have hsq (a : Fin m) : (∑ p, ∑ v, c a p * c a v * F (q p + q v)) = c a u ^ 2 := by
    have hterm (p v : ι) (hnot : ¬(p = u ∧ v = u)) : c a p * c a v * F (q p + q v) = 0 := by
      by_cases hp : c a p = 0
      · simp [hp]
      by_cases hv : c a v = 0
      · simp [hv]
      have hne : q p + q v ≠ q u + q u := fun hq' ↦
        hnot (hpair p v (mem a p hp) (mem a v hv) hq')
      simp [F, hne]
    rw [sum_eq_single u (fun p _ hp ↦ sum_eq_zero fun v _ ↦
      hterm p v (fun H ↦ hp H.1)) (by simp)]
    rw [sum_eq_single u (fun v _ hv ↦ hterm u v (fun H ↦ hv H.2)) (by simp)]
    simp [F, pow_two]
  rw [hs F, sum_congr rfl fun a _ ↦ hsq a] at hz
  exact hl (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hz l (mem_univ _)))

theorem zero_coeff (hq : Function.Injective q) (hs : Identity q c 0) : c = 0 := by
  funext k t
  by_contra ht
  have h := support_bound hq hs (fun _ ↦ 0) (by simp) (-1) (by simp) k t ht
  norm_num at h

theorem support (hq : Function.Injective q) (hs : Identity q c r)
    (k : Fin m) (t : ι) (ht : c k t ≠ 0) :
    (∀ i, 0 ≤ q t i) ∧ (∑ i, q t i) = 1 := by
  have hsum (i : Fin 5) : (∑ j, e i j) = 1 := by simp [e]
  constructor
  · intro i
    have h := support_bound hq hs (fun a ↦ -a i) (by simp [add_comm]) 0
      (by intro j; left; simp [e]; split <;> norm_num) k t ht
    simpa using h
  · have h₁ := support_bound hq hs (fun a ↦ ∑ i, a i) (by simp [sum_add_distrib])
      1 (by simp [hsum]) k t ht
    have h₂ := support_bound hq hs (fun a ↦ -(∑ i, a i)) (by simp [sum_add_distrib, add_comm])
      (-1) (by simp [hsum]) k t ht
    exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)

end Horn
end BKT
