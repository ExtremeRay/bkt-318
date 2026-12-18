module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lifting positive definiteness by Schur complements

The leading coefficients of a matrix can be specified by a relation between
two ordered fields. Only compatibility with products, differences, and
strict positivity is needed to lift positive definiteness. We work with
unnormalized Schur complements to avoid denominators in this relation.
-/

@[expose] public section

namespace BKT
namespace Lift

variable {ι : Type*} {K : Type*} [Field K]

def quad (s : Finset ι) (A : ι → ι → K) (x : ι → K) : K :=
  ∑ i ∈ s, ∑ j ∈ s, x i * A i j * x j

def schur (A : ι → ι → K) (p : ι) (i j : ι) : K :=
  A p p * A i j - A p i * A p j

def row (s : Finset ι) (A : ι → ι → K) (p : ι) (x : ι → K) : K :=
  ∑ i ∈ s, A p i * x i

theorem quad_schur (s : Finset ι) (A : ι → ι → K) (p : ι) (x : ι → K) :
    quad s (schur A p) x = A p p * quad s A x - row s A p x ^ 2 := by
  unfold quad row schur
  rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by ring

variable [DecidableEq ι]

theorem quad_insert {s : Finset ι} {p : ι} (hp : p ∉ s) (A : ι → ι → K)
    (hs : ∀ i j, A i j = A j i) (x : ι → K) :
    quad (insert p s) A x =
      x p * A p p * x p + 2 * x p * row s A p x + quad s A x := by
  unfold quad row
  simp only [Finset.sum_insert hp, Finset.sum_add_distrib]
  have h₁ : ∑ j ∈ s, x p * A p j * x j = x p * ∑ j ∈ s, A p j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h₂ : ∑ i ∈ s, x i * A i p * x p = x p * ∑ i ∈ s, A p i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i p]; ring
  rw [h₁, h₂]
  ring

theorem schur_identity {s : Finset ι} {p : ι} (hp : p ∉ s) (A : ι → ι → K)
    (hs : ∀ i j, A i j = A j i) (x : ι → K) :
    A p p * quad (insert p s) A x =
      (A p p * x p + row s A p x)^2 + quad s (schur A p) x := by
  rw [quad_schur, quad_insert hp A hs]
  ring

theorem schur_update {s : Finset ι} {p : ι} (hp : p ∉ s) (A : ι → ι → K)
    (hs : ∀ i j, A i j = A j i) (x : ι → K) (u : K) :
    A p p * quad (insert p s) A (Function.update x p u) =
      (A p p * u + row s A p x)^2 + quad s (schur A p) x := by
  rw [schur_identity hp A hs, Function.update_self]
  have he (i) (hi : i ∈ s) : Function.update x p u i = x i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hr : row s A p (Function.update x p u) = row s A p x :=
    Finset.sum_congr rfl fun i hi ↦ by rw [he i hi]
  have hq : quad s (schur A p) (Function.update x p u) = quad s (schur A p) x :=
    Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [he i hi, he j hj]
  rw [hr, hq]

variable [LinearOrder K] [IsStrictOrderedRing K]

def definite (s : Finset ι) (A : ι → ι → K) : Prop :=
  ∀ x : ι → K, (∃ i ∈ s, x i ≠ 0) → 0 < quad s A x

theorem diag_pos {s : Finset ι} {A : ι → ι → K} (h : definite s A) {p : ι} (hp : p ∈ s) :
    0 < A p p := by
  have H := h (fun i ↦ if p = i then 1 else 0) ⟨p, hp, by simp⟩
  simpa [quad, ite_mul, mul_ite, hp] using H

theorem schur_definite {s : Finset ι} {p : ι} (hp : p ∉ s) {A : ι → ι → K}
    (hs : ∀ i j, A i j = A j i) (h : definite (insert p s) A) :
    definite s (schur A p) := by
  intro x hx
  have ha := diag_pos h (Finset.mem_insert_self _ _)
  let u := -(row s A p x) / A p p
  have hu : A p p * u + row s A p x = 0 := by
    unfold u
    field_simp
    ring
  have ht : 0 < quad (insert p s) A (Function.update x p u) := by
    obtain ⟨i, hi, hne⟩ := hx
    refine h _ ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
    rwa [Function.update_of_ne (by rintro rfl; contradiction)]
  have he := mul_pos ha ht
  rwa [schur_update hp A hs, hu, zero_pow (by decide : 2 ≠ 0), zero_add] at he

theorem definite_of_schur {s : Finset ι} {p : ι} (hp : p ∉ s) {A : ι → ι → K}
    (hs : ∀ i j, A i j = A j i) (ha : 0 < A p p) (h : definite s (schur A p)) :
    definite (insert p s) A := by
  intro x hx
  apply pos_of_mul_pos_right _ ha.le
  rw [schur_identity hp A hs]
  by_cases hx' : ∃ i ∈ s, x i ≠ 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (h x hx')
  · have hz (i) (hi : i ∈ s) : x i = 0 := by
      by_contra ht
      exact hx' ⟨i, hi, ht⟩
    have hr : row s A p x = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
    have hq : quad s (schur A p) x = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
    have hn : x p ≠ 0 := by
      obtain ⟨i, hi, hne⟩ := hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hne
      · exact False.elim (hne (hz i hi))
    rw [hr, hq, add_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn)

variable {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]

omit [DecidableEq ι] in
theorem definite_lift (R : K → L → Prop)
    (hmul : ∀ {x y a b}, R x a → R y b → R (x * y) (a * b))
    (hsub : ∀ {x y a b}, R x a → R y b → R (x - y) (a - b))
    (hpos : ∀ {x a}, R x a → 0 < a → 0 < x)
    (s : Finset ι) (A : ι → ι → K) (B : ι → ι → L)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hr : ∀ i ∈ s, ∀ j ∈ s, R (A i j) (B i j)) (hd : definite s B) :
    definite s A := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => intro x hx; simp at hx
  | @insert p s hp ih =>
    have hpp := Finset.mem_insert_self p s
    apply definite_of_schur hp hA (hpos (hr _ hpp _ hpp) (diag_pos hd hpp))
    refine ih _ _ ?_ ?_ ?_ (schur_definite hp hB hd)
    · intro i j
      unfold schur
      rw [hA i j, mul_comm (A p i)]
    · intro i j
      unfold schur
      rw [hB i j, mul_comm (B p i)]
    · intro i hi j hj
      have hi' := Finset.mem_insert_of_mem (b := p) hi
      have hj' := Finset.mem_insert_of_mem (b := p) hj
      exact hsub (hmul (hr _ hpp _ hpp) (hr _ hi' _ hj'))
        (hmul (hr _ hpp _ hi') (hr _ hpp _ hj'))

end Lift
end BKT

namespace BKT.Lift

variable {F L G : Type} [Field F] [Field L] [Algebra L F] [LinearOrder G]

/-- Every finite family is spanned by a family with pairwise distinct growth.
Pivot on the largest growth class and use subtraction to remove it. -/
theorem distinct_span
    (g : F → G)
    (hg : ∀ x b : F, x ≠ 0 → b ≠ 0 → g x = g b →
      ∃ r : L, x - r • b = 0 ∨ g (x - r • b) < g b)
    (s : Finset F) (hn : ∀ x ∈ s, x ≠ 0) :
    ∃ t : Finset F, (∀ x ∈ t, x ≠ 0) ∧ Set.InjOn g ↑t ∧
      (∀ y ∈ t, ∃ x ∈ s, g y ≤ g x) ∧
      ∀ x ∈ s, ∃ d : F → L, x = ∑ y ∈ t, d y • y := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s g hs
    have hc (x : F) : ∃ r : L, x ∈ s.erase b → x - r • b = 0 ∨ g (x - r • b) < g b := by
      by_cases hx : x ∈ s.erase b
      · have hx' := Finset.mem_of_mem_erase hx
        rcases (hmax _ hx').eq_or_lt with he | hl
        · obtain ⟨r, hr⟩ := hg _ _ (hn _ hx') (hn _ hb) he
          exact ⟨r, fun _ ↦ hr⟩
        · exact ⟨0, fun _ ↦ Or.inr (by simpa using hl)⟩
      · exact ⟨0, fun h ↦ False.elim (hx h)⟩
    choose r hr using hc
    let u := (((s.erase b).image fun x ↦ x - r x • b).erase 0)
    have hu : ∀ x ∈ u, x ≠ 0 := fun _ h ↦ Finset.ne_of_mem_erase h
    obtain ⟨t, ht, hginj, hbound, hrep⟩ := distinct_span g hg u hu
    have hlt : ∀ x ∈ t, g x < g b := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hbound x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      exact hxy.trans_lt ((hr z hz).resolve_left (hu _ hy))
    have hbt : b ∉ t := fun h ↦ (hlt _ h).false
    refine ⟨insert b t, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro (hn _ hb) ht
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · rfl
      · exact False.elim ((hlt _ hj').ne hij.symm)
      · exact False.elim ((hlt _ hi').ne hij)
      · exact hginj hi' hj' hij
    · intro y hy
      exact ⟨b, hb, (Finset.mem_insert.mp hy).elim
        (fun h ↦ le_of_eq (congrArg g h)) (fun h ↦ (hlt _ h).le)⟩
    · intro x hx
      by_cases he : x = b
      · exact ⟨fun y ↦ if b = y then 1 else 0, by simp [ite_smul, he]⟩
      have hrep' : ∃ d : F → L, x - r x • b = ∑ y ∈ t, d y • y := by
        by_cases hz : x - r x • b = 0
        · exact ⟨fun _ ↦ 0, by simp [hz]⟩
        exact hrep _ (Finset.mem_erase_of_ne_of_mem hz <| Finset.mem_image_of_mem _
          (Finset.mem_erase_of_ne_of_mem he hx))
      obtain ⟨d, hd⟩ := hrep'
      refine ⟨Function.update d b (r x), ?_⟩
      rw [Finset.sum_insert hbt, Function.update_self]
      have hsum : ∑ y ∈ t, (Function.update d b (r x)) y • y = ∑ y ∈ t, d y • y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (by rintro rfl; contradiction)]
      rw [hsum, ← hd, add_sub_cancel]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨∅, by simp [he]⟩
termination_by s.card
decreasing_by
  classical
  exact lt_of_le_of_lt (Finset.card_erase_le.trans Finset.card_image_le)
    (Finset.card_erase_lt_of_mem hb)

variable {ι : Type} [Fintype ι]

theorem expand_rank (T : F →ₗ[L] F) (a c : ι → F) (s : Finset F)
    (d : ι → F → L) (hd : ∀ i, a i = ∑ v ∈ s, d i v • v) :
    quad Finset.univ (fun i j ↦ T (a i * a j)) c =
    quad s (fun v w ↦ T (v * w)) (fun v ↦ ∑ i, d i v • c i) := by
  have he (i j : ι) :
      c i * T (a i * a j) * c j =
        ∑ v ∈ s, ∑ w ∈ s, (d i v • c i) * T (v * w) * (d j w • c j) := by
    rw [hd i, hd j, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    simp only [Algebra.smul_def]
    ring
  unfold quad
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

variable [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder L] [IsStrictOrderedRing L]

theorem preserve_rank
    (g : F → G)
    (hg : ∀ x b : F, x ≠ 0 → b ≠ 0 → g x = g b →
      ∃ r : L, x - r • b = 0 ∨ g (x - r • b) < g b)
    (R : F → L → Prop)
    (hmul : ∀ {x y a b}, R x a → R y b → R (x * y) (a * b))
    (hsub : ∀ {x y a b}, R x a → R y b → R (x - y) (a - b))
    (hpos : ∀ {x a}, R x a → 0 < a → 0 < x)
    (f : G → G → L) (hf : ∀ i j, f i j = f j i)
    (hpd : ∀ {κ : Type} [Fintype κ] (a : κ → G), Function.Injective a →
      ∀ c : κ → L, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * f (a i) (a j) * c j)
    (a c : ι → F) :
    ∃ t : Finset F, ∀ T : F →ₗ[L] F,
      (∀ x ∈ t, ∀ y ∈ t, x ≠ 0 → y ≠ 0 → R (T (x*y)/(x*y)) (f (g x) (g y))) →
      0 ≤ ∑ i, ∑ j, c i * T (a i * a j) * c j := by
  classical
  let s := ((Finset.univ.image a).erase 0)
  obtain ⟨t, hn, hi, _, hr⟩ := distinct_span g hg s (fun _ hx ↦ Finset.ne_of_mem_erase hx)
  have he (i : ι) : ∃ d : F → L, a i = ∑ v ∈ t, d v • v := by
    by_cases hz : a i = 0
    · exact ⟨fun _ ↦ 0, by simp [hz]⟩
    exact hr _ (Finset.mem_erase_of_ne_of_mem hz (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  choose d hd using he
  refine ⟨t, ?_⟩
  intro T ht
  let A (v w : F) := T (v * w) / (v * w)
  let B (v w : F) := f (g v) (g w)
  have hb : definite t B := by
    intro x hx
    obtain ⟨i, hi', hxi⟩ := hx
    have hp := hpd (fun v : t ↦ g v)
      (fun i j h ↦ Subtype.ext (hi i.property j.property h)) (fun v ↦ x v)
      ⟨⟨i, hi'⟩, hxi⟩
    unfold quad B
    have heq (k : F → L) : ∑ v ∈ t, k v = ∑ v : t, k v :=
      (Finset.sum_coe_sort t k).symm
    simp_rw [heq]
    exact hp
  have ha : definite t A := definite_lift R hmul hsub hpos t A B
      (fun i j ↦ by unfold A; rw [mul_comm i j]) (fun i j ↦ hf _ _)
      (fun v hv w hw ↦ ht _ hv _ hw (hn v hv) (hn w hw)) hb
  let z (v : F) := ∑ i, d i v • c i
  have hq : quad t (fun v w ↦ T (v * w)) z = quad t A (fun v ↦ v * z v) := by
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro w hw
    unfold A
    have hv' := hn _ hv
    have hw' := hn _ hw
    field_simp
  change 0 ≤ quad Finset.univ (fun i j ↦ T (a i * a j)) c
  rw [expand_rank T a c t d hd, hq]
  by_cases h : ∃ v ∈ t, v * z v ≠ 0
  · exact (ha _ h).le
  · have hz (v) (hv : v ∈ t) : v * z v = 0 := by
      by_contra ht'
      exact h ⟨v,hv,ht'⟩
    exact le_of_eq (Finset.sum_eq_zero fun v hv ↦ by simp [hz v hv]).symm

end BKT.Lift

namespace BKT
namespace Lift

variable {ι : Type} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [DecidableEq ι]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem quad_insert_update {s : Finset ι} {p : ι} (hp : p ∉ s) (A : ι → ι → F)
    (hs : ∀ i j, A i j = A j i) (x : ι → F) (u : F) :
    quad (insert p s) A (Function.update x p u) =
      u * A p p * u + 2 * u * row s A p x + quad s A x := by
  rw [quad_insert hp A hs, Function.update_self]
  have he (i) (hi : i ∈ s) : Function.update x p u i = x i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hr : row s A p (Function.update x p u) = row s A p x :=
    Finset.sum_congr rfl fun i hi ↦ by rw [he i hi]
  have hq : quad s A (Function.update x p u) = quad s A x :=
    Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [he i hi, he j hj]
  rw [hr, hq]

/-- At each pivot split off a rank-one term with the prescribed pivot row.
The residual matrix on the remaining indices is positive semidefinite. -/
theorem remove_rank {s : Finset ι} {p : ι} (hp : p ∉ s)
    (hsq : ∀ x : F, 0 < x → ∃ y : F, y^2 = x)
    (A : ι → ι → F) (hs : ∀ i j, A i j = A j i)
    (hn : ∀ c : ι → F, 0 ≤ quad (insert p s) A c) :
    ∃ a : ι → F, (∀ i ∈ insert p s, A p i = a p * a i) ∧
      ∀ c : ι → F, 0 ≤ quad s (fun i j ↦ A i j - a i * a j) c := by
  have ha : 0 ≤ A p p := by
    have H := hn (fun i ↦ if p = i then 1 else 0)
    simpa [quad, ite_mul, mul_ite, hp] using H
  rcases ha.eq_or_lt with he | ha
  · have hr (c : ι → F) : row s A p c = 0 := by
      by_contra ht
      let u := -(quad s A c + 1) / (2 * row s A p c)
      have hu : 2 * u * row s A p c = -(quad s A c + 1) := by
        unfold u
        field_simp
      have hh := hn (Function.update c p u)
      rw [quad_insert_update hp A hs, ← he, hu] at hh
      linarith
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [← he]
      · have ht := hr (fun j ↦ if i = j then 1 else 0)
        simpa [row, mul_ite, hi] using ht
    · intro c
      have h := hn (Function.update c p 0)
      rw [quad_insert_update hp A hs] at h
      simpa using h
  · obtain ⟨r, hr⟩ := hsq _ ha
    have hne : r ≠ 0 := by
      rintro rfl
      exact ha.ne' (by simpa using hr.symm)
    let a (i : ι) := A p i / r
    have he (i j) : schur A p i j = A p p * (A i j - a i * a j) := by
      unfold schur a
      rw [← hr]
      field_simp
    refine ⟨a, ?_, ?_⟩
    · intro i _
      unfold a
      rw [← hr]
      field_simp
    · intro c
      let u := -(row s A p c) / A p p
      have hu : A p p * u + row s A p c = 0 := by
        unfold u
        field_simp
        ring
      have h := mul_nonneg ha.le (hn (Function.update c p u))
      rw [schur_update hp A hs, hu, zero_pow (by decide : 2 ≠ 0), zero_add] at h
      apply nonneg_of_mul_nonneg_right _ ha
      convert h using 1
      unfold quad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [he i j]; ring

variable {L : Type} [Field L] [Algebra L F]

omit [DecidableEq ι] in
theorem preserve_of_rank
    (P : (F →ₗ[L] F) → F → F → Prop)
    (hsq : ∀ x : F, 0 < x → ∃ y : F, y^2 = x)
    (hRank : ∀ s : Finset ι, ∀ a c : ι → F, ∃ t : Finset F, ∀ T : F →ₗ[L] F,
      (∀ x ∈ t, ∀ y ∈ t, P T x y) → 0 ≤ quad s (fun i j ↦ T (a i * a j)) c)
    (s : Finset ι) (A : ι → ι → F) (hs : ∀ i j, A i j = A j i)
    (hn : ∀ c : ι → F, 0 ≤ quad s A c) (c : ι → F) :
    ∃ t : Finset F, ∀ T : F →ₗ[L] F,
      (∀ x ∈ t, ∀ y ∈ t, P T x y) → 0 ≤ quad s (fun i j ↦ T (A i j)) c := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨∅, by simp [quad]⟩
  | @insert p s hp ih =>
    obtain ⟨a, ha, hr⟩ := remove_rank hp hsq A hs hn
    let B (i j : ι) := A i j - a i * a j
    have hb (i j) : B i j = B j i := by
      unfold B
      rw [hs i j, mul_comm (a i)]
    obtain ⟨t,ht⟩ := hRank (insert p s) a c
    obtain ⟨u,hu⟩ := ih B hb hr
    refine ⟨t ∪ u,?_⟩
    intro T hT
    have hu' := hu T (fun x hx y hy ↦ hT x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
    have ht' := ht T (fun x hx y hy ↦ hT x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
    have hz (i) (hi : i ∈ insert p s) : T (B p i) = 0 := by
      unfold B
      rw [ha i hi, sub_self, map_zero]
    have hrow : row s (fun i j ↦ T (B i j)) p c = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hz i (Finset.mem_insert_of_mem hi), zero_mul]
    have hnon : 0 ≤ quad (insert p s) (fun i j ↦ T (B i j)) c := by
      rw [quad_insert hp _ (fun i j ↦ congrArg T (hb i j)), hrow, hz _ (Finset.mem_insert_self _ _)]
      simpa using hu'
    have add := add_nonneg hnon ht'
    convert add using 1
    unfold quad
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold B
    dsimp only
    rw [map_sub]
    ring

end Lift

/-- Finite test for complete positivity from the leading multiplier criterion.
This is the positive-definite direction of Theorem 2.13, formulated for
growth classes and leading coefficients instead of a particular series model. -/
theorem preserve_psd_finite {F L G ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Algebra L F] [LinearOrder G] [Fintype ι]
    (g : F → G)
    (hg : ∀ x b : F, x ≠ 0 → b ≠ 0 → g x = g b →
      ∃ r : L, x - r • b = 0 ∨ g (x - r • b) < g b)
    (R : F → L → Prop)
    (hmul : ∀ {x y a b}, R x a → R y b → R (x * y) (a * b))
    (hsub : ∀ {x y a b}, R x a → R y b → R (x - y) (a - b))
    (hpos : ∀ {x a}, R x a → 0 < a → 0 < x)
    (f : G → G → L) (hf : ∀ i j, f i j = f j i)
    (hpd : ∀ {κ : Type} [Fintype κ] (a : κ → G), Function.Injective a →
      ∀ c : κ → L, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * f (a i) (a j) * c j)
    (hsq : ∀ x : F, 0 < x → ∃ y : F, y^2 = x)
    (A : ι → ι → F) (hs : ∀ i j, A i j = A j i)
    (hn : ∀ c : ι → F, 0 ≤ ∑ i, ∑ j, c i * A i j * c j) (c : ι → F) :
    ∃ t : Finset F, ∀ T : F →ₗ[L] F,
      (∀ x ∈ t, ∀ y ∈ t, x ≠ 0 → y ≠ 0 → R (T (x*y)/(x*y)) (f (g x) (g y))) →
      0 ≤ ∑ i, ∑ j, c i * T (A i j) * c j := by
  refine Lift.preserve_of_rank
    (fun T x y ↦ x ≠ 0 → y ≠ 0 → R (T (x*y)/(x*y)) (f (g x) (g y))) hsq ?_
    Finset.univ A hs hn c
  intro s a y
  obtain ⟨t,h⟩ := Lift.preserve_rank g hg R hmul hsub hpos f hf hpd
    (fun i : s ↦ a i) (fun i : s ↦ y i)
  refine ⟨t,?_⟩
  intro T ht
  have heq (k : ι → F) : ∑ v ∈ s, k v = ∑ v : s, k v := (Finset.sum_coe_sort s k).symm
  unfold Lift.quad
  simp_rw [heq]
  exact h T ht

end BKT
