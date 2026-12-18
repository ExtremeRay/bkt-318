module

public import BKT318.Transfer
public import BKT318.HornDef
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-!
# The copositive counterexample

Apply a positive diagonal change of coordinates to Horn's matrix. Testing
the transformed matrix at the reciprocal tuple then detects the negative
value of the separating moment functional.
-/

public section
noncomputable section

open Filter

namespace BKT

private theorem copositive_up {F : Type} [Field F] [LinearOrder F] {n : ℕ}
    (A : Fin n → Fin n → F) (hA : Copositive A) :
    Copositive (fun i j ↦ base F (A i j)) :=
  (Transfer.seq_cop (fun i j _ ↦ A i j)).mpr (Eventually.of_forall fun _ ↦ hA)

theorem horn_up : Copositive (fun i j ↦ base (Up ℝ) (base ℝ (horn i j))) :=
  copositive_up _ (copositive_up horn ⟨horn_symm, horn_nonneg⟩)

theorem horn_scaled {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (r : ℝ →+* F) (hr : Copositive (fun i j ↦ r (horn i j)))
    (t : Fin 5 → F) (ht : ∀ i, 0 < t i) :
    Copositive (fun i j ↦ r (horn i j) * (t i * t j)) := by
  refine ⟨fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [horn_symm, mul_comm (t i)]
  · convert hr.2 (fun i ↦ t i * x i) (fun i ↦ mul_nonneg (ht i).le (hx i)) using 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

theorem scaled_negative {F L : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Algebra L F]
    (r : ℝ →+* L) (t : Fin 5 → F) (ht : ∀ i, 0 < t i)
    (T : F →ₗ[L] F) (R : F → L → Prop)
    (hadd : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b))
    (hmul : ∀ {x y a b}, R x a → R y b → R (x*y) (a*b))
    (hneg : ∀ {x a}, R x a → a < 0 → x < 0)
    (hreal : ∀ a : L, R (algebraMap L F a) a)
    (m : Fin 5 → Fin 5 → L)
    (hbridge : ∀ i j, R (T (t i*t j)/(t i*t j)) (m i j))
    (h : (∑ i, ∑ j, r (horn i j) * m i j) < 0) :
    ¬ Copositive (fun i j ↦ T (algebraMap L F (r (horn i j)) * (t i*t j))) := by
  intro hc
  have hs (x : Fin 5 → F) (a : Fin 5 → L) (ha : ∀ i, R (x i) (a i)) :
      R (∑ i, x i) (∑ i, a i) := by
    classical
    generalize (Finset.univ : Finset (Fin 5)) = s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, map_zero] using hreal 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact hadd (ha i) ih
  apply (hc.2 (fun i ↦ (t i)⁻¹) (fun i ↦ (inv_pos.mpr (ht i)).le)).not_gt
  refine hneg ?_ h
  refine hs _ _ (fun i ↦ hs _ _ (fun j ↦ ?_))
  dsimp only
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  convert hmul (hreal (r (horn i j))) (hbridge i j) using 1
  rw [div_eq_mul_inv, mul_inv]
  ring

end BKT
