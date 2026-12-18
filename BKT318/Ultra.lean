module

public import Mathlib.Analysis.Real.Hyperreal

/-! # A countable ultrapower, used twice -/

@[expose] public section
noncomputable section

open Filter

namespace BKT

abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev Up (K : Type) := Germ U K
variable {K : Type}

def seq (x : ℕ → K) : Up K := Germ.ofFun x

def base (K : Type) [Field K] : K →+* Up K where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem seq_eq {x y : ℕ → K} : seq x = seq y ↔ ∀ᶠ i in U, x i = y i := Germ.coe_eq
theorem seq_ne {x y : ℕ → K} : seq x ≠ seq y ↔ ∀ᶠ i in U, x i ≠ y i :=
  (not_congr seq_eq).trans Ultrafilter.eventually_not.symm
theorem seq_lt [Preorder K] {x y : ℕ → K} : seq x < seq y ↔ ∀ᶠ i in U, x i < y i :=
  Germ.coe_lt
theorem seq_le [Preorder K] {x y : ℕ → K} : seq x ≤ seq y ↔ ∀ᶠ i in U, x i ≤ y i :=
  Germ.coe_le

theorem seq_sum {ι : Type} [Fintype ι] [AddCommMonoid K] (x : ι → ℕ → K) :
    (∑ i, seq (x i)) = seq (fun n ↦ ∑ i, x i n) := by
  change (∑ i, Germ.coeAddHom U (x i)) = _
  rw [← map_sum]
  change seq _ = _
  exact congrArg seq (funext fun n ↦ Finset.sum_apply _ _ _)

theorem seq_surj (a : Up K) : ∃ f : ℕ → K, seq f = a := by
  induction a using Germ.inductionOn with
  | _ f => exact ⟨f, rfl⟩

theorem seq_pi {ι : Type} (x : ι → Up K) : ∃ y : ι → ℕ → K, ∀ i, seq (y i) = x i :=
  Classical.axiomOfChoice (fun i ↦ seq_surj (x i))

end BKT
