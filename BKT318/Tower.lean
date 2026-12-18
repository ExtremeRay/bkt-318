module

public import BKT318.Ultra
public import BKT318.Partial
import Mathlib.Analysis.Real.Sqrt

/-!
# An iterated ultrapower with two embeddings of the first factor

The inclusion of the coefficient field acts coordinatewise, while the
diagonal embedding preserves the relative sizes of nonstandard elements.
On the real numbers these embeddings coincide.
-/

@[expose] public section
noncomputable section

open Filter ArchimedeanClass
namespace BKT.Tower

abbrev L := Up ℝ

/-- Keeping the type distinct selects the coordinatewise scalar action. -/
def F := Up L

instance : Field F := inferInstanceAs (Field (Up L))
instance : LinearOrder F := inferInstanceAs (LinearOrder (Up L))
instance : IsStrictOrderedRing F := inferInstanceAs (IsStrictOrderedRing (Up L))

def series (x : ℕ → L) : F := seq x
theorem rep (x : F) : ∃ f : ℕ → L, series f = x := seq_surj x
theorem sne {x y : ℕ → L} : series x ≠ series y ↔ ∀ᶠ i in U, x i ≠ y i := seq_ne
theorem slt {x y : ℕ → L} : series x < series y ↔ ∀ᶠ i in U, x i < y i := seq_lt
theorem snz {x : ℕ → L} : series x ≠ 0 ↔ ∀ᶠ i in U, x i ≠ 0 :=
  sne (y := fun _ ↦ 0)

def real : ℝ →+*o L where
  toRingHom := base ℝ
  monotone' := fun _ _ h ↦ Germ.const_le h

def scalar : L →+* F where
  toFun := Germ.map real
  map_zero' := by change series (fun _ ↦ real 0) = _; simp only [map_zero]; rfl
  map_one' := by change series (fun _ ↦ real 1) = _; simp only [map_one]; rfl
  map_add' x y := by
    obtain ⟨x, rfl⟩ := seq_surj x
    obtain ⟨y, rfl⟩ := seq_surj y
    change series (fun i ↦ real (x i + y i)) = _
    simp only [map_add]
    rfl
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := seq_surj x
    obtain ⟨y, rfl⟩ := seq_surj y
    change series (fun i ↦ real (x i * y i)) = _
    simp only [map_mul]
    rfl

instance : Algebra L F := scalar.toAlgebra

def diag : L →+* F := base L

theorem scalar_seq (x : ℕ → ℝ) : algebraMap L F (seq x) = series (fun i ↦ real (x i)) := rfl
theorem scalar_real (r : ℝ) : algebraMap L F (base ℝ r) = diag (base ℝ r) := rfl

theorem sqrt_up {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hs : ∀ x : K, 0 < x → ∃ y : K, y^2 = x) (x : Up K) (hx : 0 < x) :
    ∃ y : Up K, y^2 = x := by
  classical
  obtain ⟨x, rfl⟩ := seq_surj x
  have he (i : ℕ) : ∃ y : K, 0 < x i → y^2 = x i := by
    by_cases h : 0 < x i
    · exact (hs _ h).imp fun _ hy _ ↦ hy
    exact ⟨0,fun h' ↦ (h h').elim⟩
  choose y hy using he
  refine ⟨seq y, ?_⟩
  change seq (fun i ↦ (y i)^2) = seq x
  exact seq_eq.mpr ((seq_lt (x := fun _ ↦ 0) (y := x) |>.mp hx).mono hy)

theorem sqrt_F (x : F) (hx : 0 < x) : ∃ y : F, y^2 = x :=
  sqrt_up (sqrt_up fun r hr ↦ ⟨Real.sqrt r, Real.sq_sqrt hr.le⟩) x hx

/-- The order on growth classes puts the larger magnitude higher. -/
def magnitude (x : F) : (Up (ArchimedeanClass L))ᵒᵈ :=
  OrderDual.toDual (Germ.map ArchimedeanClass.mk (show Up L from x))

def G := Set.range (fun x : {x : F // x ≠ 0} ↦ magnitude x.val)

abbrev GroupOfSizes := ↥G

def g (x : F) : GroupOfSizes := by
  classical
  exact if hx : x = 0 then ⟨magnitude 1, ⟨⟨1,one_ne_zero⟩,rfl⟩⟩
    else ⟨magnitude x, ⟨⟨x,hx⟩,rfl⟩⟩

theorem g_val {x : F} (h : x ≠ 0) : (g x).val = magnitude x := by simp [g, h]

theorem mag_eq {x y : ℕ → L} :
    magnitude (series x) = magnitude (series y) ↔ ∀ᶠ i in U, mk (x i) = mk (y i) :=
  seq_eq (x := fun i ↦ mk (x i)) (y := fun i ↦ mk (y i))
theorem mag_lt {x y : ℕ → L} :
    magnitude (series x) < magnitude (series y) ↔ ∀ᶠ i in U, mk (y i) < mk (x i) :=
  seq_lt (x := fun i ↦ mk (y i)) (y := fun i ↦ mk (x i))
theorem mag_le {x y : ℕ → L} :
    magnitude (series x) ≤ magnitude (series y) ↔ ∀ᶠ i in U, mk (y i) ≤ mk (x i) :=
  seq_le (x := fun i ↦ mk (y i)) (y := fun i ↦ mk (x i))

end BKT.Tower
