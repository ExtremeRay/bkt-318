module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Copositive matrices and positive definitions

A symmetric matrix is represented by its entries in the full coordinate
space, with symmetry imposed explicitly. The order used for semidefiniteness
and copositivity comes from the ordered field in which a formula is evaluated.
-/

@[expose] public section

noncomputable section

namespace BKT

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive semidefiniteness, including symmetry. -/
def PSD {n : ℕ} (A : Fin n → Fin n → K) : Prop :=
  (∀ i j, A i j = A j i) ∧
  ∀ x : Fin n → K, 0 ≤ ∑ i, ∑ j, x i * A i j * x j

/-- Copositivity tests the quadratic form on the nonnegative orthant. -/
def Copositive {n : ℕ} (A : Fin n → Fin n → K) : Prop :=
  (∀ i j, A i j = A j i) ∧
  ∀ x : Fin n → K, (∀ i, 0 ≤ x i) → 0 ≤ ∑ i, ∑ j, A i j * x i * x j

/-- A real affine symmetric matrix pencil in variables indexed by ι. -/
structure Pencil (ι : Type) where
  size : ℕ
  constant : Fin size → Fin size → ℝ
  coeff : ι → Fin size → Fin size → ℝ
  constant_symm : ∀ i j, constant i j = constant j i
  coeff_symm : ∀ a i j, coeff a i j = coeff a j i

/-- Evaluation of a matrix pencil over a field with a specified real embedding. -/
def Pencil.eval {ι : Type} [Fintype ι] (r : ℝ →+* K) (P : Pencil ι) (x : ι → K)
    (i j : Fin P.size) : K :=
  r (P.constant i j) + ∑ a, r (P.coeff a i j) * x a

/-- Positive first-order formulas over spectrahedra, equality and disequality.
A block of m fresh variables extends the variable set by a disjoint sum. -/
inductive Formula : Type → Type 1 where
  | lmi {ι : Type} (P : Pencil ι) : Formula ι
  | eq {ι : Type} (i j : ι) : Formula ι
  | ne {ι : Type} (i j : ι) : Formula ι
  | conj {ι : Type} (φ ψ : Formula ι) : Formula ι
  | disj {ι : Type} (φ ψ : Formula ι) : Formula ι
  | ex {ι : Type} (m : ℕ) (φ : Formula (ι ⊕ Fin m)) : Formula ι
  | all {ι : Type} (m : ℕ) (φ : Formula (ι ⊕ Fin m)) : Formula ι

/-- Semantics of a positive formula. -/
def Formula.Holds (r : ℝ →+* K) {ι : Type} [Fintype ι] : Formula ι → (ι → K) → Prop
  | .lmi P, x => PSD (Pencil.eval r P x)
  | .eq i j, x => x i = x j
  | .ne i j, x => x i ≠ x j
  | .conj φ ψ, x => Formula.Holds r φ x ∧ Formula.Holds r ψ x
  | .disj φ ψ, x => Formula.Holds r φ x ∨ Formula.Holds r ψ x
  | .ex m φ, x => ∃ y : Fin m → K, Formula.Holds r φ (Sum.elim x y)
  | .all m φ, x => ∀ y : Fin m → K, Formula.Holds r φ (Sum.elim x y)

variable {ι : Type} [Fintype ι]

/-- A projection of the solution set of one linear matrix inequality,
with m auxiliary variables. -/
def IsSpectrahedralShadow (S : Set (ι → ℝ)) : Prop :=
  ∃ (m : ℕ) (P : Pencil (ι ⊕ Fin m)), ∀ x, x ∈ S ↔
    ∃ y : Fin m → ℝ, PSD (Pencil.eval (RingHom.id ℝ) P (Sum.elim x y))

/-- Definability by a positive formula in the indicated relational structure. -/
def PositivelyDefinable (S : Set (ι → ℝ)) : Prop :=
  ∃ φ : Formula ι, ∀ x, Formula.Holds (RingHom.id ℝ) φ x ↔ x ∈ S

/-- The cone of real symmetric copositive matrices in entry coordinates. -/
def copositiveCone (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {A | Copositive (fun i j ↦ A (i,j))}

end BKT

namespace BKT

/-- Bodirsky, Kummer and Thom, JEMS 28 (2026), Corollary 3.18, p. 2246.
For n ≥ 5, the cone of real symmetric copositive matrices has no
spectrahedral lift and no positive first-order definition using
spectrahedra, equality and disequality. -/
theorem corollary_3_18 (n : ℕ) (hn : 5 ≤ n) :
    ¬ IsSpectrahedralShadow (copositiveCone n) ∧
    ¬ PositivelyDefinable (copositiveCone n) := by
  sorry

end BKT
