module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Pi

/-!
# Strict separation for a finite set of exponents

On finite supports, the strict positivity needed in Theorem 3.7 follows by
separating zero from a compact convex hull. One additional real coordinate
accounts for the squared coefficient of the negative of the Horn form.
-/

public section

open Set Module

namespace BKT

section Separation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- In a finite-dimensional real normed space, the convex hull of a compact
set is compact. Carathéodory bounds the number of points needed. -/
private theorem compact_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let W (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwc (n : ℕ) : IsCompact (W n) := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := 1)) ?_ ?_
    · change IsClosed ({w : Fin n → ℝ | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1})
      rw [ofPred_forall]
      exact (isClosed_iInter (fun i ↦ isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      exact ⟨hw.1, fun i ↦ (Finset.single_le_sum (f := w)
        (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  let F (n : ℕ) (p : (W n) × (Fin n → s)) : E :=
    ∑ i, p.1.val i • (p.2 i).val
  have heq : convexHull ℝ s = ⋃ n ≤ finrank ℝ E + 1, range (F n) := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_range]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hsum, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1), ?_⟩
      let u : W (Fintype.card ι) :=
        ⟨fun i ↦ w (e i), fun i ↦ (hw _).le, (e.sum_comp w).trans hsum⟩
      let y : Fin (Fintype.card ι) → s := fun i ↦ ⟨z (e i), hz (mem_range_self _)⟩
      exact ⟨(u, y), (e.sum_comp (fun i ↦ w i • z i)).trans he⟩
    · rintro ⟨n, -, ⟨w, z⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w.val (fun i ↦ (z i).val)
        w.property.1 w.property.2 (fun i ↦ (z i).property) rfl
  rw [heq]
  refine (finite_le_nat _).isCompact_biUnion (fun n _ ↦ ?_)
  let : CompactSpace (W n) := isCompact_iff_compactSpace.mp (hwc n)
  apply isCompact_range
  unfold F
  refine continuous_finsetSum _ fun i _ ↦ Continuous.smul ?_ ?_
  · exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
  · exact continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

/-- A homogeneous quadratic map with no nontrivial zero sum admits a linear
functional strictly positive on all its nonzero arguments. -/
private theorem positive_functional (q : V → E) (hc : Continuous q)
    (hh : ∀ (r : ℝ) (v : V), q (r • v) = r ^ 2 • q v)
    (hz : ∀ (m : ℕ) (v : Fin m → V), ∑ i, q (v i) = 0 → v = 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ v ≠ 0, 0 < f (q v) := by
  let s := q '' Metric.sphere (0 : V) 1
  have hs : IsCompact s := (isCompact_sphere _ _).image hc
  have hn : (0 : E) ∉ convexHull ℝ s := by
    intro h
    obtain ⟨ι, _, z, w, hr, _, hw, hsum, he⟩ :=
      eq_pos_convex_span_of_mem_convexHull h
    have hpre : ∀ i, ∃ v, v ∈ Metric.sphere (0 : V) 1 ∧ q v = z i :=
      fun i ↦ hr (mem_range_self i)
    choose v hv hq using hpre
    let e := (Fintype.equivFin ι).symm
    let y := fun i ↦ Real.sqrt (w i) • v i
    have hy : ∀ i, q (y i) = w i • z i := fun i ↦ by
      unfold y
      rw [hh, Real.sq_sqrt (hw i).le, hq]
    have hz' := hz _ (fun j ↦ y (e j)) (by
      rw [← he, ← e.sum_comp (fun i ↦ w i • z i)]
      exact Finset.sum_congr rfl fun j _ ↦ hy _)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 by rw [hsum]; exact one_ne_zero)
    have hvi : v i ≠ 0 := by
      have := hv i
      intro hi
      simp [hi] at this
    have hzero : y i = 0 := by simpa using congrFun hz' (e.symm i)
    exact smul_ne_zero (Real.sqrt_pos.mpr (hw i)).ne' hvi hzero
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ s) (compact_convexHull hs).isClosed hn
  rw [map_zero] at hu
  refine ⟨f.toLinearMap, fun v hv ↦ ?_⟩
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hp := hu.trans (hf (q (‖v‖⁻¹ • v))
    (subset_convexHull ℝ s ⟨_, hunit, rfl⟩))
  rw [hh, map_smul, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end Separation

section Moments

variable {ι J G : Type} [Fintype ι] [Fintype J] [AddCommGroup G]

/-- Monomials are represented by unit vectors in the finite-dimensional
space of coefficients on the finite support used for separation. -/
private theorem monomial_model (a : ι → G) (b : J → G) :
    ∃ (S : Type) (_ : Fintype S) (μ : G → S → ℝ),
      ∀ F : G → ℝ, ∃ l : (S → ℝ) →ₗ[ℝ] ℝ,
        (∀ i j, l (μ (a i + a j)) = F (a i + a j)) ∧
        (∀ i j, l (μ (b i + b j)) = F (b i + b j)) := by
  classical
  let T := range (fun x : ι × ι ↦ a x.1 + a x.2) ∪
    range (fun x : J × J ↦ b x.1 + b x.2)
  have ht : T.Finite := (finite_range _).union (finite_range _)
  let : Fintype T := ht.fintype
  let μ : G → T → ℝ := fun x j ↦ if j.val = x then 1 else 0
  refine ⟨T, inferInstance, μ, fun F ↦ ?_⟩
  let l : (T → ℝ) →ₗ[ℝ] ℝ := ∑ x : T, F x.val • LinearMap.proj x
  have he (x : G) (hx : x ∈ T) : l (μ x) = F x := by
    change l (μ (⟨x, hx⟩ : T).val) = F (⟨x, hx⟩ : T).val
    generalize (⟨x, hx⟩ : T) = y
    simp [l, LinearMap.sum_apply, μ, ← Subtype.ext_iff]
  exact ⟨l, fun i j ↦ he _ (Or.inl ⟨(i, j), rfl⟩), fun i j ↦ he _ (Or.inr ⟨(i, j), rfl⟩)⟩

/-- Finite-support moment separation. Strict positivity of the Hankel form
and strict negativity on the prescribed polynomial follow simultaneously. -/
theorem finite_moment (a : ι → G) (b : J → G) (p : J → J → ℝ)
    (h : ∀ (m : ℕ) (c : Fin m → ι → ℝ) (r : ℝ), 0 ≤ r →
      (∀ F : G → ℝ, r * (∑ i, ∑ j, p i j * F (b i + b j)) =
        ∑ k, ∑ i, ∑ j, c k i * c k j * F (a i + a j)) → r = 0 ∧ c = 0) :
    ∃ f : G → ℝ, (∑ i, ∑ j, p i j * f (b i + b j)) < 0 ∧
      ∀ c : ι → ℝ, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * f (a i + a j) * c j := by
  classical
  obtain ⟨S, _, μ, hμ⟩ := monomial_model a b
  let P := ∑ i, ∑ j, p i j • μ (b i + b j)
  let Q : (ι → ℝ) → S → ℝ :=
    fun c ↦ ∑ i, ∑ j, (c i * c j) • μ (a i + a j)
  let q : (ι → ℝ) × ℝ → S → ℝ := fun v ↦ Q v.1 - v.2 ^ 2 • P
  have hc : Continuous q := by
    unfold q Q
    fun_prop
  have hh (r : ℝ) (v : (ι → ℝ) × ℝ) : q (r • v) = r ^ 2 • q v := by
    simp only [q, Q, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_sub,
      Finset.smul_sum, smul_smul, mul_pow]
    simp only [show ∀ x y : ℝ, r * x * (r * y) = r ^ 2 * (x * y) by intros; ring]
  have hz (m : ℕ) (v : Fin m → (ι → ℝ) × ℝ) (hv : ∑ i, q (v i) = 0) : v = 0 := by
    simp only [q, Finset.sum_sub_distrib, sub_eq_zero] at hv
    let r := ∑ i, (v i).2 ^ 2
    have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hid (F : G → ℝ) : r * (∑ i, ∑ j, p i j * F (b i + b j)) =
        ∑ k, ∑ i, ∑ j, (v k).1 i * (v k).1 j * F (a i + a j) := by
      obtain ⟨l, ha, hb⟩ := hμ F
      simpa only [Q, P, r, Finset.sum_mul, map_sum, map_smul, smul_eq_mul, ha, hb] using congrArg l hv.symm
    obtain ⟨hr0, hc0⟩ := h m (fun i ↦ (v i).1) r hr hid
    funext i
    refine Prod.ext (congrFun hc0 i) ?_
    have hle : (v i).2 ^ 2 ≤ r :=
      Finset.single_le_sum (f := fun k ↦ (v k).2 ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hr0) (sq_nonneg _))
  obtain ⟨l, hl⟩ := positive_functional q hc hh hz
  refine ⟨fun x ↦ l (μ x), ?_, fun c hc ↦ ?_⟩
  · have h0 := hl (0, 1) (by simp)
    simpa [q, Q, P, map_sum] using h0
  · have hc' : c ≠ 0 := by
      obtain ⟨i, hi⟩ := hc
      exact fun he ↦ hi (congrFun he i)
    have h1 := hl (c, 0) (by simp [hc'])
    simpa [q, Q, map_sum, mul_assoc, mul_comm, mul_left_comm] using h1

end Moments

end BKT
