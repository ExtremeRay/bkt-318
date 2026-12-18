module

public import BKT318.Ultra
public import BKT318.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic weights in a real ultrapower

A weight is the logarithm of the absolute value modulo bounded hyperreals.
Equality of weights is precisely comparability in the Archimedean
valuation. The quotient by the bounded elements is a rational vector
space. Multiplication by one infinite hyperreal embeds the real line
linearly into this quotient.
-/

@[expose] public section

noncomputable section

open Filter ArchimedeanClass

namespace BKT

private theorem smul_weight (r : ℚ) (x : Up ℝ) : r • x = (r : Up ℝ) * x := by
  obtain ⟨f, rfl⟩ := seq_surj x
  rw [← map_ratCast (base ℝ)]
  exact (seq_eq (x := fun n ↦ r • f n) (y := fun n ↦ (r : ℝ) * f n)).mpr
    (Eventually.of_forall fun _ ↦ Rat.smul_def _ _)

/-- Bounded hyperreals form a rational vector space. -/
def boundedSpace : Submodule ℚ (Up ℝ) where
  carrier := {x | 0 ≤ mk x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change 0 ≤ mk x at hx
    change 0 ≤ mk y at hy
    exact (le_min hx hy).trans (min_le_mk_add x y)
  smul_mem' r x hx := by
    change 0 ≤ mk (r • x)
    rw [smul_weight, mk_mul]
    change 0 ≤ mk x at hx
    exact add_nonneg (mk_ratCast_nonneg _) hx

/-- Additive space of logarithmic weights. -/
abbrev V0 := (Up ℝ) ⧸ boundedSpace

/-- Logarithmic weight, used only for nonzero elements. -/
def weight (x : Up ℝ) : V0 := boundedSpace.mkQ (Germ.map Real.log x)

theorem weight_mul {x y : Up ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight (x * y) = weight x + weight y := by
  unfold weight
  rw [← map_add]
  congr 1
  obtain ⟨x, rfl⟩ := seq_surj x
  obtain ⟨y, rfl⟩ := seq_surj y
  have hx' := (seq_ne (x := x) (y := fun _ ↦ 0)).mp hx
  have hy' := (seq_ne (x := y) (y := fun _ ↦ 0)).mp hy
  exact (seq_eq (x := fun n ↦ Real.log (x n * y n))
    (y := fun n ↦ Real.log (x n) + Real.log (y n))).mpr
    ((hx'.and hy').mono fun _ h ↦ Real.log_mul h.1 h.2)

private theorem abs_seq (x : ℕ → ℝ) : |seq x| = seq (fun i ↦ |x i|) := by
  rcases le_total (0 : Up ℝ) (seq x) with h | h
  · rw [abs_of_nonneg h]
    exact seq_eq.mpr (((seq_le (x := fun _ ↦ 0) (y := x)).mp h).mono
      fun _ hh ↦ (abs_of_nonneg hh).symm)
  · rw [abs_of_nonpos h]
    exact (seq_eq (x := fun i ↦ -x i) (y := fun i ↦ |x i|)).mpr
      (((seq_le (x := x) (y := fun _ ↦ 0)).mp h).mono
        fun _ hh ↦ (abs_of_nonpos hh).symm)

private theorem ratio_log {x y : Up ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    {q : ℝ} (hq : 0 < q) :
    base ℝ q * |y| ≤ |x| ↔
      base ℝ (Real.log q) ≤ Germ.map Real.log x - Germ.map Real.log y := by
  obtain ⟨x, rfl⟩ := seq_surj x
  obtain ⟨y, rfl⟩ := seq_surj y
  have hx' := (seq_ne (x := x) (y := fun _ ↦ 0)).mp hx
  have hy' := (seq_ne (x := y) (y := fun _ ↦ 0)).mp hy
  rw [abs_seq, abs_seq]
  change seq (fun n ↦ q * |y n|) ≤ seq (fun n ↦ |x n|) ↔
    seq (fun _ ↦ Real.log q) ≤ seq (fun n ↦ Real.log (x n) - Real.log (y n))
  rw [seq_le, seq_le]
  apply eventually_congr
  filter_upwards [hx', hy'] with n hxn hyn
  rw [← Real.log_le_log_iff (mul_pos hq (abs_pos.mpr hyn)) (abs_pos.mpr hxn),
    Real.log_mul hq.ne' (abs_ne_zero.mpr hyn), Real.log_abs, Real.log_abs, le_sub_iff_add_le]

private theorem class_iff {x y : Up ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk x ≤ mk y ↔ ∃ r : ℝ, base ℝ r ≤ Germ.map Real.log x - Germ.map Real.log y := by
  have hb : StrictMono (base ℝ) := fun _ _ h ↦ Germ.const_lt h
  rw [mk_le_mk_iff_denselyOrdered (base ℝ) hb]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [← map_zero (base ℝ), hb.lt_iff_lt] at hq
    exact ⟨_, (ratio_log hx hy hq).mp h⟩
  · rintro ⟨r, hr⟩
    refine ⟨Real.exp r, ?_, (ratio_log hx hy (Real.exp_pos r)).mpr ?_⟩
    · rw [← map_zero (base ℝ), hb.lt_iff_lt]
      exact Real.exp_pos r
    · rwa [Real.log_exp]

theorem weight_eq {x y : Up ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight x = weight y ↔ mk x = mk y := by
  unfold weight
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, le_antisymm_iff (a := mk x),
    class_iff hx hy, class_iff hy hx, ← neg_sub (Germ.map Real.log x) (Germ.map Real.log y)]
  let d := Germ.map Real.log x - Germ.map Real.log y
  change 0 ≤ mk d ↔ (∃ r, base ℝ r ≤ d) ∧ ∃ r, base ℝ r ≤ -d
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_int_le_of_mk_nonneg h
    obtain ⟨m, hm⟩ := exists_int_le_of_mk_nonneg (show 0 ≤ mk (-d) by rwa [mk_neg])
    exact ⟨⟨n, by rwa [map_intCast]⟩, ⟨m, by rwa [map_intCast]⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    let j : ℝ →+*o Up ℝ := ⟨base ℝ, fun _ _ h ↦ Germ.const_le h⟩
    exact mk_nonneg_of_le_of_le_of_archimedean j (r := r) (s := -s) hr
      (show d ≤ base ℝ (-s) by rw [map_neg]; simpa only [neg_neg] using neg_le_neg hs)

open Cardinal in
theorem weight_card : Cardinal.mk V0 ≤ Cardinal.continuum := by
  have h : Cardinal.mk (Up ℝ) ≤ Cardinal.mk (ℕ → ℝ) :=
    mk_le_of_surjective (f := @seq ℝ) seq_surj
  refine (mk_le_of_surjective boundedSpace.mkQ_surjective).trans (h.trans ?_)
  simp [mk_real, continuum_power_aleph0]

/-- Exponentials of independent real multiples of an infinite element
give five independent weights. -/
theorem weight_family : ∃ t : Fin 5 → Up ℝ, (∀ i, 0 < t i) ∧
    LinearIndependent ℚ (fun i ↦ weight (t i)) := by
  let w : Up ℝ := seq (fun n ↦ (n : ℝ))
  have hw : mk w < 0 := Hyperreal.archimedeanClassMk_omega_neg
  let l : ℝ →ₗ[ℚ] Up ℝ :=
    { toFun := fun r ↦ base ℝ r * w
      map_add' := by intros; simp only [map_add, add_mul]
      map_smul' := by intros; simp [Rat.smul_def, smul_weight, mul_assoc] }
  have hk : LinearMap.ker (boundedSpace.mkQ.comp l) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have hmem : l x ∈ boundedSpace := (Submodule.Quotient.mk_eq_zero _).mp hx
    change 0 ≤ mk (base ℝ x * w) at hmem
    have hzero : mk (base ℝ x) = 0 := Hyperreal.archimedeanClassMk_coe hn
    rw [mk_mul, hzero, zero_add] at hmem
    exact hw.not_ge hmem
  obtain ⟨v, hv⟩ := exists_real_li
  refine ⟨fun i ↦ Germ.map Real.exp (l (v i)), fun i ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := seq_surj (l (v i))
    change 0 < Germ.map Real.exp (l (v i))
    rw [← hf]
    exact (seq_lt (x := fun _ ↦ 0) (y := fun n ↦ Real.exp (f n))).mpr
      (Eventually.of_forall fun _ ↦ Real.exp_pos _)
  · have he (z : Up ℝ) : Germ.map Real.log (Germ.map Real.exp z) = z := by
      obtain ⟨f, rfl⟩ := seq_surj z
      exact (seq_eq (x := fun n ↦ Real.log (Real.exp (f n))) (y := f)).mpr
        (Eventually.of_forall fun _ ↦ Real.log_exp _)
    simp only [weight, he]
    exact hv.map' _ hk

end BKT
