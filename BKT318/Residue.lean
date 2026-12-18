module

public import BKT318.Tower

/-!
# Reduction modulo infinitesimals in the iterated ultrapower

At each outer coordinate take the ordinary standard part in the inner
ultrapower. This gives reduction to the field L on relatively bounded
elements. The same operation cancels one leading term.
-/

@[expose] public section
noncomputable section

open Filter ArchimedeanClass
namespace BKT.Tower

def Near (x : F) (a : L) : Prop :=
  Germ.LiftRel (fun (t : L) (r : ℝ) ↦ 0 ≤ ArchimedeanClass.mk t ∧ stdPart t = r) (show Up L from x) a

theorem near_iff {x : ℕ → L} {a : ℕ → ℝ} :
    Near (series x) (seq a) ↔ ∀ᶠ i in U, 0 ≤ mk (x i) ∧ stdPart (x i) = a i :=
  Germ.liftRel_coe

theorem near_scalar (a : L) : Near (algebraMap L F a) a := by
  obtain ⟨a,rfl⟩ := seq_surj a
  rw [scalar_seq]
  exact near_iff.mpr (Eventually.of_forall fun i ↦
    ⟨mk_map_nonneg_of_archimedean real _, stdPart_map_real real _⟩)

theorem near_pos {x : F} {a : L} (h : Near x a) (ha : 0 < a) : 0 < x := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨a,rfl⟩ := seq_surj a
  apply (slt (x := fun _ ↦ 0) (y := x)).mpr
  filter_upwards [near_iff.mp h, (seq_lt (x := fun _ ↦ 0) (y := a)).mp ha] with i hi hp
  exact lt_of_not_ge fun hn ↦ hp.not_ge (hi.2 ▸ stdPart_nonpos hn : a i ≤ 0)

theorem near_neg {x : F} {a : L} (h : Near x a) (ha : a < 0) : x < 0 := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨a,rfl⟩ := seq_surj a
  apply (slt (y := fun _ ↦ 0) (x := x)).mpr
  filter_upwards [near_iff.mp h, (seq_lt (y := fun _ ↦ 0) (x := a)).mp ha] with i hi hp
  exact lt_of_not_ge fun hn ↦ hp.not_ge (hi.2 ▸ stdPart_nonneg hn : 0 ≤ a i)

theorem near_add {x y : F} {a b : L} (h : Near x a) (k : Near y b) : Near (x+y) (a+b) := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  obtain ⟨a,rfl⟩ := seq_surj a
  obtain ⟨b,rfl⟩ := seq_surj b
  apply (near_iff (x := fun i ↦ x i + y i) (a := fun i ↦ a i + b i)).mpr
  filter_upwards [near_iff.mp h, near_iff.mp k] with i hi ki
  exact ⟨(le_min hi.1 ki.1).trans (min_le_mk_add _ _),
    (stdPart_add hi.1 ki.1).trans (congrArg₂ (· + ·) hi.2 ki.2)⟩

theorem near_sub {x y : F} {a b : L} (h : Near x a) (k : Near y b) : Near (x-y) (a-b) := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  obtain ⟨a,rfl⟩ := seq_surj a
  obtain ⟨b,rfl⟩ := seq_surj b
  apply (near_iff (x := fun i ↦ x i - y i) (a := fun i ↦ a i - b i)).mpr
  filter_upwards [near_iff.mp h, near_iff.mp k] with i hi ki
  exact ⟨(le_min hi.1 ki.1).trans (min_le_mk_sub _ _),
    (stdPart_sub hi.1 ki.1).trans (congrArg₂ (· - ·) hi.2 ki.2)⟩

theorem near_mul {x y : F} {a b : L} (h : Near x a) (k : Near y b) : Near (x*y) (a*b) := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  obtain ⟨a,rfl⟩ := seq_surj a
  obtain ⟨b,rfl⟩ := seq_surj b
  apply (near_iff (x := fun i ↦ x i * y i) (a := fun i ↦ a i * b i)).mpr
  filter_upwards [near_iff.mp h, near_iff.mp k] with i hi ki
  exact ⟨by rw [mk_mul]; exact add_nonneg hi.1 ki.1,
    (stdPart_mul hi.1 ki.1).trans (congrArg₂ (· * ·) hi.2 ki.2)⟩

private theorem leading_lt (x y : L) (hx : x ≠ 0) (r : ℝ) :
    mk x < mk (y - real r * x) ↔ 0 < mk (y / x - real r) := by
  have he : y - real r * x = (y / x - real r) * x := by
    rw [sub_mul, div_mul_cancel₀ _ hx]
  rw [he, mk_mul, ← add_lt_add_iff_left_of_ne_top (b := 0) (mk_eq_top_iff.not.mpr hx), zero_add]

theorem smaller_iff {x y : F} (hx : x ≠ 0) :
    Smaller g y x ↔ magnitude y < magnitude x := by
  by_cases hy : y = 0
  · subst y
    refine iff_of_true (.inl rfl) ?_
    obtain ⟨x,rfl⟩ := rep x
    apply (mag_lt (x := fun _ ↦ 0) (y := x)).mpr
    filter_upwards [snz.mp hx] with i hi
    rw [mk_zero]
    exact lt_top_iff_ne_top.mpr (mk_eq_top_iff.not.mpr hi)
  rw [Smaller, or_iff_right hy, ← Subtype.coe_lt_coe, g_val hy, g_val hx]

theorem bridge (x y : F) (z : L) (hx : x ≠ 0)
    (hy : Smaller g (y - z • x) x) : Near (y/x) z := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  obtain ⟨z,rfl⟩ := seq_surj z
  rw [smaller_iff hx, Algebra.smul_def, scalar_seq] at hy
  apply (near_iff (x := fun i ↦ y i / x i) (a := z)).mpr
  filter_upwards [snz.mp hx, (mag_lt (x := fun i ↦ y i - real (z i) * x i)
    (y := x)).mp hy] with i hi h
  have hpos := (leading_lt _ _ hi _).mp h
  have hn : 0 ≤ mk (y i / x i) := by
    have := (le_min hpos.le (mk_map_nonneg_of_archimedean real (z i))).trans
      (min_le_mk_add _ _)
    rwa [sub_add_cancel] at this
  exact ⟨hn, (mk_sub_pos_iff real hn).mp hpos⟩

theorem leading_cancel (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (he : g x = g b) :
    ∃ r : L, Smaller g (x - r • b) b := by
  have hm : magnitude x = magnitude b := by rw [← g_val hx, ← g_val hb, he]
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep b
  refine ⟨seq (fun i ↦ stdPart (x i / b i)), ?_⟩
  rw [smaller_iff hb, Algebra.smul_def, scalar_seq]
  apply (mag_lt (x := fun i ↦ x i - real (stdPart (x i / b i)) * b i) (y := b)).mpr
  filter_upwards [mag_eq.mp hm, snz.mp hb] with i hi hbi
  apply (leading_lt _ _ hbi _).mpr
  apply mk_sub_stdPart_pos real
  have h : mk (x i / b i) + mk (b i) = 0 + mk (b i) := by
    rw [← mk_mul, div_mul_cancel₀ _ hbi, hi, zero_add]
  exact (ArchimedeanClass.add_right_cancel_of_ne_top (mk_eq_top_iff.not.mpr hbi) h).ge

end BKT.Tower
