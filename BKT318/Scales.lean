module

public import BKT318.Residue
public import BKT318.Weight

/-! # The value group of the iterated ultrapower

Relative sizes are compared pointwise in the outer ultrafilter. On the
nonzero classes the logarithmic weight is an injective additive coordinate.
-/

@[expose] public section
noncomputable section

open Filter ArchimedeanClass
namespace BKT.Tower

theorem scalar_size (r : L) (x : F) (hr : r ≠ 0) (hx : x ≠ 0) : g (r • x) = g x := by
  apply Subtype.ext
  rw [g_val (smul_ne_zero hr hx), g_val hx, Algebra.smul_def]
  obtain ⟨r,rfl⟩ := seq_surj r
  obtain ⟨x,rfl⟩ := rep x
  rw [scalar_seq]
  apply (mag_eq (x := fun i ↦ real (r i) * x i) (y := x)).mpr
  filter_upwards [(seq_ne (x := r) (y := fun _ ↦ 0)).mp hr] with i hi
  rw [mk_mul, mk_map_of_archimedean' real hi, zero_add]

theorem size_add_of_lt (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (h : g x < g y) :
    x + y ≠ 0 ∧ g (x+y) = g y := by
  rw [← Subtype.coe_lt_coe, g_val hx, g_val hy] at h
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  have he : magnitude (series x + series y) = magnitude (series y) := by
    apply (mag_eq (x := fun i ↦ x i + y i) (y := y)).mpr
    exact (mag_lt.mp h).mono fun _ hi ↦ mk_add_eq_mk_right hi
  have hn : series x + series y ≠ 0 := by
    apply (snz (x := fun i ↦ x i + y i)).mpr
    filter_upwards [mag_lt.mp h, snz.mp hy] with i hi hiy
    apply mk_eq_top_iff.not.mp
    rw [mk_add_eq_mk_right hi]
    exact mk_eq_top_iff.not.mpr hiy
  refine ⟨hn, Subtype.ext ?_⟩
  rw [g_val hn, g_val hy, he]

theorem size_le (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y ≠ 0) :
    g (x+y) ≤ max (g x) (g y) := by
  rw [← Subtype.coe_le_coe]
  change (g (x+y)).val ≤ max (g x).val (g y).val
  rw [g_val hx, g_val hy, g_val h]
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  change seq (fun i ↦ min (mk (x i)) (mk (y i))) ≤ seq (fun i ↦ mk (x i + y i))
  exact seq_le.mpr (Eventually.of_forall fun _ ↦ min_le_mk_add _ _)

theorem growth (f : GroupOfSizes → L) (hf : ∀ u, f u ≠ 0) : Growth g f :=
  ⟨leading_cancel, scalar_size, size_add_of_lt, size_le, hf⟩

abbrev V := Up V0

def logWeight (x : F) : V := Germ.map weight (show Up L from x)

theorem logWeight_eq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logWeight x = logWeight y ↔ g x = g y := by
  rw [← Subtype.val_inj, g_val hx, g_val hy]
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  change seq (fun i ↦ weight (x i)) = seq (fun i ↦ weight (y i)) ↔ _
  rw [seq_eq, mag_eq]
  exact eventually_congr <| (snz.mp hx).and (snz.mp hy) |>.mono
    fun _ hi ↦ weight_eq hi.1 hi.2

theorem logWeight_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logWeight (x*y) = logWeight x + logWeight y := by
  obtain ⟨x,rfl⟩ := rep x
  obtain ⟨y,rfl⟩ := rep y
  change seq (fun i ↦ weight (x i*y i)) = seq (fun i ↦ weight (x i) + weight (y i))
  exact seq_eq.mpr <| ((snz.mp hx).and (snz.mp hy)).mono fun _ hi ↦ weight_mul hi.1 hi.2

theorem representative (a : GroupOfSizes) : ∃ x : F, x ≠ 0 ∧ g x = a := by
  obtain ⟨x,hx⟩ := a.property
  exact ⟨x, x.property, Subtype.ext ((g_val x.property).trans hx)⟩

def w (a : GroupOfSizes) : V := logWeight (representative a).choose

theorem w_g {x : F} (hx : x ≠ 0) : w (g x) = logWeight x :=
  (logWeight_eq (representative (g x)).choose_spec.1 hx).mpr
    (representative (g x)).choose_spec.2

theorem w_inj : Function.Injective w := by
  intro a b
  obtain ⟨x,hx,rfl⟩ := representative a
  obtain ⟨y,hy,rfl⟩ := representative b
  rw [w_g hx, w_g hy, logWeight_eq hx hy]
  exact id

theorem w_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (g (x*y)) = w (g x) + w (g y) := by
  rw [w_g hx, w_g hy, w_g (mul_ne_zero hx hy), logWeight_mul hx hy]

theorem w_one : w (g 1) = 0 := by
  have h := w_mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact add_left_cancel (a := w (g 1)) (h.symm.trans (add_zero _).symm)

open Cardinal in
theorem card_V : Cardinal.mk V ≤ continuum := by
  refine (mk_le_of_surjective (show Function.Surjective (@seq V0) from seq_surj)).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right weight_card).trans continuum_power_aleph0.le

theorem independent_family :
    ∃ t : Fin 5 → F, (∀ i, 0 < t i) ∧ LinearIndependent ℚ (fun i ↦ w (g (t i))) := by
  obtain ⟨t, ht, hi⟩ := weight_family
  let d : V0 →ₗ[ℚ] V :=
    { toFun := Germ.const
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hd : Function.Injective d := fun _ _ h ↦ Germ.const_inj.mp h
  have hp (i : Fin 5) : 0 < diag (t i) :=
    (slt (x := fun _ ↦ 0) (y := fun _ ↦ t i)).mpr <| Eventually.of_forall fun _ ↦ ht i
  refine ⟨fun i ↦ diag (t i), hp, ?_⟩
  simp_rw [w_g (hp _).ne']
  exact hi.map' d (LinearMap.ker_eq_bot.mpr hd)

end BKT.Tower
