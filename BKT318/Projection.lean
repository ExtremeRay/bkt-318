module

public import BKT318.HornDef
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Five independent exponents and the dimension of the value group

Retraction onto the five Horn exponents is linear over the rationals. A
second, injective, linear map into the reals uses the cardinal bound of
Corollary 2.17 of Bodirsky, Kummer and Thom.
-/

public section

namespace BKT

variable {G : Type} [AddCommGroup G] [Module ℚ G]

theorem exists_projection (v : Fin 5 → G) (hv : LinearIndependent ℚ v) :
    ∃ p : G →ₗ[ℚ] (Fin 5 → ℚ), ∀ i, p (v i) = e i := by
  let u := Fintype.linearCombination ℚ v
  have hu : Function.Injective u :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  refine ⟨u.leftInverse, fun i ↦ ?_⟩
  have he : u (e i) = v i := by
    simp [u, Fintype.linearCombination_apply, e, ite_smul]
  rw [← he, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hu)]

open Cardinal Module in
theorem exists_injection (hG : Cardinal.mk G ≤ Cardinal.continuum) :
    ∃ f : G →ₗ[ℚ] ℝ, Function.Injective f := by
  have hr : Module.rank ℚ ℝ = continuum := by
    refine (Free.rank_eq_mk_of_infinite_lt ℚ ℝ ?_).trans mk_real
    simpa [mk_real] using aleph0_lt_continuum
  apply rank_le_iff_exists_linearMap.mp
  rw [hr]
  exact (rank_le_card _ _).trans hG

open Cardinal in
theorem exists_real_li : ∃ v : Fin 5 → ℝ, LinearIndependent ℚ v := by
  obtain ⟨f, hf⟩ := exists_injection (G := Fin 5 → ℚ)
    (mk_le_aleph0.trans aleph0_lt_continuum.le)
  refine ⟨fun i ↦ f (e i), ?_⟩
  have he : LinearIndependent ℚ e := by
    refine linearIndependent_iff_injective_fintypeLinearCombination.mpr ?_
    have h (x : Fin 5 → ℚ) : Fintype.linearCombination ℚ e x = x := by
      funext i
      simp [Fintype.linearCombination_apply, Finset.sum_apply, e]
    exact Function.LeftInverse.injective (g := id) h
  exact he.map' f (LinearMap.ker_eq_bot.mpr hf)

end BKT
