module

public import BKT318.Horn
public import BKT318.Moment

/-!
# A normalized separating moment sequence on each finite support
-/

public section

namespace BKT

/-- Finite version of the separator in Theorem 3.7 for the Horn polynomial. -/
theorem exists_moment (s : Finset (Fin 5 → ℚ)) :
    ∃ f : (Fin 5 → ℚ) → ℝ, f 0 = 1 ∧ (∑ i, ∑ j, horn i j * f (e i + e j)) < 0 ∧
      ∀ c : ↥s → ℝ, (∃ i, c i ≠ 0) →
        0 < ∑ i, ∑ j, c i * f (i.val + j.val) * c j := by
  classical
  let t := insert (0 : Fin 5 → ℚ) s
  obtain ⟨f, hf, hp⟩ := finite_moment (fun i : t ↦ i.val) e horn
    (horn_no_sos _ Subtype.val_injective)
  let z : t := ⟨0, Finset.mem_insert_self _ _⟩
  have h0 : 0 < f 0 := by
    have := hp (fun i ↦ if z = i then 1 else 0) ⟨z, by simp⟩
    simpa [ite_mul, mul_ite, z] using this
  have hdiv {I : Type} [Fintype I] (u : I → ℝ) :
      ∑ i, u i / f 0 = (∑ i, u i) / f 0 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  refine ⟨fun x ↦ f x / f 0, div_self h0.ne', ?_, fun c hc ↦ ?_⟩
  · simp only [← mul_div_assoc, hdiv]
    exact div_neg_of_neg_of_pos hf h0
  let g : ↥s → ↥t := fun x ↦ ⟨x.val, Finset.mem_insert_of_mem x.property⟩
  have hg : Function.Injective g := fun i j h ↦ Subtype.ext (congrArg (fun x : t ↦ x.val) h)
  let d : ↥t → ℝ := Function.extend g c 0
  have hd : ∃ i, d i ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨g i, by simpa [d, hg.extend_apply] using hi⟩
  have he : (∑ i, ∑ j, c i * f (i.val + j.val) * c j) =
      ∑ i, ∑ j, d i * f (i.val + j.val) * d j := by
    refine Fintype.sum_of_injective g hg _ _ (by simp +contextual [d]) (fun i ↦ ?_)
    refine Fintype.sum_of_injective g hg _ _ (by simp +contextual [d]) (fun j ↦ ?_)
    simp only [d, hg.extend_apply]
    rfl
  simp only [← mul_div_assoc, div_mul_eq_mul_div, hdiv]
  rw [he]
  exact div_pos (hp _ hd) h0

end BKT
