module

public import BKT318.UltraMoment
public import BKT318.Projection
public import BKT318.Strict

/-!
# A strictly positive definite kernel detecting the Horn form

Pull the separating functional back along a rational linear retraction.
The image of the second, injective map lies among the constant elements
of the ultrapower, so the sequence of natural numbers bounds that image.
-/

public section

open Filter

namespace BKT

theorem exists_kernel {V : Type} [AddCommGroup V] [Module ℚ V]
    (hV : Cardinal.mk V ≤ Cardinal.continuum) (v : Fin 5 → V) (hv : LinearIndependent ℚ v) :
    ∃ f : V → Up ℝ, f 0 = 1 ∧ (∑ i, ∑ j, Germ.const (horn i j) * f (v i + v j)) < 0 ∧
      (∀ x, f x ≠ 0) ∧ ∀ {κ : Type} [Fintype κ] (a : κ → V), Function.Injective a →
        ∀ c : κ → Up ℝ, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * f (a i + a j) * c j := by
  obtain ⟨p, hp⟩ := exists_projection v hv
  obtain ⟨d, hd⟩ := exists_injection hV
  let j := (base ℝ).toAddMonoidHom.comp d.toAddMonoidHom
  have hj : Function.Injective j := (base ℝ).injective.comp hd
  let b := seq (fun n ↦ (n : ℝ))
  have hb (x : V) : j x < b := by
    obtain ⟨n, hn⟩ := exists_nat_gt (d x)
    change seq (fun _ ↦ d x) < seq (fun m ↦ (m : ℝ))
    exact seq_lt.mpr <| ((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono
      fun _ hm ↦ hn.trans_le (Nat.cast_le.mpr hm)
  let l : (V → Up ℝ) →ₗ[Up ℝ] Up ℝ :=
    ∑ i, ∑ k, (Germ.const (horn i k) : Up ℝ) • LinearMap.proj (v i + v k)
  have hl (f) : l f = ∑ i, ∑ k, Germ.const (horn i k) * f (v i + v k) := by
    simp [l, LinearMap.sum_apply]
  obtain ⟨f, hf0, hf, hpsd⟩ := ultra_moment
  have he : l (fun x ↦ f (p x)) < 0 := by
    simp only [hl, map_add, hp]; exact hf
  have hg {κ : Type} [Fintype κ] (a : κ → V) (c : κ → Up ℝ) :
      0 ≤ ∑ i, ∑ k, c i * f (p (a i + a k)) * c k := by
    simpa only [map_add] using hpsd (fun i ↦ p (a i)) c
  obtain ⟨u, h0, hneg, hn, hu⟩ :=
    strictify j hj b hb l (fun x ↦ f (p x)) (by rw [map_zero, hf0]) he hg
  exact ⟨u, h0, by rwa [hl] at hneg, hn, hu⟩

end BKT
