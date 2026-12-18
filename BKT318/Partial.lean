module

public import BKT318.Positivity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel

/-!
# Back and forth on finite-dimensional spaces

One linear multiplier on an entire series field is unnecessary for positive
formulas. We keep its leading-term rule on a finitely generated space. A
finite-dimensional space represents only finitely many growth classes.
For a new element we can therefore cancel its leading terms until its
remainder has a new class. Assign the multiplier to this remainder exactly.
The same construction in the range gives the reverse extension step.
-/

@[expose] public section

namespace BKT

variable {F L G : Type} [Field F] [Field L] [Algebra L F] [LinearOrder G]

def Smaller (g : F → G) (x y : F) : Prop := x = 0 ∨ g x < g y

structure Growth (g : F → G) (f : G → L) : Prop where
  hg : ∀ x b : F, x ≠ 0 → b ≠ 0 → g x = g b → ∃ r : L, Smaller g (x - r • b) b
  hsm : ∀ (r : L) (x : F), r ≠ 0 → x ≠ 0 → g (r • x) = g x
  hmax : ∀ x y : F, x ≠ 0 → y ≠ 0 → g x < g y → x+y ≠ 0 ∧ g (x+y) = g y
  hle : ∀ x y : F, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → g (x+y) ≤ max (g x) (g y)
  hf : ∀ x, f x ≠ 0

def Good (g : F → G) (f : G → L) (S : Submodule L F) (T : F →ₗ[L] F) : Prop :=
  ∀ x ∈ S, x ≠ 0 → Smaller g (T x - f (g x) • x) x

structure Partial (g : F → G) (f : G → L) where
  S : Submodule L F
  fg : S.FG
  T : F →ₗ[L] F
  good : Good g f S T

variable {g : F → G} {f : G → L}

namespace Growth

theorem leading (h : Growth g f) {x y : F} (hx : x ≠ 0)
    (hy : Smaller g (y - f (g x) • x) x) :
    y ≠ 0 ∧ g y = g x := by
  have hn := smul_ne_zero (h.hf (g x)) hx
  have he := h.hsm _ _ (h.hf (g x)) hx
  rcases hy with heq | hlt
  · rw [sub_eq_zero.mp heq]
    exact ⟨hn, he⟩
  by_cases hz : y - f (g x) • x = 0
  · rw [sub_eq_zero.mp hz]
    exact ⟨hn, he⟩
  simpa only [sub_add_cancel, he] using h.hmax _ _ hz hn (hlt.trans_eq he.symm)

theorem smaller_add (h : Growth g f) {u v x : F} (hu : Smaller g u x)
    (hv : Smaller g v x) : Smaller g (u + v) x := by
  by_cases hz : u + v = 0
  · exact Or.inl hz
  by_cases h₁ : u = 0
  · simpa [h₁] using hv
  by_cases h₂ : v = 0
  · simpa [h₂] using hu
  exact Or.inr <| (h.hle _ _ h₁ h₂ hz).trans_lt <|
    max_lt (hu.resolve_left h₁) (hv.resolve_left h₂)

theorem smaller_smul (h : Growth g f) {u x : F} (hu : Smaller g u x) (r : L) :
    Smaller g (r • u) x := by
  by_cases hr : r = 0
  · exact Or.inl (by rw [hr,zero_smul])
  by_cases hz : u = 0
  · exact Or.inl (by rw [hz,smul_zero])
  exact Or.inr <| (h.hsm _ _ hr hz).trans_lt (hu.resolve_left hz)

theorem sum_class (h : Growth g f) (s : Finset F) (d : F → L)
    (hne : ∀ i ∈ s, i ≠ 0) (hi : Set.InjOn g ↑s)
    (hn : ∑ i ∈ s, d i • i ≠ 0) :
    ∃ i ∈ s, g (∑ j ∈ s, d j • j) = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp] at hn ⊢
    have hpp := Finset.mem_insert_self p s
    by_cases hz : ∑ j ∈ s, d j • j = 0
    · have hdp : d p ≠ 0 := by intro hf; simp [hf,hz] at hn
      exact ⟨p,hpp,by rw [hz, add_zero, h.hsm _ _ hdp (hne _ hpp)]⟩
    obtain ⟨i, hmem, he⟩ := ih (fun i hi ↦ hne _ (Finset.mem_insert_of_mem hi))
      (hi.mono (by intro i hi; exact Finset.mem_insert_of_mem hi)) hz
    have hi' := Finset.mem_insert_of_mem (b := p) hmem
    by_cases hdp : d p = 0
    · exact ⟨i,hi',by rw [hdp, zero_smul, zero_add, he]⟩
    have hn' := smul_ne_zero hdp (hne _ hpp)
    have he' := h.hsm _ _ hdp (hne _ hpp)
    have hdiff : g (d p • p) ≠ g (∑ j ∈ s, d j • j) := by
      rw [he', he]
      intro heq
      exact hp ((hi hpp hi' heq).symm ▸ hmem)
    rcases lt_or_gt_of_ne hdiff with hl | hl
    · exact ⟨i, hi', (h.hmax _ _ hn' hz hl).2.trans he⟩
    · exact ⟨p, hpp, by rw [add_comm, (h.hmax _ _ hz hn' hl).2, he']⟩

/-- Only finitely many growth classes occur in a finite-dimensional subspace. -/
theorem finite_classes (h : Growth g f) {S : Submodule L F} (hfg : S.FG) :
    {a : G | ∃ x ∈ S, x ≠ 0 ∧ g x = a}.Finite := by
  classical
  obtain ⟨s,rfl⟩ := hfg
  obtain ⟨t, hne, hi, _, hr⟩ := Lift.distinct_span g h.hg (s.erase 0)
    (fun _ hx ↦ Finset.ne_of_mem_erase hx)
  have he : Submodule.span L (s : Set F) ≤ Submodule.span L (t : Set F) := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    obtain ⟨d,hd⟩ := hr _ (Finset.mem_erase_of_ne_of_mem hz hx)
    rw [hd]
    exact Submodule.sum_mem _ (fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span hi))
  refine (t.finite_toSet.image g).subset ?_
  rintro _ ⟨x,hx,hx0,rfl⟩
  obtain ⟨d,_,rfl⟩ := Submodule.mem_span_finset.mp (he hx)
  obtain ⟨i,hi',he'⟩ := h.sum_class t d hne hi hx0
  exact ⟨i,hi',he'.symm⟩

/-- Cancel the growth classes represented in a finite-dimensional space.
A smallest attainable class must be a new class. -/
theorem residual (h : Growth g f) {S : Submodule L F} (hfg : S.FG)
    {x : F} (hx : x ∉ S) :
    ∃ u ∈ S, x - u ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → g (x-u) ≠ g y := by
  classical
  have hn (u) (hu : u ∈ S) : x - u ≠ 0 := fun he ↦ hx ((sub_eq_zero.mp he).symm ▸ hu)
  by_contra ht
  have hc (u) (hu : u ∈ S) : ∃ y ∈ S, y ≠ 0 ∧ g (x-u) = g y := by
    by_contra hno
    exact ht ⟨u,hu,hn _ hu,fun y hy hy' he ↦ hno ⟨y,hy,hy',he⟩⟩
  let C := {a : G | ∃ u ∈ S, g (x - u) = a}
  have hf : C.Finite := by
    apply (h.finite_classes hfg).subset
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨y,hy,hy',he⟩ := hc u hu
    exact ⟨y,hy,hy',he.symm⟩
  have hC : C.Nonempty := ⟨_,0,S.zero_mem,rfl⟩
  obtain ⟨_, ⟨u,hu,rfl⟩, hmin⟩ := hf.exists_minimal hC
  obtain ⟨y,hy,hy',he⟩ := hc u hu
  obtain ⟨r,hr⟩ := h.hg _ _ (hn _ hu) hy' he
  have hur := S.add_mem hu (S.smul_mem r hy)
  rw [← sub_add_eq_sub_sub] at hr
  have hl := (hr.resolve_left (hn _ hur)).trans_eq he.symm
  exact hl.not_ge (hmin (show g (x - (u + r • y)) ∈ C from ⟨_,hur,rfl⟩) hl.le)

end Growth

namespace Partial

/-- Agreement on every point of the smaller domain. -/
def Extends (q p : Partial g f) : Prop := p.S ≤ q.S ∧ ∀ x ∈ p.S, q.T x = p.T x

theorem Extends.refl (p : Partial g f) : p.Extends p := ⟨le_rfl,fun _ _ ↦ rfl⟩

theorem Extends.trans {r q p : Partial g f} (hr : r.Extends q) (hq : q.Extends p) :
    r.Extends p :=
  ⟨hq.1.trans hr.1,fun x hx ↦ (hr.2 x (hq.1 hx)).trans (hq.2 x hx)⟩

theorem class_eq (p : Partial g f) (h : Growth g f) {x : F} (hx : x ∈ p.S) (hn : x ≠ 0) :
    p.T x ≠ 0 ∧ g (p.T x) = g x :=
  h.leading hn (p.good _ hx hn)

theorem inj (p : Partial g f) (h : Growth g f) : Set.InjOn p.T ↑p.S := by
  intro x hx y hy he
  by_contra hn
  exact (p.class_eq h (p.S.sub_mem hx hy) (sub_ne_zero.mpr hn)).1
    (by rw [map_sub,he,sub_self])

private theorem extend_rule (p : Partial g f) (h : Growth g f) {x : F}
    (hx : x ≠ 0) (hd : ∀ y ∈ p.S, y ≠ 0 → g x ≠ g y)
    (u : F) (hu : u ∈ p.S) (r : L) (hne : u + r • x ≠ 0) :
    Smaller g ((p.T u + r • f (g x) • x) - f (g (u + r • x)) • (u + r • x)) (u + r • x) := by
  by_cases hr : r = 0
  · subst r
    simp only [zero_smul,add_zero] at hne ⊢
    exact p.good u hu hne
  have hn := smul_ne_zero hr hx
  have he := h.hsm _ _ hr hx
  rw [smul_comm r (f (g x))]
  by_cases hu' : u = 0
  · subst u
    simp only [zero_add,map_zero,he,sub_self]
    exact Or.inl rfl
  rcases lt_or_gt_of_ne (hd u hu hu') with hl | hl
  · have he' : g (u + r • x) = g u := by
      rw [add_comm]
      exact (h.hmax _ _ hn hu' (he.trans_lt hl)).2
    rw [he',smul_add,add_sub_add_comm]
    unfold Smaller
    rw [he']
    apply h.smaller_add (p.good _ hu hu')
    rw [← sub_smul]
    exact h.smaller_smul (Or.inr (he.trans_lt hl)) _
  · have he' : g (u + r • x) = g x := (h.hmax _ _ hu' hn (hl.trans_eq he.symm)).2.trans he
    rw [he',smul_add,add_sub_add_right_eq_sub]
    unfold Smaller
    rw [he',sub_eq_add_neg, ← neg_smul]
    apply h.smaller_add
    · exact Or.inr ((p.class_eq h hu hu').2.trans_lt hl)
    · exact h.smaller_smul (Or.inr hl) _

/-- A new growth class can be given its multiplier exactly. -/
theorem adjoin (p : Partial g f) (h : Growth g f) {x : F} (hx : x ≠ 0)
    (hd : ∀ y ∈ p.S, y ≠ 0 → g x ≠ g y) :
    ∃ q : Partial g f, q.Extends p ∧ x ∈ q.S ∧ q.T x = f (g x) • x ∧
      q.S = p.S ⊔ Submodule.span L {x} := by
  have hx' : x ∉ p.S := fun hxS ↦ hd x hxS hx rfl
  obtain ⟨d,hdx,hdS⟩ := Submodule.exists_le_ker_of_notMem hx'
  let d' : F →ₗ[L] L := (d x)⁻¹ • d
  let T' := p.T + d'.smulRight (f (g x) • x - p.T x)
  have he : T' x = f (g x) • x := by
    simp [T', d',hdx]
  have hs (u : F) (hu : u ∈ p.S) : T' u = p.T u := by
    have hz : d u = 0 := hdS hu
    simp [T',d',hz]
  let S' := p.S ⊔ Submodule.span L {x}
  have good : Good g f S' T' := by
    intro y hy hn
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_add,map_smul,hs _ hu,he]
    exact p.extend_rule h hx hd _ hu r hn
  exact ⟨⟨S',p.fg.sup (Submodule.fg_span_singleton x),T',good⟩,
    ⟨le_sup_left,hs⟩,Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),he,rfl⟩

theorem forth (p : Partial g f) (h : Growth g f) (x : F) :
    ∃ q : Partial g f, q.Extends p ∧ x ∈ q.S := by
  by_cases hx : x ∈ p.S
  · exact ⟨p,Extends.refl _,hx⟩
  obtain ⟨u,hu,hn,hd⟩ := h.residual p.fg hx
  obtain ⟨q,hq,hmem,_⟩ := p.adjoin h hn hd
  exact ⟨q,hq,by simpa using q.S.add_mem hmem (hq.1 hu)⟩

theorem back (p : Partial g f) (h : Growth g f) (y : F) :
    ∃ q : Partial g f, q.Extends p ∧ ∃ x ∈ q.S, q.T x = y := by
  by_cases hy : y ∈ p.S.map p.T
  · exact ⟨p,Extends.refl _,Submodule.mem_map.mp hy⟩
  obtain ⟨_,hu0,hn,hd⟩ := h.residual (p.fg.map p.T) hy
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hu0
  let x := (f (g (y - p.T u)))⁻¹ • (y - p.T u)
  have hx : x ≠ 0 := smul_ne_zero (inv_ne_zero (h.hf _)) hn
  have he : g x = g (y - p.T u) := h.hsm _ _ (inv_ne_zero (h.hf _)) hn
  have hd' : ∀ z ∈ p.S, z ≠ 0 → g x ≠ g z := by
    intro z hz hz'
    obtain ⟨htn,hte⟩ := p.class_eq h hz hz'
    rw [he, ← hte]
    exact hd _ (Submodule.mem_map.mpr ⟨z,hz,rfl⟩) htn
  obtain ⟨q,hq,hmem,ht,_⟩ := p.adjoin h hx hd'
  refine ⟨q,hq,x + u,q.S.add_mem hmem (hq.1 hu),?_⟩
  rw [map_add,ht,hq.2 _ hu,he]
  unfold x
  rw [smul_inv_smul₀ (h.hf _),sub_add_cancel]

theorem forth_finset (p : Partial g f) (h : Growth g f) (s : Finset F) :
    ∃ q : Partial g f, q.Extends p ∧ ∀ x ∈ s, x ∈ q.S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,Extends.refl _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨q,hq,hmem⟩ := ih
    obtain ⟨r,hr,hx⟩ := q.forth h x
    refine ⟨r,hr.trans hq,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨hx,fun y hy ↦ hr.1 (hmem _ hy)⟩

end Partial

end BKT
