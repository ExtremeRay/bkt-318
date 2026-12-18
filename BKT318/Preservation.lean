module

public import BKT318.Statement
public import BKT318.Partial

/-!
# Preservation of positive formulas

An LMI with finitely many entries can be tested after extending a partial
map to the finitely many products needed for a positive semidefinite
decomposition. For existential quantifiers extend the domain to contain
witnesses. For universal quantifiers extend the image to contain the tuple
being tested. This proves the preservation implication of Proposition 3.12
without requiring a single map defined on the entire field.
-/

public section

namespace BKT.Partial

variable {F L G ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field L] [Algebra L F] [LinearOrder G] {g : F → G} {f : G → L}

theorem preserves_psd [LinearOrder L] [IsStrictOrderedRing L] (p : Partial g f) (h : Growth g f)
    (R : F → L → Prop)
    (hmul : ∀ {x y a b}, R x a → R y b → R (x * y) (a * b))
    (hsub : ∀ {x y a b}, R x a → R y b → R (x - y) (a - b))
    (hpos : ∀ {x a}, R x a → 0 < a → 0 < x)
    (hbridge : ∀ (x y : F) (z : L), x ≠ 0 → Smaller g (y - z • x) x → R (y / x) z)
    (m : G → G → L) (hm : ∀ i j, m i j = m j i)
    (hprod : ∀ x y : F, x ≠ 0 → y ≠ 0 → f (g (x*y)) = m (g x) (g y))
    (hpd : ∀ {κ : Type} [Fintype κ] (a : κ → G), Function.Injective a →
      ∀ c : κ → L, (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * m (a i) (a j) * c j)
    (hsq : ∀ x : F, 0 < x → ∃ y : F, y^2 = x)
    {n : ℕ} (A : Fin n → Fin n → F) (ha : ∀ i j, A i j ∈ p.S) (hs : PSD A) :
    PSD (fun i j ↦ p.T (A i j)) := by
  classical
  refine ⟨fun i j ↦ congrArg p.T (hs.1 i j),?_⟩
  intro c
  obtain ⟨t,ht⟩ := preserve_psd_finite g h.hg R hmul hsub hpos m hm hpd hsq A hs.1 hs.2 c
  obtain ⟨q,hq,hmem⟩ := p.forth_finset h (t.image₂ (· * ·) t)
  have he (i j) : p.T (A i j) = q.T (A i j) := (hq.2 _ (ha _ _)).symm
  simp_rw [he]
  refine ht q.T ?_
  intro x hx y hy hx0 hy0
  rw [← hprod x y hx0 hy0]
  have hxy := hmem _ (Finset.mem_image₂_of_mem hx hy)
  exact hbridge _ _ _ (mul_ne_zero hx0 hy0) (q.good _ hxy (mul_ne_zero hx0 hy0))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem back_finset (p : Partial g f) (h : Growth g f) (s : Finset F) :
    ∃ q : Partial g f, q.Extends p ∧ ∀ y ∈ s, ∃ x ∈ q.S, q.T x = y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,Extends.refl _,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨q,hq,hmem⟩ := ih
    obtain ⟨r,hr,hy⟩ := q.back h y
    refine ⟨r,hr.trans hq,?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨hy,?_⟩
    intro z hz
    obtain ⟨x,hx,he⟩ := hmem z hz
    exact ⟨x,hr.1 hx,(hr.2 _ hx).trans he⟩

variable [inst : Fintype ι]

omit [IsStrictOrderedRing F] in
theorem formula (p : Partial g f) (h : Growth g f) (r : ℝ →+* L)
    (one : (1:F) ∈ p.S) (fix : p.T 1 = 1)
    (psd : ∀ q : Partial g f, ∀ {n : ℕ} (A : Fin n → Fin n → F),
      (∀ i j, A i j ∈ q.S) → PSD A → PSD (fun i j ↦ q.T (A i j)))
    (φ : Formula ι) (x : ι → F) (hx : ∀ i, x i ∈ p.S)
    (hφ : Formula.Holds ((algebraMap L F).comp r) φ x) :
    Formula.Holds ((algebraMap L F).comp r) φ (fun i ↦ p.T (x i)) := by
  classical
  revert inst x
  induction φ generalizing p with
  | @lmi ι P =>
    intro inst x hx hφ
    let e := (algebraMap L F).comp r
    have hu (z : ℝ) : e z = r z • (1:F) := by simp [e,Algebra.smul_def]
    have hv (z : ℝ) (w : F) : e z * w = r z • w := (Algebra.smul_def _ _).symm
    have he (i j : Fin P.size) : Pencil.eval e P x i j ∈ p.S := by
      unfold Pencil.eval
      rw [hu]
      exact p.S.add_mem (p.S.smul_mem _ one) (p.S.sum_mem
        (fun a _ ↦ by rw [hv]; exact p.S.smul_mem _ (hx a)))
    have hmap : Pencil.eval e P (fun i ↦ p.T (x i)) =
        fun i j ↦ p.T (Pencil.eval e P x i j) := by
      funext i j
      simp only [Pencil.eval,map_add,map_sum]
      congr 1
      · rw [hu,map_smul,fix]
      · exact Finset.sum_congr rfl fun a _ ↦ by rw [hv,hv,map_smul]
    rw [Formula.Holds] at hφ ⊢
    change PSD (Pencil.eval e P (fun i ↦ p.T (x i)))
    rw [hmap]
    exact psd p _ he hφ
  | eq i j =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    exact congrArg p.T hφ
  | ne i j =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    exact fun ht ↦ hφ (p.inj h (hx i) (hx j) ht)
  | conj φ ψ ihφ ihψ =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    exact ⟨ihφ p one fix x hx hφ.1, ihψ p one fix x hx hφ.2⟩
  | disj φ ψ ihφ ihψ =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    exact hφ.imp (ihφ p one fix x hx) (ihψ p one fix x hx)
  | @ex ι m ψ ih =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    obtain ⟨y,hy⟩ := hφ
    obtain ⟨q,hq,hs⟩ := p.forth_finset h (Finset.univ.image y)
    have hxy : ∀ i, Sum.elim x y i ∈ q.S := by
      rintro (i | j)
      · exact hq.1 (hx i)
      · exact hs _ (Finset.mem_image_of_mem y (Finset.mem_univ j))
    refine ⟨fun i ↦ q.T (y i),?_⟩
    have he : Sum.elim (fun i ↦ p.T (x i)) (fun j ↦ q.T (y j)) =
        fun i ↦ q.T (Sum.elim x y i) := by
      funext i
      cases i with
      | inl i => exact (hq.2 _ (hx i)).symm
      | inr j => rfl
    rw [he]
    exact ih q (hq.1 one) ((hq.2 _ one).trans fix) _ hxy hy
  | @all ι m ψ ih =>
    intro inst x hx hφ
    rw [Formula.Holds] at hφ ⊢
    intro y
    obtain ⟨q,hq,hs⟩ := p.back_finset h (Finset.univ.image y)
    choose z hz he using fun i ↦ hs _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
    have hxz : ∀ i, Sum.elim x z i ∈ q.S := by
      rintro (i | j)
      · exact hq.1 (hx i)
      · exact hz j
    have he' : Sum.elim (fun i ↦ p.T (x i)) y = fun i ↦ q.T (Sum.elim x z i) := by
      funext i
      cases i with
      | inl i => exact (hq.2 _ (hx i)).symm
      | inr j => exact (he j).symm
    rw [he']
    exact ih q (hq.1 one) ((hq.2 _ one).trans fix) _ hxz (hφ z)

end BKT.Partial
