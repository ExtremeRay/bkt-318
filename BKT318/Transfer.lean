module

public import BKT318.Statement
public import BKT318.Ultra

/-!
# Transfer of formulas and copositivity along countable ultrapowers

The induction on formulas uses Łoś's theorem directly, so the two fields
used later inherit the required equivalence from the reals without an
appeal to quantifier elimination.
-/

public section
noncomputable section

open Filter

namespace BKT

theorem IsSpectrahedralShadow.positive {ι : Type} [Fintype ι] {S : Set (ι → ℝ)}
    (h : IsSpectrahedralShadow S) : PositivelyDefinable S := by
  obtain ⟨m, P, h⟩ := h
  exact ⟨.ex m (.lmi P), fun x ↦ by simpa only [Formula.Holds] using (h x).symm⟩

namespace Transfer

variable {K : Type} {ι : Type}

private theorem ex_block [Zero K] (P : (ι → Up K) → Prop) (Q : ℕ → (ι → K) → Prop)
    (h : ∀ x : ι → ℕ → K, P (fun i ↦ BKT.seq (x i)) ↔ ∀ᶠ t in U, Q t (fun i ↦ x i t)) :
    (∃ x, P x) ↔ ∀ᶠ t in U, ∃ y, Q t y := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := seq_pi x
    rw [← funext hy] at hx
    exact ((h y).mp hx).mono fun _ ht ↦ ⟨_, ht⟩
  · intro hx
    have H (t : ℕ) : ∃ y, (∃ z, Q t z) → Q t y := by
      by_cases ht : ∃ z, Q t z
      · obtain ⟨y, hy⟩ := ht
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨0, fun h' ↦ (ht h').elim⟩
    choose y hy using H
    exact ⟨_, (h (fun i t ↦ y t i)).mpr (hx.mono hy)⟩

private theorem all_block [Zero K] (P : (ι → Up K) → Prop) (Q : ℕ → (ι → K) → Prop)
    (h : ∀ x : ι → ℕ → K, P (fun i ↦ BKT.seq (x i)) ↔ ∀ᶠ t in U, Q t (fun i ↦ x i t)) :
    (∀ x, P x) ↔ ∀ᶠ t in U, ∀ y, Q t y := by
  apply not_iff_not.mp
  rw [← Ultrafilter.eventually_not]
  simp only [not_forall]
  exact ex_block (fun x ↦ ¬P x) (fun t x ↦ ¬Q t x) fun x ↦
    (not_congr (h x)).trans Ultrafilter.eventually_not.symm

variable [Field K] [LinearOrder K] {n : ℕ}

omit [Field K] [LinearOrder K] in
private theorem symm (A : Fin n → Fin n → ℕ → K) :
    (∀ i j, BKT.seq (A i j) = BKT.seq (A j i)) ↔
      ∀ᶠ t in U, ∀ i j, A i j t = A j i t := by
  simp only [eventually_all, seq_eq]

private theorem seq_psd (A : Fin n → Fin n → ℕ → K) :
    PSD (fun i j ↦ BKT.seq (A i j)) ↔ ∀ᶠ t in U, PSD (fun i j ↦ A i j t) := by
  unfold PSD
  rw [eventually_and, symm]
  apply and_congr_right
  intro _
  apply all_block
  intro x
  have H (i j : Fin n) : BKT.seq (x i) * BKT.seq (A i j) * BKT.seq (x j) =
      BKT.seq (fun t ↦ x i t * A i j t * x j t) := rfl
  simp only [H, seq_sum]
  exact seq_le (x := fun _ ↦ (0 : K))

theorem seq_cop (A : Fin n → Fin n → ℕ → K) :
    Copositive (fun i j ↦ BKT.seq (A i j)) ↔ ∀ᶠ t in U, Copositive (fun i j ↦ A i j t) := by
  unfold Copositive
  rw [eventually_and, symm]
  apply and_congr_right
  intro _
  apply all_block
  intro x
  have H (i j : Fin n) : BKT.seq (A i j) * BKT.seq (x i) * BKT.seq (x j) =
      BKT.seq (fun t ↦ A i j t * x i t * x j t) := rfl
  have hn (y : ℕ → K) : 0 ≤ BKT.seq y ↔ ∀ᶠ t in U, 0 ≤ y t := seq_le (x := fun _ ↦ 0)
  rw [Ultrafilter.eventually_imp]
  simp only [H, seq_sum, eventually_all, hn]

omit [LinearOrder K] in
private theorem pencil_seq [Fintype ι] (r : ℝ →+* K) (P : Pencil ι) (x : ι → ℕ → K) :
    Pencil.eval ((base K).comp r) P (fun i ↦ BKT.seq (x i)) =
      fun i j ↦ BKT.seq (fun t ↦ Pencil.eval r P (fun k ↦ x k t) i j) := by
  funext i j
  have h (k : ι) : ((base K).comp r) (P.coeff k i j) * BKT.seq (x k) =
      BKT.seq (fun t ↦ r (P.coeff k i j) * x k t) := rfl
  simp only [Pencil.eval, h, seq_sum]
  rfl

omit [Field K] [LinearOrder K] in
private theorem elim_seq {κ : Type} (x : ι → ℕ → K) (y : κ → ℕ → K) :
    Sum.elim (fun i ↦ BKT.seq (x i)) (fun j ↦ BKT.seq (y j)) =
      fun a ↦ BKT.seq (fun t ↦ Sum.elim (fun i ↦ x i t) (fun j ↦ y j t) a) := by
  funext a
  cases a <;> rfl

theorem formula_seq (r : ℝ →+* K) (φ : Formula ι) :
    ∀ [Fintype ι] (x : ι → ℕ → K),
    Formula.Holds ((base K).comp r) φ (fun i ↦ BKT.seq (x i)) ↔
      ∀ᶠ t in U, Formula.Holds r φ (fun i ↦ x i t) := by
  induction φ with
  | lmi P =>
    intro _ x
    simp only [Formula.Holds, pencil_seq]
    exact seq_psd (fun i j t ↦ Pencil.eval r P (fun k ↦ x k t) i j)
  | eq i j => intro _ x; simp only [Formula.Holds, seq_eq]
  | ne i j => intro _ x; simp only [Formula.Holds, seq_ne]
  | conj φ ψ ihφ ihψ => intro _ x; simp only [Formula.Holds, ihφ, ihψ, eventually_and]
  | disj φ ψ ihφ ihψ => intro _ x; simp only [Formula.Holds, ihφ, ihψ, Ultrafilter.eventually_or]
  | ex m φ ih =>
    intro _ x
    simp only [Formula.Holds]
    apply ex_block
    intro y
    rw [elim_seq]
    exact ih (fun a t ↦ Sum.elim (fun i ↦ x i t) (fun j ↦ y j t) a)
  | all m φ ih =>
    intro _ x
    simp only [Formula.Holds]
    apply all_block
    intro y
    rw [elim_seq]
    exact ih (fun a t ↦ Sum.elim (fun i ↦ x i t) (fun j ↦ y j t) a)

end Transfer

/-- If a formula detects copositivity over K then it does so over the ultrapower. -/
theorem transfer {K : Type} [Field K] [LinearOrder K] {n : ℕ} (r : ℝ →+* K)
    (φ : Formula (Fin n × Fin n))
    (h : ∀ A, Formula.Holds r φ A ↔ Copositive (fun i j ↦ A (i,j))) :
    ∀ A, Formula.Holds ((base K).comp r) φ A ↔ Copositive (fun i j ↦ A (i,j)) := by
  intro A
  obtain ⟨x, hx⟩ := seq_pi A
  rw [← funext hx, Transfer.formula_seq, Transfer.seq_cop]
  simp only [h]

/-- A witness to the failure of copositivity preservation in size five
extends by zero rows and columns. No new entries other than zero are used. -/
theorem pad {F : Type} [Field F] [LinearOrder F] (n : ℕ) (hn : 5 ≤ n) (T : F → F)
    (hT : T 0 = 0) (A : Fin 5 → Fin 5 → F) (hA : Copositive A)
    (hB : ¬ Copositive (fun i j ↦ T (A i j))) :
    ∃ B : Fin n → Fin n → F, Copositive B ∧ ¬ Copositive (fun i j ↦ T (B i j)) ∧
      ∀ i j, B i j = 0 ∨ ∃ u v, B i j = A u v := by
  classical
  let e := Fin.castLE hn
  have he : Function.Injective e := Fin.castLE_injective hn
  let B (i j : Fin n) : F :=
    Function.extend e (fun u ↦ Function.extend e (A u) 0 j) 0 i
  have hleft (i : Fin n) (hi : i ∉ Set.range e) (j : Fin n) : B i j = 0 :=
    Function.extend_apply' _ _ i hi
  have hright (j : Fin n) (hj : j ∉ Set.range e) (i : Fin n) : B i j = 0 := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hi
      unfold B
      rw [he.extend_apply]
      exact Function.extend_apply' _ _ j hj
    exact hleft i hi j
  have hbase (u v : Fin 5) : B (e u) (e v) = A u v := by
    unfold B
    rw [he.extend_apply, he.extend_apply]
  have hev (f : F → F) (hf : f 0 = 0) (x : Fin n → F) :
      ∑ u, ∑ v, f (A u v) * x (e u) * x (e v) =
        ∑ i, ∑ j, f (B i j) * x i * x j := by
    refine Fintype.sum_of_injective e he _ _ ?_ (fun u ↦ ?_)
    · intro i hi
      simp [hleft i hi, hf]
    · refine Fintype.sum_of_injective e he _ _ ?_ (fun v ↦ by rw [hbase])
      intro j hj
      simp [hright j hj, hf]
  refine ⟨B, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨u, rfl⟩ := hi
        obtain ⟨v, rfl⟩ := hj
        rw [hbase, hbase, hA.1]
      rw [hright j hj, hleft j hj]
    rw [hleft i hi, hright i hi]
  · intro x hx
    exact (hev id rfl x) ▸ hA.2 (fun u ↦ x (e u)) (fun u ↦ hx _)
  · intro hb
    apply hB
    refine ⟨fun i j ↦ congrArg T (hA.1 i j), fun x hx ↦ ?_⟩
    let y := Function.extend e x (fun _ ↦ 0)
    have hy (i : Fin n) : 0 ≤ y i := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨u, rfl⟩ := hi
        simpa [y, he.extend_apply] using hx u
      rw [show y i = 0 from Function.extend_apply' _ _ i hi]
    have h := hb.2 y hy
    rw [← hev T hT y] at h
    simpa only [y, he.extend_apply] using h
  · intro i j
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨u, rfl⟩ := hi
        obtain ⟨v, rfl⟩ := hj
        exact .inr ⟨u, v, hbase u v⟩
      exact .inl (hright j hj i)
    exact .inl (hleft i hi j)

end BKT
