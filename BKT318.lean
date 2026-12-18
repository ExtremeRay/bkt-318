module

public import BKT318.Kernel
public import BKT318.Scales
public import BKT318.Obstruction
public import BKT318.Preservation

/-!
# A positive formula cannot recognize copositivity in size at least five

We work in two successive ultrapowers of the reals. A positive definition
transfers twice. The Horn form, rescaled by five elements of independent
logarithmic weights, contradicts preservation by a family of finite partial
linear maps. The forward and backward extension steps handle both quantifiers.
-/

public section
noncomputable section

namespace BKT.Tower

/-- On the coefficient field the partial map fixes every scalar. -/
theorem start {f : GroupOfSizes → L} (h : Growth g f) (h1 : f (g 1) = 1) :
    ∃ p : Partial g f, (1 : F) ∈ p.S ∧ p.T 1 = 1 := by
  let S := Submodule.span L ({1} : Set F)
  have hg : Good g f S LinearMap.id := by
    intro x hx hn
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : r ≠ 0 := by intro hr; exact hn (by rw [hr,zero_smul])
    apply Or.inl
    rw [h.hsm r 1 hr one_ne_zero, h1, one_smul, LinearMap.id_apply, sub_self]
  exact ⟨⟨S, Submodule.fg_span_singleton 1, LinearMap.id, hg⟩,
    Submodule.subset_span (Set.mem_singleton _), rfl⟩

/-- A positive definition would be preserved by each of the partial maps
fixing one, since the maps extend both forwards and backwards. -/
theorem copositive_preserved {n : ℕ} (hdef : PositivelyDefinable (copositiveCone n))
    (f : GroupOfSizes → L) (h : Growth g f)
    (psd : ∀ q : Partial g f, ∀ {k : ℕ} (A : Fin k → Fin k → F),
      (∀ i j, A i j ∈ q.S) → PSD A → PSD (fun i j ↦ q.T (A i j)))
    (p : Partial g f) (hp : (1:F) ∈ p.S) (h1 : p.T 1 = 1)
    (B : Fin n → Fin n → F) (hB : Copositive B) (hmem : ∀ i j, B i j ∈ p.S) :
    Copositive (fun i j ↦ p.T (B i j)) := by
  obtain ⟨φ,hφ⟩ := hdef
  let r := (algebraMap L F).comp (base ℝ)
  have he (x : Fin n × Fin n → F) :
      Formula.Holds r φ x ↔ Copositive (fun i j ↦ x (i,j)) := by
    have ht := transfer (n := n) (RingHom.id ℝ) φ hφ
    exact transfer (n := n) (base ℝ) φ ht x
  let b (ij : Fin n × Fin n) := B ij.1 ij.2
  exact (he (fun i ↦ p.T (b i))).mp <|
    p.formula h (base ℝ) hp h1 psd φ b (fun i ↦ hmem _ _) ((he b).mpr hB)

/-- The strictly positive definite kernel from separation detects Horn's matrix
after a diagonal change of variables, even though its initial scaling is copositive. -/
theorem obstruction (n : ℕ) (hn : 5 ≤ n) : ¬ PositivelyDefinable (copositiveCone n) := by
  classical
  intro hdef
  obtain ⟨t, ht, hi⟩ := independent_family
  obtain ⟨u, h0, hneg, hu, hpd⟩ := exists_kernel card_V _ hi
  let f : GroupOfSizes → L := fun a ↦ u (w a)
  let m (a b : GroupOfSizes) := u (w a + w b)
  have h : Growth g f := growth f (fun a ↦ hu _)
  have prod (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : f (g (x*y)) = m (g x) (g y) :=
    congrArg u (w_mul hx hy)
  have psd (q : Partial g f) {k : ℕ} (A : Fin k → Fin k → F)
      (ha : ∀ i j, A i j ∈ q.S) (hs : PSD A) : PSD (fun i j ↦ q.T (A i j)) :=
    q.preserves_psd h Near near_mul near_sub near_pos bridge m
      (fun i j ↦ congrArg u (add_comm _ _)) prod
      (fun a ha ↦ hpd (w ∘ a) (w_inj.comp ha)) sqrt_F A ha hs
  obtain ⟨p,hp,h1⟩ := start h (by unfold f; rw [w_one,h0])
  let products := Finset.univ.image (fun ij : Fin 5 × Fin 5 ↦ t ij.1 * t ij.2)
  obtain ⟨q,hq,hmem⟩ := p.forth_finset h products
  have htq (i j : Fin 5) : t i * t j ∈ q.S :=
    hmem _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩)
  let r := (algebraMap L F).comp (base ℝ)
  let A (i j : Fin 5) := r (horn i j) * (t i * t j)
  have hr : Copositive (fun i j ↦ r (horn i j)) := horn_up
  have hA : Copositive A := horn_scaled r hr t ht
  have hm (i j : Fin 5) : A i j ∈ q.S := by
    simpa only [A, r, RingHom.comp_apply, Algebra.smul_def] using
      q.S.smul_mem (base ℝ (horn i j)) (htq i j)
  have hbad : ¬ Copositive (fun i j ↦ q.T (A i j)) := by
    refine scaled_negative (base ℝ) t ht q.T Near near_add near_mul near_neg near_scalar
      (fun i j ↦ m (g (t i)) (g (t j))) (fun i j ↦ ?_) hneg
    rw [← prod _ _ (ht i).ne' (ht j).ne']
    have hne := mul_ne_zero (ht i).ne' (ht j).ne'
    exact bridge _ _ _ hne (q.good _ (htq i j) hne)
  obtain ⟨B,hB,hfail,hentries⟩ := pad n hn q.T (map_zero q.T) A hA hbad
  apply hfail
  apply copositive_preserved hdef f h psd q (hq.1 hp) ((hq.2 _ hp).trans h1) B hB
  intro i j
  rcases hentries i j with hz | ⟨a,b,he⟩
  · rw [hz]; exact q.S.zero_mem
  · rw [he]; exact hm a b

end BKT.Tower
