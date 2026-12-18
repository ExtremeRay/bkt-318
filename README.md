# Copositive matrices have no spectrahedral lift in size five or larger

This Lean 4 project proves **Corollary 3.18** of Manuel Bodirsky, Mario Kummer and
Andreas Thom, [*Spectrahedral shadows and completely positive maps on real closed fields*](https://doi.org/10.4171/JEMS/1509),
*J. Eur. Math. Soc.* **28** (2026), 2233–2259, [p. 2246](https://ems.press/content/serial-article-files/52505#page=14).

For a real symmetric matrix $A$, copositivity means that $x^\top A x\geq 0$ for
every vector $x$ with nonnegative coordinates. For every $n\geq 5$, the cone of
these matrices satisfies both conclusions of the corollary.

1. No linear matrix inequality in the matrix entries and finitely many
   auxiliary real variables describes this cone after projection.
2. Even allowing conjunctions, disjunctions, existential and universal
   quantifiers, and tests for equality and disequality, no positive
   first-order formula over all spectrahedra defines this cone.

The second claim is stronger. An existential block followed by a single
linear matrix inequality already describes any spectrahedral shadow.

## Statement and conventions

The independent [Challenge](Challenge.lean) contains every definition
needed to read the theorem, with Mathlib as its only dependency.
[Solution](Solution.lean) proves the same declaration. To use it elsewhere,
import `Solution`.

```lean
theorem corollary_3_18 (n : ℕ) (hn : 5 ≤ n) :
    ¬ IsSpectrahedralShadow (copositiveCone n) ∧
    ¬ PositivelyDefinable (copositiveCone n)
```

- **Coordinates.** `copositiveCone` uses all $n^2$ entries, with symmetry
  explicitly required in `Copositive`. This is the symmetric matrix convention
  in the paper's identification with quadratic forms. One passes between full
  entries and upper-triangular coordinates by repeating or selecting variables.
- **Spectrahedra.** `Pencil.eval` gives a real symmetric affine matrix pencil
  $A_0+\sum_i x_i A_i$. The `PSD` predicate tests the quadratic form on
  **all** vectors. Both the pencil size and the number of auxiliary variables
  are arbitrary. A linear image can also be expressed as a coordinate projection
  by imposing the equations for the image as pairs of scalar inequalities.
- **Positive definitions.** `Formula` and `Formula.Holds` specify the syntax and
  semantics. “Inequality” means $\ne$, as made explicit in Proposition 3.12
  and Theorem 3.15(5). Repeated, omitted or reordered LMI arguments can be
  absorbed into the coefficients of a pencil. Each quantifier introduces a
  finite block of new variables. A block of size one gives ordinary first-order
  quantification, with no bound on alternations. There is no general negation
  constructor.

## How the proof works

The paper deduces the corollary by applying Theorem 3.15 to the support of
a quadratic form after squaring the variables. Here we prove the obstruction
needed for this particular support directly. The key example is a copositive
matrix that can be rescaled so that a linear transformation preserves the
allowed formulas but takes the matrix outside the cone.

### Horn’s form and the sum-of-squares obstruction

[HornDef](BKT318/HornDef.lean) gives Horn’s matrix $H$ and proves that
$h(x)=x^\top Hx=(\sum_i x_i)^2-4\sum_i x_i x_{i+1}$ is nonnegative on the
orthant, with indices modulo five. Subtracting the smallest coordinate from
all five leaves a vector of the form $(0,a,b,c,d)$ up to cyclic permutation.
Its value is $(a-b+c-d)^2+4ad$, and restoring the common offset only increases
the value.

[Horn](BKT318/Horn.lean) proves Example 3.4 in a form suited to finite-dimensional
separation. For distinct $q_t\in\mathbb Q^5$, the identity
$r h=\sum_k(\sum_t c_{kt}X^{q_t})^2$ with $r\geq 0$ forces $r=0$ and all
$c_{kt}=0$. Any finite support and any finite number of squares are allowed.
The Lean statement tests both sides against every real function on the
exponents, which is equivalent to coefficient equality by testing singletons.

[HornSupport](BKT318/HornSupport.lean) shows that each active exponent has
nonnegative coordinates summing to one. Maximizing a linear functional and
breaking ties by squared norm produces an extreme exponent whose doubled
coefficient cannot cancel. Clearing denominators now gives homogeneous
polynomials of some degree $d>0$ whose squares sum to $r h(x_1^d,\ldots,x_5^d)$.

On three consecutive coordinates $(x,1,y)$ with the other two zero, the
restricted form is $r(x^d-1+y^d)^2$. Every summand before squaring vanishes
on $x^d+y^d=1$. [HornFermat](BKT318/HornFermat.lean) replaces the article’s
Zariski-density and Nullstellensatz argument by an elementary limit. After
replacing $x^d$ by $1-y^d$, the nonzero terms $x^i P_i(y)$ with $0\leq i<d$
have distinct orders $i+d\operatorname{ord}_1(P_i)$ as $x\to 0^+$ and
$y\to 1$. The least order cannot cancel. Hence the remainder vanishes
identically, forcing opposite values on each adjacent pair of coordinate
vectors. The odd cycle forces these values to vanish, contradicting $r>0$.

### From finite separation to a strictly positive definite kernel

For a fixed finite set of rational exponents and a formal sum $g$ on that set,
[Moment](BKT318/Moment.lean) sends $(g,r)$ to the coefficient vector of
$g^2-r^2h$. The convex hull of the image of the unit sphere misses zero by
the Horn obstruction, including its zero-sum case. That hull is compact by
Carathéodory's theorem. Strict separation gives a functional positive on
every nonzero square and negative on $h$. [HornMoment](BKT318/HornMoment.lean)
includes the zero exponent and normalizes the functional at the constant
monomial.

[UltraMoment](BKT318/UltraMoment.lean) exhausts $\mathbb Q^5$ by finite sets.
The sequence of separating functionals gives moments in a real ultrapower
$L$. Every finite moment matrix is positive semidefinite, including for
lists with repeated exponents, and the value on $h$ remains strictly negative.

[Weight](BKT318/Weight.lean) associates to each nonzero element of $L$ the
class of $\log |x|$ modulo the bounded elements. Products become sums. Two
weights agree exactly when the magnitudes bound each other up to positive
real factors. For an infinite positive $\omega$ and five rationally independent
reals $r_i$, the elements $\exp(r_i\omega)$ have independent weights.

[Tower](BKT318/Tower.lean) forms a second ultrapower $F$ of $L$. There are
two ways to place $L$ in $F$. Constant outer sequences retain the five
independent weights. Embedding the real numbers at each outer coordinate
gives the coefficient field over which our maps are linear. These embeddings
agree on the reals. [Residue](BKT318/Residue.lean) takes the inner standard
part coordinatewise. [Scales](BKT318/Scales.lean) relates these relative
growth classes to the ultrapower of the weight space.

[Projection](BKT318/Projection.lean) and [Kernel](BKT318/Kernel.lean) pull
the moments back along a rational linear map sending five independent
weights $v_i$ to the coordinate vectors. The weight space has cardinality
at most the continuum. It admits an additive injection $j$ into the constant
reals of $L$. For $b$ larger than every such real, [Strict](BKT318/Strict.lean)
adds a sufficiently small positive multiple of $v\mapsto 1/(2b-j(v))$
and normalizes at zero again. The added moment matrices on distinct
weights are positive definite Cauchy matrices, proved by induction using
Schur complements. The resulting function $f$ satisfies

$$
f(0)=1,\qquad \sum_{i,j}H_{ij} f(v_i+v_j)<0,
\qquad [f(w_i+w_j)]_{i,j}\succ 0
$$

for every finite list of distinct weights $w_i$.

### Preservation of positive formulas

[Partial](BKT318/Partial.lean) uses maps on finite-dimensional $L$-subspaces
of $F$ in place of a single map on a Hahn field. At every nonzero $x$ in
the domain, $T(x)-f(w(x))x$ vanishes or has strictly smaller magnitude
than $x$. A finite-dimensional space has a spanning family of distinct
growth classes, found by cancelling leading terms. Only finitely many
classes occur. When adjoining a new element we subtract an element of
the space until the remainder has a new class, then give that remainder
its prescribed multiplier. Nonzero multipliers ensure injectivity on
the domain. Applying the same cancellation in the image lets us include
any prescribed target value.

[Positivity](BKT318/Positivity.lean) proves the finite instance of
Theorem 2.13 needed here. Split a positive semidefinite matrix into rank-one
terms and reduce each vector to distinct growth classes by linear operations
over $L$. For such a vector, the entries $T(x_i x_j)/(x_i x_j)$ reduce to a
strictly positive definite moment matrix. Schur complements lift positivity
to the original field. Only finitely many products have to be adjoined.

[Preservation](BKT318/Preservation.lean) proves the implication for formulas
by induction. For existential quantifiers extend the domain to include the
witnesses. For universal quantifiers extend the image to include the tuple
being tested. Injectivity handles disequality.

### The contradiction

[Transfer](BKT318/Transfer.lean) proves directly that a proposed positive
definition over the reals transfers to each of the two ultrapowers.
[Obstruction](BKT318/Obstruction.lean) rescales Horn's matrix using positive
elements $t_i$ of weights $v_i$. The matrix $A_{ij}=H_{ij}t_i t_j$ is
copositive. Choose a partial map fixing $1$ whose domain contains all
products $t_i t_j$. Testing $T(A)$ on the vector with entries $1/t_i$
gives a quadratic form value whose residue is precisely the negative
sum above. This contradicts preservation. Adding zero rows and columns
gives the same contradiction in every larger size.

[BKT318.lean](BKT318.lean) assembles the argument. Its proof of
`BKT.Tower.obstruction` assumes no unproved results from the paper.
The full equivalence in Theorem 3.15 for general supports is outside the
scope of this project.

## Build and verification

The toolchain and Mathlib are pinned to v4.37.0. With Git,
[Elan](https://github.com/leanprover/elan), Bash, Python 3 and Ruby installed,
run these commands in a fresh checkout.

```bash
lake exe cache get
lake build
bash scripts/check.sh
```

The check script scans the sources and metadata, builds the two separate
modules and checks the axioms of the corollary and the Horn obstruction.
Both proofs use precisely `propext`, `Classical.choice` and `Quot.sound`.
The one `sorry` in the independent Challenge is intentional.
The Solution and its dependencies contain no proof holes.

For local replay on Linux with Bubblewrap and user namespaces enabled, run

```bash
bash scripts/verify-comparator.sh
```

[comparator.json](comparator.json) selects the single conjunction
`BKT.corollary_3_18`. The script uses a temporary configuration to run the
pinned toolchain's independent kernels. Palomar verifies the public commit
separately.

## Authorship and provenance

Mario Kummer is the formalization author and responsible maintainer. Manuel
Bodirsky, Mario Kummer and Andreas Thom are the authors of the original
mathematical result. The source article is available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The arguments above adapt the published proof as indicated.

Mario Kummer supplied the article and selected the result. OpenAI Codex
(GPT-6) developed the Lean code, adapted the argument and prepared the
verification scripts and documentation. No independent human review of the
Lean implementation is claimed. See [formalization.yaml](formalization.yaml)
for the scope of the comparison and details of the automation.

This repository contains the complete proof development. The layout, pins
and validation scripts derive from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0).
The local Comparator script leaves cache retrieval to the build step above.
The project is licensed under [Apache-2.0](LICENSE).
