# Super-solutions to fully nonlinear equations with measurable ingredients

A Lean 4 formalization of the paper *On super-solutions to fully nonlinear equations with measurable
ingredients* by Filipe Gomes and Edgard A. Pimentel.

## What is proved

The statements, with all the definitions they use, are in [`Challenge.lean`](Challenge.lean).

| Paper | Lean (namespace `GomesPimentel`) | Depends on unproved results? |
| --- | --- | --- |
| Theorem 1: flipping one-sided control | `theorem_1_flipping` | No |
| Proposition 2: maximum principle for one-sided regular functions | `proposition_2_maximum_principle` | No |
| Theorem 2: `C^{1,μ}` regularity, `d/2 < p < d < q` | `theorem_2_gradient_holder` | Yes, `WeakHarnackLp` |
| Theorem 3 (unlabelled): `C^{1,μ}` regularity, `d < p ≤ q` | `theorem_3_gradient_holder` | Yes, `WeakHarnackLd` |
| Theorem 4: inclusion in the class of super-solutions | `theorem_4_solution_class` | No |

## What is assumed

Theorems 2 and 3 take the weak Harnack inequality for `L^p`-viscosity super-solutions as an explicit
hypothesis. It is Proposition 1 of the paper, cited there from S. Koike and A. Święch, *Weak Harnack
inequality for fully nonlinear uniformly elliptic PDE with unbounded ingredients*, J. Math. Soc.
Japan 61 (2009). It is not proved here. No axioms are added: the proofs use only `propext`,
`Quot.sound` and `Classical.choice`.

## Differences from the paper

- In Theorem 2, the requirement that `p` exceed the Escauriaza exponent is replaced by the hypothesis
  that the weak Harnack inequality holds for the given parameters.
- The doubling property of `σ` is not needed in Theorem 1 or Proposition 2, so it is dropped.
- The statements say what each constant depends on. In Theorem 3 the constant depends on a bound for
  `‖f‖_{L^p(B₁)}`, which the paper does not mention.
- Theorem 3 uses `‖u‖_{L^∞(B_{3/4})}` where the paper has `‖u‖_{L^∞(B₁)}`, which is a stronger estimate.
- The remarks of the paper are not formalized. In particular, control from above and the class of
  sub-solutions are left out.
- Three conventions that the paper leaves implicit were confirmed by one of its authors: "touches from
  below" means `P(x₀) = u(x₀)` and `P ≤ u` near `x₀`; matrix norms are operator norms; a paraboloid is
  any quadratic polynomial.

## How the proofs go

- **Theorem 1** and **Theorem 4** follow the paper. In Theorem 4 the flipping argument is applied one
  scale at a time, because the paraboloid touches `u` only near the contact point.
- **Proposition 2** is proved without mollification. The one-sided modulus at a midpoint `m` gives
  `2u(m) ≤ u(m+h) + u(m-h) + 2|h|σ(|h|)`. Averaging in `h` bounds `u` from above, and averaging in `m`
  with one endpoint fixed bounds it from below. For `p < 1`, a weighted supremum replaces the iteration
  lemma.
- **Theorems 2 and 3** share one proof. Sub-differentials are produced by the Hahn-Banach theorem.
  Subtracting an affine function and rescaling `B_ρ(x₀)` to `B₁` preserves super-solutions, which uses
  a small calculus of weak derivatives with cut-offs. The weak Harnack inequality and Proposition 2
  then give an affine approximation of order `1 + μ`, and hence Hölder continuity of the gradient.

## Layout

- `Challenge.lean`: definitions and statements, for the reader to audit.
- `Solution.lean`: the same statements, proved from the library.
- `GomesPimentel/`: the proofs.
- `comparator.json`, `formalization.yaml`: configuration and metadata for the
  [Palomar registry](https://palomar-registry.org/).

## Checking it

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux only, needs bubblewrap
```

## Authorship and licence

The Lean code and documentation were written by an AI agent (Claude Opus 5.6 in Claude Code) at the
request of E. A. Pimentel. No person has yet reviewed the statements against the paper. The licence is
Apache-2.0.
