module

public import Mathlib

@[expose] public section

/-!
# On super-solutions to fully nonlinear equations with measurable ingredients

Statements of the results in the paper of Filipe Gomes and Edgard A. Pimentel with the title above:
Theorem 1, Proposition 2, Theorem 2, Theorem 3 (unlabelled in the paper) and Theorem 4. This file
contains every definition that the statements use.

## What is assumed

Theorems 2 and 3 are **conditional** on the weak Harnack inequality of Koike and Święch
(Proposition 1 of the paper, cited there from *Weak Harnack inequality for fully nonlinear uniformly
elliptic PDE with unbounded ingredients*, J. Math. Soc. Japan 61, 2009). It is not proved here. It
appears as the explicit hypothesis `WeakHarnackLp` in Theorem 2 and `WeakHarnackLd` in Theorem 3.
The other three statements do not depend on any unproved result.

## Conventions

`ℝᵈ` is `EuclideanSpace ℝ (Fin d)`, and a ball `B` of the paper is `ball z R`. Suprema and infima
over balls are expressed by quantifying over the points of the ball. Constants are quantified before
the functions, so that the order of the quantifiers shows what they depend on. `lpNorm g p μ` is the
real number `‖g‖_{L^p(μ)}`, and it is used only for functions that are in `L^p(μ)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder Gradient

noncomputable section

namespace GomesPimentel

/-- The Euclidean space `ℝᵈ`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A *modulus of continuity*: a non-decreasing function `ω : [0,∞) → [0,∞)` with `ω(t) → 0` as
`t → 0⁺`. (Values at negative arguments are irrelevant.) -/
structure IsModulus (ω : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → 0 ≤ ω t
  mono : ∀ s t, 0 ≤ s → s ≤ t → ω s ≤ ω t
  tendsto_zero : Tendsto ω (𝓝[>] 0) (𝓝 0)

/-! ### Pucci operator and `Lᵖ`-viscosity super-solutions -/

/-- The class `𝒜_{λ,Λ}` of symmetric matrices `A` with `λ|ξ|² ≤ Aξ·ξ ≤ Λ|ξ|²` for all `ξ`. -/
def ellipticMatrices (d : ℕ) (lam Lam : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | A.IsSymm ∧ ∀ ξ : Fin d → ℝ,
    lam * (ξ ⬝ᵥ ξ) ≤ A.mulVec ξ ⬝ᵥ ξ ∧ A.mulVec ξ ⬝ᵥ ξ ≤ Lam * (ξ ⬝ᵥ ξ)}

/-- The extremal Pucci operator `ℳ⁻_{λ,Λ}(M) = inf_{A ∈ 𝒜_{λ,Λ}} Tr(AM)`. -/
def pucciInf {d : ℕ} (lam Lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨅ A : ellipticMatrices d lam Lam, ((A : Matrix (Fin d) (Fin d) ℝ) * M).trace

/-- `g` is the weak partial derivative `∂ᵢ f` in the open set `Ω`:
`∫ f ∂ᵢψ = -∫ g ψ` for every test function `ψ ∈ C_c^∞(Ω)`. -/
def IsWeakPartialDeriv {d : ℕ} (Ω : Set (E d)) (i : Fin d) (f g : E d → ℝ) : Prop :=
  ∀ ψ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = -∫ x, g x * ψ x

/-- `h ∈ L^p_loc(Ω)`, together with `h ∈ L¹_loc(Ω)`. The second requirement is automatic when
`p ≥ 1`, and is recorded only so that weak derivatives make sense for every `p > 0`. -/
def MemLpLoc {d : ℕ} (p : ℝ) (Ω : Set (E d)) (h : E d → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K →
    MemLp h (ENNReal.ofReal p) (volume.restrict K) ∧ IntegrableOn h K

/-- `φ ∈ W^{2,p}_loc(Ω)`, with weak gradient `G = Dφ` and weak Hessian `H = D²φ`. As usual for
`p > d/2`, `φ` denotes the continuous representative. -/
structure IsW2pLoc {d : ℕ} (p : ℝ) (Ω : Set (E d)) (φ : E d → ℝ) (G : E d → E d)
    (H : E d → Matrix (Fin d) (Fin d) ℝ) : Prop where
  continuousOn : ContinuousOn φ Ω
  memLp_grad : ∀ i, MemLpLoc p Ω fun x => G x i
  memLp_hess : ∀ i j, MemLpLoc p Ω fun x => H x i j
  weak_grad : ∀ i, IsWeakPartialDeriv Ω i φ fun x => G x i
  weak_hess : ∀ i j, IsWeakPartialDeriv Ω j (fun x => G x i) fun x => H x i j

/-- `u ∈ S̄(λ,Λ,γ,f)` in the open set `Ω`: `u ∈ C(Ω)` is an `Lᵖ`-viscosity super-solution of
`ℳ⁻_{λ,Λ}(D²u) - |γ(x)||Du| = f` in `Ω`. That is, whenever `φ ∈ W^{2,p}_loc(Ω)` and `u - φ` has a
local minimum at `x₀ ∈ Ω`,
`ess liminf_{x → x₀} (ℳ⁻_{λ,Λ}(D²φ(x)) - |γ(x)||Dφ(x)| - f(x)) ≤ 0`.
The essential lower limit is the `liminf` along the filter `𝓝 x₀ ⊓ ae`, taken in `[-∞,∞]`. -/
def IsLpSupersolution {d : ℕ} (lam Lam p : ℝ) (γ f : E d → ℝ) (Ω : Set (E d))
    (u : E d → ℝ) : Prop :=
  ContinuousOn u Ω ∧
  ∀ (φ : E d → ℝ) (G : E d → E d) (H : E d → Matrix (Fin d) (Fin d) ℝ),
    IsW2pLoc p Ω φ G H → ∀ x₀ ∈ Ω, IsLocalMin (fun x => u x - φ x) x₀ →
      liminf (fun x => ((pucciInf lam Lam (H x) - |γ x| * ‖G x‖ - f x : ℝ) : EReal))
        (𝓝 x₀ ⊓ ae volume) ≤ 0

/-! ### The weak Harnack inequality of Koike and Święch (cited, not proved) -/

/-- **Proposition 1, item 2, of the paper** (Koike–Święch 2009), as a proposition about the
parameters `d, λ, Λ, p, q`: non-negative `Lᵖ`-viscosity super-solutions in `B₁`, with
`‖γ‖_{L^q(B₁)} ≤ Γ`, satisfy
`(⨍_{B_{ρ/2}(x₀)} u^ε)^{1/ε} ≤ C (inf_{B_{ρ/2}(x₀)} u + C' ρ^{2-d/p} ‖f‖_{L^p(B_{3ρ/4}(x₀))})`
whenever `B_ρ(x₀) ⊆ B₁`. The infimum is expressed by quantifying over `y ∈ B_{ρ/2}(x₀)`.

The paper has `ε = ε(d,λ,Λ)`; here `ε` may also depend on `p, q, Γ`, so this is a weaker
requirement. In the paper the estimate is available for `p` above the Escauriaza exponent `p₀`,
which enters only through this property. -/
def WeakHarnackLp (d : ℕ) (lam Lam p q : ℝ) : Prop :=
  ∀ Γ : ℝ, 0 ≤ Γ → ∃ ε C C' : ℝ, 0 < ε ∧ 0 < C ∧ 0 < C' ∧ ∀ γ f u : E d → ℝ,
    MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
    lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
    MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
    IsLpSupersolution lam Lam p γ f (ball 0 1) u →
    (∀ x ∈ ball (0 : E d) 1, 0 ≤ u x) →
    ∀ x₀ ∈ ball (0 : E d) 1, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball 0 1 → ∀ y ∈ ball x₀ (ρ / 2),
      (⨍ x in ball x₀ (ρ / 2), u x ^ ε) ^ (1 / ε) ≤
        C * (u y + C' * ρ ^ (2 - d / p) *
          lpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ (3 * ρ / 4))))

/-- **Proposition 1, item 1, of the paper** (Koike–Święch 2009): the counterpart of
`WeakHarnackLp` in the range `q > d`, `q ≥ p ≥ d`, where the right-hand side is
`C (inf_{B_{ρ/2}(x₀)} u + ρ ‖f‖_{L^d(B_{3ρ/4}(x₀))})`. -/
def WeakHarnackLd (d : ℕ) (lam Lam p q : ℝ) : Prop :=
  ∀ Γ : ℝ, 0 ≤ Γ → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ γ f u : E d → ℝ,
    MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
    lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
    MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
    IsLpSupersolution lam Lam p γ f (ball 0 1) u →
    (∀ x ∈ ball (0 : E d) 1, 0 ≤ u x) →
    ∀ x₀ ∈ ball (0 : E d) 1, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball 0 1 → ∀ y ∈ ball x₀ (ρ / 2),
      (⨍ x in ball x₀ (ρ / 2), u x ^ ε) ^ (1 / ε) ≤
        C * (u y + ρ * lpNorm f d (volume.restrict (ball x₀ (3 * ρ / 4))))

/-! ### Semi-convexity and Hölder regularity of the gradient -/

/-- `u` is `ω`-semi-convex in `Ω`:
`u(tx+(1-t)y) ≤ t u(x) + (1-t) u(y) + t(1-t)|x-y| ω(|x-y|)` for `x, y ∈ Ω`, `t ∈ [0,1]`. -/
def IsSemiconvex {d : ℕ} (ω : ℝ → ℝ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
    u (t • x + (1 - t) • y) ≤ t * u x + (1 - t) * u y + t * (1 - t) * ‖x - y‖ * ω ‖x - y‖

/-- `u ∈ C^{1+μ}_loc(Ω)`: `u` is differentiable in `Ω` and its gradient is `μ`-Hölder continuous on
every compact subset of `Ω`. -/
def IsC1HolderLoc {d : ℕ} (μ : ℝ) (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
  ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖ ^ μ

/-- **Assumption 1** (weak Harnack inequality) for a non-negative function `u` in the ball
`B = B_R(z)`, with constants `C, ε` and modulus `k`: for `x₀ ∈ B` and `B_ρ(x₀) ⊆ B`,
`(⨍_{B_{ρ/2}(x₀)} u^ε)^{1/ε} ≤ C (inf_{B_{ρ/2}(x₀)} u + k(ρ))`.
The infimum is expressed by quantifying over `y ∈ B_{ρ/2}(x₀)`. -/
def SatisfiesWeakHarnack {d : ℕ} (C ε : ℝ) (k : ℝ → ℝ) (z : E d) (R : ℝ) (u : E d → ℝ) : Prop :=
  ∀ x₀ ∈ ball z R, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball z R → ∀ y ∈ ball x₀ (ρ / 2),
    (⨍ x in ball x₀ (ρ / 2), u x ^ ε) ^ (1 / ε) ≤ C * (u y + k ρ)

/-- **Assumption 2** (generalised maximum principle) for `u` in the ball `B = B_R(z)`, with
constants `C(p)`, `p > 0`, and modulus `σ`: for `x₀ ∈ B`, `B_ρ(x₀) ⊆ B` and `p > 0`,
`sup_{B_{ρ/2}(x₀)} u ≤ C(p) ((⨍_{B_ρ(x₀)} |u|^p)^{1/p} + σ(ρ))`.
If `|u|^p` is not integrable on `B_ρ(x₀)` the right-hand side is infinite and nothing is required,
hence the integrability premise. -/
def SatisfiesGMP {d : ℕ} (C : ℝ → ℝ) (σ : ℝ → ℝ) (z : E d) (R : ℝ) (u : E d → ℝ) : Prop :=
  ∀ x₀ ∈ ball z R, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball z R → ∀ p : ℝ, 0 < p →
    IntegrableOn (fun x => |u x| ^ p) (ball x₀ ρ) → ∀ x ∈ ball x₀ (ρ / 2),
      u x ≤ C p * ((⨍ x in ball x₀ ρ, |u x| ^ p) ^ (1 / p) + σ ρ)

/-- The paraboloid `P(x) = a + b·(x-x₀) + ½ M(x-x₀)·(x-x₀)`, for which `P(x₀) = a`, `DP(x₀) = b` and
`D²P(x₀) = M` when `M` is symmetric. -/
def paraboloid {d : ℕ} (x₀ : E d) (a : ℝ) (b : E d) (M : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ℝ :=
  a + ⟪b, x - x₀⟫ + 1 / 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - x₀), x - x₀⟫

/-- `u ∈ 𝒮̄(C,γ,f)` in the open set `B`: `u ∈ C(B)` and, whenever a paraboloid `P` touches `u` from
below at `x₀ ∈ B` (that is, `P(x₀) = u(x₀)` and `P ≤ u` near `x₀`),
`‖(D²P(x₀))⁺‖ ≤ C (‖(D²P(x₀))⁻‖ + ‖γ‖_{L^∞(B)} |DP(x₀)| + ‖f‖_{L^∞(B)})`.
Here `M⁺` and `M⁻` are the positive and negative parts of the symmetric matrix `M`, and `‖·‖` is the
norm of a matrix as an operator on Euclidean space. -/
def IsInSuperClass {d : ℕ} (C : ℝ) (γ f : E d → ℝ) (B : Set (E d)) (u : E d → ℝ) : Prop :=
  ContinuousOn u B ∧
  ∀ x₀ ∈ B, ∀ (b : E d) (M : Matrix (Fin d) (Fin d) ℝ), M.IsSymm →
    (∀ᶠ x in 𝓝 x₀, paraboloid x₀ (u x₀) b M x ≤ u x) →
      ‖M⁺‖ ≤ C * (‖M⁻‖ + lpNorm γ ∞ (volume.restrict B) * ‖b‖ + lpNorm f ∞ (volume.restrict B))

/-! ## The statements -/

/-- **Theorem 1.** Let `B = B_R(z)`, `u ∈ C(B)`, `x₀ ∈ B`, and let `ℓ(x) = u(x₀) + b·(x-x₀)` be an
affine function with `ℓ(x₀) = u(x₀)`. Suppose that

* Assumption 1 holds for `u - ℓ + c` in `D`, with `C₁, ε, k` independent of `c` and `D`, for every
  `c ≥ 0` and every ball `D ⊆ B` in which `u - ℓ + c ≥ 0`;
* Assumption 2 holds for `u - ℓ` in `B`, with constants `C₂(p)` and modulus `σ`;
* `inf_{B_ρ(x₀)} (u - ℓ) ≥ -ψ(ρ)` for `0 < ρ < δ/2`, where `δ = R - |x₀ - z|` is the distance from
  `x₀` to `∂B`.

Then `sup_{B_{ρ/4}(x₀)} |u - ℓ| ≤ C (σ(ρ) + k(ρ) + ψ(ρ))` for `0 < ρ < δ/2`. The constant `C` depends
only on `C₁`, `ε` and `C₂`. The doubling property of `σ` required in the paper is not needed. -/
theorem theorem_1_flipping {C₁ ε : ℝ} {C₂ : ℝ → ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε)
    (hC₂ : ∀ p : ℝ, 0 < p → 0 < C₂ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (z : E d) (R : ℝ) (u : E d → ℝ) (x₀ b : E d) (k σ ψ : ℝ → ℝ),
      ContinuousOn u (ball z R) → x₀ ∈ ball z R →
      IsModulus k → IsModulus σ → IsModulus ψ →
      (∀ c : ℝ, 0 ≤ c → ∀ (z' : E d) (R' : ℝ), 0 < R' → ball z' R' ⊆ ball z R →
        (∀ x ∈ ball z' R', 0 ≤ u x - (u x₀ + ⟪b, x - x₀⟫) + c) →
        SatisfiesWeakHarnack C₁ ε k z' R' fun x => u x - (u x₀ + ⟪b, x - x₀⟫) + c) →
      SatisfiesGMP C₂ σ z R (fun x => u x - (u x₀ + ⟪b, x - x₀⟫)) →
      (∀ ρ, 0 < ρ → ρ < (R - dist x₀ z) / 2 → ∀ x ∈ ball x₀ ρ,
        -ψ ρ ≤ u x - (u x₀ + ⟪b, x - x₀⟫)) →
      ∀ ρ, 0 < ρ → ρ < (R - dist x₀ z) / 2 → ∀ x ∈ ball x₀ (ρ / 4),
        |u x - (u x₀ + ⟪b, x - x₀⟫)| ≤ C * (σ ρ + k ρ + ψ ρ) := by
  sorry

/-- **Proposition 2** (maximum principle for one-sided regular functions). Let
`u ∈ C(B₁) ∩ L^∞(B₁)` and let `σ` be a modulus of continuity such that, for some `P_y ∈ ℝᵈ`,
`u(x) - u(y) - P_y·(x-y) ≥ -|x-y| σ(|x-y|)` for all `x, y ∈ B₁`. Then, for `B_ρ(x₀) ⊆ B₁` and `p > 0`,
`sup_{B_{ρ/2}(x₀)} |u| ≤ C ((⨍_{B_ρ(x₀)} |u|^p)^{1/p} + ρ σ(ρ))`.
The constant `C` depends only on `d` and `p`. The doubling property of `σ` required in the paper is
not needed, and `C` does not depend on a doubling constant. -/
theorem proposition_2_maximum_principle (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E d → ℝ) (σ : ℝ → ℝ) (P : E d → E d),
      ContinuousOn u (ball 0 1) → (∃ M, ∀ x ∈ ball (0 : E d) 1, |u x| ≤ M) → IsModulus σ →
      (∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
        -(‖x - y‖ * σ ‖x - y‖) ≤ u x - u y - ⟪P y, x - y⟫) →
      ∀ x₀ ∈ ball (0 : E d) 1, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball 0 1 → ∀ x ∈ ball x₀ (ρ / 2),
        |u x| ≤ C * ((⨍ y in ball x₀ ρ, |u y| ^ p) ^ (1 / p) + ρ * σ ρ) := by
  sorry

/-- **Theorem 2**, conditional on the weak Harnack inequality `WeakHarnackLp` of Koike and Święch.
Let `d/2 < p < d < q`, `γ ∈ L^q(B₁)`, `f ∈ L^p(B₁)` and `u ∈ S̄(λ,Λ,γ,f)` in `B₁`. Suppose that `u` is
`ω`-semi-convex in `B₁` with `ω(t) = C_α t^α`, `0 < α ≤ 1`, and that, for `0 < β, θ < 1`,
`(⨍_{B_ρ(x₀)} |f|^p)^{1/p} ≤ C_f ρ^{β-1}` and `(⨍_{B_ρ(x₀)} |γ|^q)^{1/q} ≤ C_γ ρ^{θ-1}`
for `x₀ ∈ B_{1/2}` and `0 < ρ < 1/2`. Then `u ∈ C^{1+μ}_loc(B_{1/2})` with `μ = min(α, β, θ)`, and
`[Du]_{C^μ(B_{1/64})} ≤ C (C_α + C_α C_γ + C_f + C_γ (‖u‖_{L^∞(B_{3/4})} + 1))`.
The constant `C` depends only on `d, λ, Λ, p, q` and an upper bound `Γ` for `‖γ‖_{L^q(B₁)}`.

In the paper `p` is above the Escauriaza exponent `p₀ ≥ d/2`. That requirement serves only to make the
weak Harnack inequality available, so here it is replaced by the hypothesis `hWH`. -/
theorem theorem_2_gradient_holder {d : ℕ} {lam Lam p q : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp : (d : ℝ) / 2 < p) (hpd : p < d) (hdq : d < q) (hWH : WeakHarnackLp d lam Lam p q)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u γ f : E d → ℝ) (Cα Cf Cγ α β θ : ℝ),
      0 ≤ Cα → α ∈ Ioc (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 → θ ∈ Ioo (0 : ℝ) 1 →
      MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
      lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      IsLpSupersolution lam Lam p γ f (ball 0 1) u →
      IsSemiconvex (fun t => Cα * t ^ α) (ball 0 1) u →
      (∀ x₀ ∈ ball (0 : E d) (1 / 2), ∀ ρ ∈ Ioo (0 : ℝ) (1 / 2),
        (⨍ x in ball x₀ ρ, |f x| ^ p) ^ (1 / p) ≤ Cf * ρ ^ (β - 1) ∧
        (⨍ x in ball x₀ ρ, |γ x| ^ q) ^ (1 / q) ≤ Cγ * ρ ^ (θ - 1)) →
      IsC1HolderLoc (min α (min β θ)) (ball 0 (1 / 2)) u ∧
      ∀ x ∈ ball (0 : E d) (1 / 64), ∀ y ∈ ball (0 : E d) (1 / 64),
        ‖∇ u x - ∇ u y‖ ≤ C * (Cα + Cα * Cγ + Cf +
          Cγ * (lpNorm u ∞ (volume.restrict (ball 0 (3 / 4))) + 1)) *
            ‖x - y‖ ^ min α (min β θ) := by
  sorry

/-- **Theorem 3** (unlabelled in the paper), conditional on the weak Harnack inequality
`WeakHarnackLd` of Koike and Święch. Let `d < p ≤ q`, `γ ∈ L^q(B₁)`, `f ∈ L^p(B₁)` and
`u ∈ S̄(λ,Λ,γ,f)` in `B₁`, and suppose that `u` is `ω`-semi-convex in `B₁` with `ω(t) = C_α t^α`,
`0 < α ≤ 1`. Then `u ∈ C^{1+μ}_loc(B_{1/2})` with `μ = min(α, 1 - d/p)`, and
`[Du]_{C^μ(B_{1/64})} ≤ C (C_α + ‖u‖_{L^∞(B_{3/4})} + 1)`.
The constant `C` depends only on `d, λ, Λ, p, q` and upper bounds `Γ, F` for `‖γ‖_{L^q(B₁)}` and
`‖f‖_{L^p(B₁)}`. The paper has `‖u‖_{L^∞(B₁)}` on the right-hand side, which is at least as large, and
does not say what `C` depends on. -/
theorem theorem_3_gradient_holder {d : ℕ} {lam Lam p q : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hpd : (d : ℝ) < p) (hpq : p ≤ q) (hWH : WeakHarnackLd d lam Lam p q)
    {Γ F : ℝ} (hΓ : 0 ≤ Γ) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u γ f : E d → ℝ) (Cα α : ℝ), 0 ≤ Cα → α ∈ Ioc (0 : ℝ) 1 →
      MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
      lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      lpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ F →
      IsLpSupersolution lam Lam p γ f (ball 0 1) u →
      IsSemiconvex (fun t => Cα * t ^ α) (ball 0 1) u →
      IsC1HolderLoc (min α (1 - d / p)) (ball 0 (1 / 2)) u ∧
      ∀ x ∈ ball (0 : E d) (1 / 64), ∀ y ∈ ball (0 : E d) (1 / 64),
        ‖∇ u x - ∇ u y‖ ≤ C * (Cα + lpNorm u ∞ (volume.restrict (ball 0 (3 / 4))) + 1) *
          ‖x - y‖ ^ min α (1 - d / p) := by
  sorry

/-- **Theorem 4.** Let `B = B_R(z)`, `u ∈ C(B)` and `γ, f ∈ L^∞(B) ∩ C(B)`. Suppose that

* for every affine `ℓ(x) = a + b·x`, every `c ≥ 0` and every ball `D ⊆ B` in which `u - ℓ + c ≥ 0`,
  Assumption 1 holds for `u - ℓ + c` in `D` with `k(ρ) = (‖γ‖_{L^∞(B)} |Dℓ| + ‖f‖_{L^∞(B)}) ρ²` and
  constants `C₁, ε` independent of `c, D, ℓ`;
* for every affine `ℓ`, Assumption 2 holds for `u - ℓ` in `B` with `σ(ρ) = ρ²` and constants `C₂(p)`
  independent of `ℓ`.

Then `u ∈ 𝒮̄(C, γ, |f| + 1)` in `B`, with `C` depending only on `C₁`, `ε` and `C₂`. -/
theorem theorem_4_solution_class {C₁ ε : ℝ} {C₂ : ℝ → ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε)
    (hC₂ : ∀ p : ℝ, 0 < p → 0 < C₂ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (z : E d) (R : ℝ) (u γ f : E d → ℝ),
      ContinuousOn u (ball z R) →
      ContinuousOn γ (ball z R) → MemLp γ ∞ (volume.restrict (ball z R)) →
      ContinuousOn f (ball z R) → MemLp f ∞ (volume.restrict (ball z R)) →
      (∀ (a : ℝ) (b : E d), ∀ c : ℝ, 0 ≤ c → ∀ (z' : E d) (R' : ℝ), 0 < R' → ball z' R' ⊆ ball z R →
        (∀ x ∈ ball z' R', 0 ≤ u x - (a + ⟪b, x⟫) + c) →
        SatisfiesWeakHarnack C₁ ε
          (fun ρ => (lpNorm γ ∞ (volume.restrict (ball z R)) * ‖b‖ +
            lpNorm f ∞ (volume.restrict (ball z R))) * ρ ^ 2)
          z' R' fun x => u x - (a + ⟪b, x⟫) + c) →
      (∀ (a : ℝ) (b : E d), SatisfiesGMP C₂ (fun ρ => ρ ^ 2) z R fun x => u x - (a + ⟪b, x⟫)) →
      IsInSuperClass C γ (fun x => |f x| + 1) (ball z R) u := by
  sorry

end GomesPimentel
