module

public import GomesPimentel

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

Each statement is proved by the corresponding theorem of the library `GomesPimentel`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder Gradient

namespace GomesPimentel

/-! ## The statements -/

/-- **Theorem 1.** See `Challenge.lean` for the full account. -/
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
        |u x - (u x₀ + ⟪b, x - x₀⟫)| ≤ C * (σ ρ + k ρ + ψ ρ) :=
  flipping hC₁ hε hC₂

/-- **Proposition 2.** See `Challenge.lean` for the full account. -/
theorem proposition_2_maximum_principle (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E d → ℝ) (σ : ℝ → ℝ) (P : E d → E d),
      ContinuousOn u (ball 0 1) → (∃ M, ∀ x ∈ ball (0 : E d) 1, |u x| ≤ M) → IsModulus σ →
      (∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
        -(‖x - y‖ * σ ‖x - y‖) ≤ u x - u y - ⟪P y, x - y⟫) →
      ∀ x₀ ∈ ball (0 : E d) 1, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball 0 1 → ∀ x ∈ ball x₀ (ρ / 2),
        |u x| ≤ C * ((⨍ y in ball x₀ ρ, |u y| ^ p) ^ (1 / p) + ρ * σ ρ) :=
  maximum_principle d hp

/-- **Theorem 2.** See `Challenge.lean` for the full account. -/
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
            ‖x - y‖ ^ min α (min β θ) :=
  holder_gradient_of_growth hlam hLam hp hpd hdq hWH hΓ

/-- **Theorem 3.** See `Challenge.lean` for the full account. -/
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
          ‖x - y‖ ^ min α (1 - d / p) :=
  holder_gradient_of_supercritical hlam hLam hpd hpq hWH hΓ hF

/-- **Theorem 4.** See `Challenge.lean` for the full account. -/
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
      IsInSuperClass C γ (fun x => |f x| + 1) (ball z R) u :=
  mem_superClass hC₁ hε hC₂

end GomesPimentel
