module

public import GomesPimentel.Defs

@[expose] public section

/-!
# Theorem 1: flipping one-sided control
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GomesPimentel

variable {d : ℕ}

lemma volume_ball_ne_zero (x : E d) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ 0 :=
  (measure_ball_pos volume x hr).ne'

lemma volume_ball_ne_top (x : E d) (r : ℝ) : volume (ball x r) ≠ ∞ :=
  measure_ball_lt_top.ne

/-- Averages over balls are monotone. -/
lemma average_ball_mono {f g : E d → ℝ} {x : E d} {r : ℝ}
    (hf : IntegrableOn f (ball x r)) (hg : IntegrableOn g (ball x r))
    (h : ∀ y ∈ ball x r, f y ≤ g y) : ⨍ y in ball x r, f y ≤ ⨍ y in ball x r, g y := by
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_ball h) (by positivity)

lemma average_ball_nonneg {f : E d → ℝ} {x : E d} {r : ℝ} (h : ∀ y ∈ ball x r, 0 ≤ f y) :
    0 ≤ ⨍ y in ball x r, f y := by
  rw [setAverage_eq]
  exact smul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball h)

lemma average_ball_add_const {f : E d → ℝ} {x : E d} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball x r)) (c : ℝ) :
    ⨍ y in ball x r, (f y + c) = (⨍ y in ball x r, f y) + c := by
  have h0 : volume.real (ball x r) ≠ 0 :=
    (ENNReal.toReal_pos (volume_ball_ne_zero x hr) (volume_ball_ne_top x r)).ne'
  have hc : IntegrableOn (fun _ : E d => c) (ball x r) :=
    integrableOn_const (volume_ball_ne_top x r)
  rw [setAverage_eq, setAverage_eq, integral_add hf hc, setIntegral_const]
  simp only [smul_eq_mul]
  field_simp

/-- A function continuous on a ball `B_ρ` is integrable, with all its positive powers, on `B_{r}`
for `r < ρ`. -/
lemma integrableOn_rpow_of_continuousOn {w : E d → ℝ} {x₀ : E d} {ρ r ε : ℝ} (hε : 0 < ε)
    (hw : ContinuousOn w (ball x₀ ρ)) (hr : r < ρ) :
    IntegrableOn (fun x => |w x| ^ ε) (ball x₀ r) := by
  have h : ContinuousOn (fun x => |w x| ^ ε) (closedBall x₀ r) :=
    ((hw.mono (closedBall_subset_ball hr)).abs).rpow_const fun _ _ => Or.inr hε.le
  exact (h.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall

/-- `(a+b)^{1/ε} ≤ 2^{1/ε} (a^{1/ε} + b^{1/ε})`. -/
lemma add_rpow_le_two {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> simp [h] <;> linarith
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  calc (a + b) ^ s ≤ (2 * max a b) ^ s := Real.rpow_le_rpow (by positivity) h1 hs.le
    _ = 2 ^ s * (max a b) ^ s := Real.mul_rpow (by norm_num) hm
    _ ≤ 2 ^ s * (a ^ s + b ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := Real.rpow_nonneg ha s
        have h2 := Real.rpow_nonneg hb s
        rcases le_total a b with h | h <;> simp [h] <;> linarith

/-- If `w + c ≥ 0`, the `ε`-average of `|w|` is controlled by that of `w + c`. -/
lemma average_abs_le {w : E d → ℝ} {x₀ : E d} {ρ r ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hr0 : 0 < r) (hw : ContinuousOn w (ball x₀ ρ)) (hr : r < ρ)
    (hpos : ∀ x ∈ ball x₀ ρ, 0 ≤ w x + c) :
    (⨍ x in ball x₀ r, |w x| ^ ε) ^ (1 / ε) ≤
      2 ^ (1 / ε) * ((⨍ x in ball x₀ r, (w x + c) ^ ε) ^ (1 / ε) + c) := by
  have hsub : ball x₀ r ⊆ ball x₀ ρ := ball_subset_ball hr.le
  have hi1 := integrableOn_rpow_of_continuousOn hε hw hr
  have hi2 : IntegrableOn (fun x => (w x + c) ^ ε) (ball x₀ r) := by
    refine (integrableOn_rpow_of_continuousOn (w := fun x => w x + c) hε
      (hw.add continuousOn_const) hr).congr_fun
      (fun x hx => ?_) measurableSet_ball
    simp only [abs_of_nonneg (hpos x (hsub hx))]
  have hcε : 0 ≤ c ^ ε := Real.rpow_nonneg hc ε
  have key : ⨍ x in ball x₀ r, |w x| ^ ε ≤ (⨍ x in ball x₀ r, (w x + c) ^ ε) + c ^ ε := by
    rw [← average_ball_add_const hr0 hi2]
    refine average_ball_mono hi1 (hi2.add (integrableOn_const (volume_ball_ne_top x₀ r)))
      fun x hx => ?_
    have h0 := hpos x (hsub hx)
    have h1 := Real.rpow_nonneg h0 ε
    rcases le_total (w x) 0 with h | h
    · have : |w x| ^ ε ≤ c ^ ε :=
        Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_nonpos h]; linarith) hε.le
      linarith
    · have : |w x| ^ ε ≤ (w x + c) ^ ε :=
        Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_nonneg h]; linarith) hε.le
      linarith
  have hA : 0 ≤ ⨍ x in ball x₀ r, (w x + c) ^ ε :=
    average_ball_nonneg fun x hx => Real.rpow_nonneg (hpos x (hsub hx)) ε
  have hB : 0 ≤ ⨍ x in ball x₀ r, |w x| ^ ε :=
    average_ball_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) ε
  have hs : 0 < 1 / ε := by positivity
  refine (Real.rpow_le_rpow hB key hs.le).trans ?_
  refine (add_rpow_le_two hA hcε hs).trans_eq ?_
  rw [← Real.rpow_mul hc, mul_one_div_cancel hε.ne', Real.rpow_one]

/-- The constant produced by the flipping argument. -/
noncomputable def flipConst (C₁ ε C₂ : ℝ) : ℝ := C₂ * (2 ^ (1 / ε) * (C₁ + 1) + 1) + 1

lemma flipConst_pos {C₁ ε C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) : 0 < flipConst C₁ ε C₂ := by
  unfold flipConst; positivity

/-- The flipping argument at a fixed scale `ρ`. -/
lemma flip_at_scale {w : E d → ℝ} {x₀ z : E d} {R ρ C₁ ε c : ℝ} {C₂ k σ : ℝ → ℝ}
    (h₁ : 0 < C₁) (hε : 0 < ε) (h₂ : 0 < C₂ ε) (hρ : 0 < ρ) (hc : 0 ≤ c) (hk : 0 ≤ k ρ)
    (hσ : 0 ≤ σ (ρ / 2)) (hB : ball x₀ ρ ⊆ ball z R) (hw : ContinuousOn w (ball z R))
    (h0 : w x₀ = 0) (hlow : ∀ x ∈ ball x₀ ρ, -c ≤ w x)
    (hWH : SatisfiesWeakHarnack C₁ ε k x₀ ρ fun x => w x + c)
    (hGMP : SatisfiesGMP C₂ σ z R w) :
    ∀ x ∈ ball x₀ (ρ / 4), |w x| ≤ flipConst C₁ ε (C₂ ε) * (σ (ρ / 2) + k ρ + c) := by
  intro x hx
  have hρ2 : ρ / 2 < ρ := by linarith
  have hx0 : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have hwρ := hw.mono hB
  have e1 := hWH x₀ hx0 ρ hρ subset_rfl x₀ (mem_ball_self (by positivity))
  simp only [h0, zero_add] at e1
  have e2 := average_abs_le hε hc (half_pos hρ) hwρ hρ2 fun y hy => by linarith [hlow y hy]
  have e3 := hGMP x₀ (hB hx0) (ρ / 2) (by positivity) ((ball_subset_ball hρ2.le).trans hB) ε hε
    (integrableOn_rpow_of_continuousOn hε hwρ hρ2) x (by convert hx using 2; ring)
  have h2 : (0 : ℝ) < 2 ^ (1 / ε) := by positivity
  set T : ℝ := 2 ^ (1 / ε)
  have e4 : (⨍ x in ball x₀ (ρ / 2), |w x| ^ ε) ^ (1 / ε) ≤ T * (C₁ + 1) * (k ρ + c) := by
    refine e2.trans ?_
    have : T * (C₁ + 1) * (k ρ + c) = T * (C₁ * (c + k ρ) + c) + T * k ρ := by ring
    rw [this]
    have : 0 ≤ T * k ρ := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add_left e1 c) h2.le
    linarith
  have e5 : w x ≤ C₂ ε * (T * (C₁ + 1) * (k ρ + c) + σ (ρ / 2)) :=
    e3.trans (mul_le_mul_of_nonneg_left (by linarith) h₂.le)
  have hlow' := hlow x (ball_subset_ball (by linarith) hx)
  have p1 : 0 ≤ C₂ ε * (T * (C₁ + 1)) * σ (ρ / 2) := by positivity
  have p2 : 0 ≤ C₂ ε * (k ρ + c) := by positivity
  have p3 : 0 ≤ C₂ ε * (T * (C₁ + 1)) * (k ρ + c) := by positivity
  have p4 : 0 ≤ C₂ ε * σ (ρ / 2) := by positivity
  have expand : flipConst C₁ ε (C₂ ε) * (σ (ρ / 2) + k ρ + c) =
      C₂ ε * (T * (C₁ + 1) * (k ρ + c) + σ (ρ / 2)) + C₂ ε * (T * (C₁ + 1)) * σ (ρ / 2)
        + C₂ ε * (k ρ + c) + (σ (ρ / 2) + k ρ + c) := by
    simp only [flipConst, T]; ring
  rw [expand, abs_le]
  constructor <;> nlinarith

/-- **Theorem 1.** -/
theorem flipping {C₁ ε : ℝ} {C₂ : ℝ → ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hC₂ : ∀ p : ℝ, 0 < p → 0 < C₂ p) :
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
  refine ⟨flipConst C₁ ε (C₂ ε), flipConst_pos hC₁ (hC₂ ε hε), ?_⟩
  intro d z R u x₀ b k σ ψ hu hx₀ hk hσ hψ hWH hGMP hlow ρ hρ hρR x hx
  have hB : ball x₀ ρ ⊆ ball z R := ball_subset_ball' (by linarith [dist_nonneg (x := x₀) (y := z)])
  have hw : ContinuousOn (fun x => u x - (u x₀ + ⟪b, x - x₀⟫)) (ball z R) :=
    hu.sub (Continuous.continuousOn (by fun_prop))
  have h := flip_at_scale (c := ψ ρ) hC₁ hε (hC₂ ε hε) hρ (hψ.nonneg _ hρ.le) (hk.nonneg _ hρ.le)
    (hσ.nonneg _ (by positivity)) hB hw (by simp) (hlow ρ hρ hρR)
    (hWH _ (hψ.nonneg _ hρ.le) x₀ ρ hρ hB fun y hy => by linarith [hlow ρ hρ hρR y hy]) hGMP x hx
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (flipConst_pos hC₁ (hC₂ ε hε)).le)
  linarith [hσ.mono (ρ / 2) ρ (by positivity) (by linarith)]

end GomesPimentel
