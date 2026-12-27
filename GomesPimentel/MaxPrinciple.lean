module

public import GomesPimentel.Flipping

@[expose] public section

/-!
# Proposition 2: the maximum principle for one-sided regular functions

The proof differs from the one in the paper: no regularisation is needed. The one-sided
modulus at a midpoint `m` gives `2u(m) ≤ u(m+h) + u(m-h) + 2|h|σ(|h|)`. Averaging this in `h` gives
the upper bound, and averaging it in `m` with one endpoint fixed gives the lower bound.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GomesPimentel

variable {d : ℕ}

/-- The measure of a ball scales like `r^d`. -/
lemma volume_real_ball (x : E d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : E d) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]

lemma volume_real_ball_pos (x : E d) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (volume_ball_ne_zero x hr) (volume_ball_ne_top x r)

/-- Reflection through `m` preserves integrals over balls centred so that the ball maps to a
ball. -/
lemma setIntegral_reflect (g : E d → ℝ) (a c : E d) (r : ℝ) :
    ∫ y in ball c r, g (a - y) = ∫ y in ball (a - c) r, g y := by
  have hmp : MeasurePreserving (fun y : E d => a - y) volume volume :=
    Measure.measurePreserving_sub_left volume a
  have hemb : MeasurableEmbedding (fun y : E d => a - y) :=
    (Homeomorph.subLeft a).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb g]
  congr 2
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm]
  rw [show a - y - (a - c) = -(y - c) by abel, norm_neg]

lemma setIntegral_two_smul_sub (g : E d → ℝ) (x : E d) (r : ℝ) :
    ∫ m in ball x r, g ((2 : ℝ) • m - x) = (2 ^ d)⁻¹ * ∫ y in ball x (2 * r), g y := by
  have h1 : ∫ m in ball x r, g ((2 : ℝ) • m - x) = ∫ h in ball (0 : E d) r, g (x + (2 : ℝ) • h) := by
    have hmp : MeasurePreserving (fun h : E d => x + h) volume volume :=
      measurePreserving_add_left volume x
    have hemb : MeasurableEmbedding (fun h : E d => x + h) :=
      (Homeomorph.addLeft x).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb]
    have : (fun h : E d => x + h) ⁻¹' ball x r = ball 0 r := by
      ext h; simp [mem_ball, dist_eq_norm]
    rw [this]
    congr 1; ext h; congr 1; rw [smul_add, two_smul ℝ x]; abel
  have h2 : ∫ y in ball x (2 * r), g y = ∫ h in ball (0 : E d) (2 * r), g (x + h) := by
    have hmp : MeasurePreserving (fun h : E d => x + h) volume volume :=
      measurePreserving_add_left volume x
    have hemb : MeasurableEmbedding (fun h : E d => x + h) :=
      (Homeomorph.addLeft x).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb]
    have : (fun h : E d => x + h) ⁻¹' ball x (2 * r) = ball 0 (2 * r) := by
      ext h; simp [mem_ball, dist_eq_norm]
    rw [this]
  rw [h1, h2, Measure.setIntegral_comp_smul_of_pos volume (fun h => g (x + h)) _ two_pos,
    smul_ball two_ne_zero, smul_zero, finrank_euclideanSpace_fin]
  simp

/-- The midpoint form of the one-sided modulus of continuity. -/
lemma midpoint_le {u : E d → ℝ} {σ : ℝ → ℝ} {S : Set (E d)} {P : E d → E d}
    (h : ∀ x ∈ S, ∀ y ∈ S, -(‖x - y‖ * σ ‖x - y‖) ≤ u x - u y - ⟪P y, x - y⟫)
    {m a b : E d} (hm : m ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hab : a - m = -(b - m)) :
    2 * u m ≤ u a + u b + 2 * (‖a - m‖ * σ ‖a - m‖) := by
  have h1 := h a ha m hm
  have h2 := h b hb m hm
  have : ‖b - m‖ = ‖a - m‖ := by rw [hab, norm_neg]
  rw [this] at h2
  have h3 : ⟪P m, a - m⟫ = -⟪P m, b - m⟫ := by rw [hab, inner_neg_right]
  rw [h3] at h1
  linarith

/-- The `L¹` estimate at the centre of a ball: `|u(x)| ≤ (2^{d+2}) ⨍_{B_r(x)} |u| + 2 r σ(r)`,
written with integrals. -/
lemma abs_le_integral {u : E d → ℝ} {σ : ℝ → ℝ} (hσ : IsModulus σ) {x : E d} {r : ℝ}
    (hr : 0 < r) (hint : IntegrableOn u (ball x r))
    (hmid : ∀ m ∈ ball x r, ∀ a ∈ ball x r, ∀ b ∈ ball x r, a - m = -(b - m) →
      2 * u m ≤ u a + u b + 2 * (‖a - m‖ * σ ‖a - m‖)) :
    |u x| ≤ 2 ^ (d + 2) * (⨍ y in ball x r, |u y|) + 2 * (r * σ r) := by
  have hV := volume_real_ball_pos x hr
  have hσr := hσ.nonneg r hr.le
  have hmod : ∀ s, 0 ≤ s → s ≤ r → s * σ s ≤ r * σ r := fun s h0 h1 =>
    mul_le_mul h1 (hσ.mono s r h0 h1) (hσ.nonneg s h0) hr.le
  set I : ℝ := ∫ y in ball x r, |u y| with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have hxr : x ∈ ball x r := mem_ball_self hr
  -- upper bound
  have upper : u x * volume.real (ball x r) ≤ I + r * σ r * volume.real (ball x r) := by
    have hrefl : ∫ y in ball x r, |u ((2 : ℝ) • x - y)| = I := by
      have := setIntegral_reflect (fun y => |u y|) ((2 : ℝ) • x) x r
      rwa [show (2 : ℝ) • x - x = x by rw [two_smul]; abel] at this
    have hi' : IntegrableOn (fun y => |u ((2 : ℝ) • x - y)|) (ball x r) := by
      have hmp : MeasurePreserving (fun y : E d => (2 : ℝ) • x - y) volume volume :=
        Measure.measurePreserving_sub_left volume _
      have hemb : MeasurableEmbedding (fun y : E d => (2 : ℝ) • x - y) :=
        (Homeomorph.subLeft _).measurableEmbedding
      have hpre : (fun y : E d => (2 : ℝ) • x - y) ⁻¹' ball x r = ball x r := by
        ext y
        simp only [mem_preimage, mem_ball, dist_eq_norm]
        rw [show (2 : ℝ) • x - y - x = -(y - x) by rw [two_smul]; abel, norm_neg]
      have := (hmp.integrableOn_comp_preimage hemb (f := fun y => |u y|) (s := ball x r)).2 hint.abs
      rwa [hpre] at this
    have hc : IntegrableOn (fun _ : E d => 2 * (r * σ r)) (ball x r) :=
      integrableOn_const (volume_ball_ne_top x r)
    have hc' : IntegrableOn (fun _ : E d => 2 * u x) (ball x r) :=
      integrableOn_const (volume_ball_ne_top x r)
    have := setIntegral_mono_on
      (g := fun y => |u y| + |u ((2 : ℝ) • x - y)| + 2 * (r * σ r)) hc' ((hint.abs.add hi').add hc) measurableSet_ball fun y hy => by
      have hy' : (2 : ℝ) • x - y ∈ ball x r := by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        rwa [show (2 : ℝ) • x - y - x = -(y - x) by rw [two_smul]; abel, norm_neg]
      have h1 := hmid x hxr y hy _ hy' (by rw [two_smul]; abel)
      have h2 := hmod ‖y - x‖ (norm_nonneg _) (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)
      linarith [le_abs_self (u y), le_abs_self (u ((2 : ℝ) • x - y))]
    rw [integral_add (f := fun y => |u y| + |u ((2 : ℝ) • x - y)|) (hint.abs.add hi') hc] at this
    rw [integral_add hint.abs hi', hrefl, setIntegral_const,
      setIntegral_const] at this
    simp only [smul_eq_mul] at this
    linarith
  -- lower bound
  have lower : -(u x) * volume.real (ball x (r / 2)) ≤
      3 * I + 2 * (r * σ r) * volume.real (ball x (r / 2)) := by
    have hs : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
    have hrefl := setIntegral_two_smul_sub (fun y => |u y|) x (r / 2)
    rw [mul_div_cancel₀ r two_ne_zero] at hrefl
    have hi' : IntegrableOn (fun m => |u ((2 : ℝ) • m - x)|) (ball x (r / 2)) := by
      have hm2 : IntegrableOn (fun h : E d => |u (x + h)|) (ball 0 r) := by
        have hmp : MeasurePreserving (fun h : E d => x + h) volume volume :=
          measurePreserving_add_left volume x
        have hemb : MeasurableEmbedding (fun h : E d => x + h) :=
          (Homeomorph.addLeft x).measurableEmbedding
        have hpre : (fun h : E d => x + h) ⁻¹' ball x r = ball 0 r := by
          ext h; simp [mem_ball, dist_eq_norm]
        have := (hmp.integrableOn_comp_preimage hemb (f := fun y => |u y|)
          (s := ball x r)).2 hint.abs
        rwa [hpre] at this
      have h3 : IntegrableOn (fun h : E d => |u (x + (2 : ℝ) • h)|) (ball 0 (r / 2)) := by
        rw [← integrable_indicator_iff measurableSet_ball] at hm2 ⊢
        have := (hm2.comp_smul (two_ne_zero (α := ℝ)))
        refine this.congr (Eventually.of_forall fun h => ?_)
        simp only [indicator, mem_ball, dist_zero_right, norm_smul, Real.norm_ofNat]
        congr 1
        exact propext ⟨fun h => by linarith, fun h => by linarith⟩
      have hmp : MeasurePreserving (fun m : E d => -x + m) volume volume :=
        measurePreserving_add_left volume (-x)
      have hemb : MeasurableEmbedding (fun m : E d => -x + m) :=
        (Homeomorph.addLeft (-x)).measurableEmbedding
      have hpre : (fun m : E d => -x + m) ⁻¹' ball 0 (r / 2) = ball x (r / 2) := by
        ext h; simp [mem_ball, dist_eq_norm, neg_add_eq_sub]
      have h4 := (hmp.integrableOn_comp_preimage hemb (s := ball 0 (r / 2))).2 h3
      rw [hpre] at h4
      refine h4.congr (Eventually.of_forall fun m => ?_)
      simp only [Function.comp]
      congr 2
      rw [smul_add, smul_neg, two_smul ℝ x]; abel
    have hc : IntegrableOn (fun _ : E d => 2 * (r * σ r)) (ball x (r / 2)) :=
      integrableOn_const (volume_ball_ne_top x _)
    have hc' : IntegrableOn (fun _ : E d => -(u x)) (ball x (r / 2)) :=
      integrableOn_const (volume_ball_ne_top x _)
    have hu2 : IntegrableOn (fun m => 2 * |u m|) (ball x (r / 2)) :=
      ((IntegrableOn.mono_set hint hs).abs).const_mul 2
    have := setIntegral_mono_on
      (g := fun m => 2 * |u m| + |u ((2 : ℝ) • m - x)| + 2 * (r * σ r)) hc' ((hu2.add hi').add hc) measurableSet_ball fun m hm => by
      have hm' : (2 : ℝ) • m - x ∈ ball x r := by
        rw [mem_ball, dist_eq_norm] at hm ⊢
        rw [show (2 : ℝ) • m - x - x = (2 : ℝ) • (m - x) by rw [smul_sub, two_smul ℝ x]; abel,
          norm_smul, Real.norm_ofNat]
        linarith
      have h1 := hmid m (hs hm) x hxr _ hm' (by rw [two_smul]; abel)
      have h2 := hmod ‖x - m‖ (norm_nonneg _) (by
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hm; linarith)
      linarith [neg_abs_le (u m), le_abs_self (u ((2 : ℝ) • m - x))]
    rw [integral_add (f := fun m => 2 * |u m| + |u ((2 : ℝ) • m - x)|) (hu2.add hi') hc] at this
    rw [integral_add hu2 hi', hrefl, setIntegral_const, setIntegral_const] at this
    simp only [smul_eq_mul] at this
    have h5 : ∫ m in ball x (r / 2), 2 * |u m| ≤ 2 * I := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact setIntegral_mono_set hint.abs (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hs)
    have h6 : ((2 : ℝ) ^ d)⁻¹ * I ≤ I :=
      mul_le_of_le_one_left hI0 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    linarith
  have hVh : volume.real (ball x (r / 2)) = (2 ^ d)⁻¹ * volume.real (ball x r) := by
    rw [volume_real_ball x (half_pos hr), volume_real_ball x hr, div_pow]; ring
  have hav : ⨍ y in ball x r, |u y| = (volume.real (ball x r))⁻¹ * I := by
    rw [setAverage_eq, smul_eq_mul]
  set V := volume.real (ball x r)
  have hIV : I = (⨍ y in ball x r, |u y|) * V := by rw [hav]; field_simp
  have hA0 : 0 ≤ ⨍ y in ball x r, |u y| := average_ball_nonneg fun _ _ => abs_nonneg _
  rw [hIV] at upper lower
  rw [hVh] at lower
  set A := ⨍ y in ball x r, |u y|
  have u1 : u x ≤ A + r * σ r := by
    refine le_of_mul_le_mul_right ?_ hV
    linarith
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have l1 : -(u x) ≤ 3 * 2 ^ d * A + 2 * (r * σ r) := by
    have h2V : 0 < (2 ^ d)⁻¹ * V := by positivity
    refine le_of_mul_le_mul_right (lower.trans_eq ?_) h2V
    field_simp
  have h1d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hrσ : 0 ≤ r * σ r := by positivity
  have hpow : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by ring
  rw [hpow, abs_le]
  constructor <;> nlinarith [mul_nonneg h2d.le hA0]

/-- Comparison of averages over a ball contained in another one. -/
lemma average_ball_le {g : E d → ℝ} {x x₀ : E d} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hs : ball x r ⊆ ball x₀ ρ) (hg : IntegrableOn g (ball x₀ ρ)) (h0 : ∀ y, 0 ≤ g y) :
    ⨍ y in ball x r, g y ≤ (ρ / r) ^ d * ⨍ y in ball x₀ ρ, g y := by
  have hV := volume_real_ball_pos (0 : E d) one_pos
  rw [setAverage_eq, setAverage_eq, volume_real_ball x hr, volume_real_ball x₀ hρ, smul_eq_mul,
    smul_eq_mul]
  have h1 : ∫ y in ball x r, g y ≤ ∫ y in ball x₀ ρ, g y :=
    setIntegral_mono_set hg (ae_of_all _ h0) (ae_of_all _ hs)
  have h2 : (ρ / r) ^ d * ((ρ ^ d * volume.real (ball (0 : E d) 1))⁻¹ * ∫ y in ball x₀ ρ, g y) =
      (r ^ d * volume.real (ball (0 : E d) 1))⁻¹ * ∫ y in ball x₀ ρ, g y := by
    rw [div_pow]; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The `L¹` average is bounded by the `L^p` average, `p ≥ 1`. -/
lemma average_le_rpow {u : E d → ℝ} {x₀ : E d} {ρ p : ℝ} (hρ : 0 < ρ) (hp : 1 ≤ p)
    (h1 : IntegrableOn (fun y => |u y|) (ball x₀ ρ))
    (h2 : IntegrableOn (fun y => |u y| ^ p) (ball x₀ ρ)) :
    ⨍ y in ball x₀ ρ, |u y| ≤ (⨍ y in ball x₀ ρ, |u y| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hA : 0 ≤ ⨍ y in ball x₀ ρ, |u y| := average_ball_nonneg fun _ _ => abs_nonneg _
  have := (convexOn_rpow hp).map_set_average_le (μ := volume) (t := ball x₀ ρ) (f := fun y => |u y|)
    (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici (volume_ball_ne_zero x₀ hρ)
    (volume_ball_ne_top x₀ ρ) (ae_of_all _ fun y => abs_nonneg (u y)) h1 h2
  calc ⨍ y in ball x₀ ρ, |u y| = ((⨍ y in ball x₀ ρ, |u y|) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hA, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hA p) this (by positivity)

/-- The constant of Proposition 2. -/
noncomputable def maxConst (d : ℕ) (p : ℝ) : ℝ :=
  2 ^ (d + 2) * 2 ^ d + 1 +
    2 ^ (d / p) * ((2 * (2 ^ (d + 2) * 2 ^ (d / p))) ^ (1 / p) + 4)

lemma maxConst_pos (d : ℕ) (p : ℝ) : 0 < maxConst d p := by unfold maxConst; positivity

lemma integrableOn_ball_of_bounded {g : E d → ℝ} {x : E d} {r M : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (ball x r)))
    (h : ∀ᵐ y ∂volume.restrict (ball x r), ‖g y‖ ≤ M) : IntegrableOn g (ball x r) := by
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top x r)
  exact Integrable.of_bound hg M h

/-- Proposition 2 in a single ball, from the midpoint inequality. -/
lemma abs_le_of_midpoint {u : E d → ℝ} {σ : ℝ → ℝ} (hσ : IsModulus σ) {x₀ : E d} {ρ p M : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hu : ContinuousOn u (ball x₀ ρ)) (hM : ∀ x ∈ ball x₀ ρ, |u x| ≤ M)
    (hmid : ∀ m ∈ ball x₀ ρ, ∀ a ∈ ball x₀ ρ, ∀ b ∈ ball x₀ ρ, a - m = -(b - m) →
      2 * u m ≤ u a + u b + 2 * (‖a - m‖ * σ ‖a - m‖)) :
    ∀ x ∈ ball x₀ (ρ / 2),
      |u x| ≤ maxConst d p * ((⨍ y in ball x₀ ρ, |u y| ^ p) ^ (1 / p) + ρ * σ ρ) := by
  have hbdd : ∀ s : ℝ, 0 < s → IntegrableOn (fun y => |u y| ^ s) (ball x₀ ρ) := fun s hs => by
    refine integrableOn_ball_of_bounded (M := M ^ s)
      ((hu.abs.rpow_const fun _ _ => Or.inr hs.le).aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hM y hy) hs.le
  have hint : IntegrableOn u (ball x₀ ρ) :=
    integrableOn_ball_of_bounded (M := M)
      (hu.aestronglyMeasurable measurableSet_ball)
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using hM y hy)
  set A : ℝ := ⨍ y in ball x₀ ρ, |u y| ^ p with hAdef
  have hA : 0 ≤ A := average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hσρ := hσ.nonneg ρ hρ.le
  have hs0 : 0 ≤ ρ * σ ρ := by positivity
  -- the `L¹` bound in small balls
  have hL1 : ∀ x r, 0 < r → r ≤ ρ / 2 → ball x r ⊆ ball x₀ ρ →
      |u x| ≤ 2 ^ (d + 2) * (⨍ y in ball x r, |u y|) + ρ * σ ρ := fun x r hr hrρ hs => by
    refine (abs_le_integral hσ hr (hint.mono_set hs) fun m hm a ha b hb =>
      hmid m (hs hm) a (hs ha) b (hs hb)).trans ?_
    have : 2 * (r * σ r) ≤ ρ * σ ρ := by
      have h1 := hσ.mono r ρ hr.le (by linarith)
      have h2 := hσ.nonneg r hr.le
      nlinarith
    linarith
  have hAp : 0 ≤ A ^ (1 / p) := by positivity
  rcases le_or_gt 1 p with hp1 | hp1
  · intro x hx
    have hs : ball x (ρ / 2) ⊆ ball x₀ ρ := ball_subset_ball' (by
      rw [mem_ball] at hx; linarith)
    have h1 := hL1 x (ρ / 2) (half_pos hρ) le_rfl hs
    have h2 := average_ball_le (half_pos hρ) hρ hs hint.abs fun _ => abs_nonneg _
    rw [show ρ / (ρ / 2) = 2 by field_simp] at h2
    have h3 := average_le_rpow hρ hp1 hint.abs (hbdd p hp)
    have h4 : |u x| ≤ 2 ^ (d + 2) * (2 ^ d * A ^ (1 / p)) + ρ * σ ρ := by
      refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)) _)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    refine h4.trans ?_
    set Q : ℝ := 2 ^ (d / p) * ((2 * (2 ^ (d + 2) * 2 ^ (d / p))) ^ (1 / p) + 4)
    have hQ : 0 ≤ Q := by positivity
    have : maxConst d p * (A ^ (1 / p) + ρ * σ ρ) =
      2 ^ (d + 2) * (2 ^ d * A ^ (1 / p)) + ρ * σ ρ +
        (A ^ (1 / p) + 2 ^ (d + 2) * 2 ^ d * (ρ * σ ρ) + Q * (A ^ (1 / p) + ρ * σ ρ)) := by
      simp only [maxConst, Q]; ring
    rw [this]
    have : 0 ≤ A ^ (1 / p) + 2 ^ (d + 2) * 2 ^ d * (ρ * σ ρ) + Q * (A ^ (1 / p) + ρ * σ ρ) := by
      positivity
    linarith
  · -- weighted supremum
    set g : E d → ℝ := fun x => 1 - dist x x₀ / ρ with hg
    have hg0 : ∀ x ∈ ball x₀ ρ, 0 < g x := fun x hx => by
      rw [mem_ball] at hx
      have : dist x x₀ / ρ < 1 := (div_lt_one hρ).2 hx
      simp only [hg]; linarith
    have hg1 : ∀ x, g x ≤ 1 := fun x => by
      have : 0 ≤ dist x x₀ / ρ := by positivity
      simp only [hg]; linarith
    set e : ℝ := d / p with he
    have he0 : 0 ≤ e := by positivity
    set F : ball x₀ ρ → ℝ := fun x => g x ^ e * |u x| with hF
    have : Nonempty (ball x₀ ρ) := ⟨⟨x₀, mem_ball_self hρ⟩⟩
    have hFb : BddAbove (range F) := ⟨M, by
      rintro _ ⟨x, rfl⟩
      calc g x ^ e * |u x| ≤ 1 * |u x| := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one (hg0 x x.2).le (hg1 x) he0) (abs_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hM x x.2⟩
    set N : ℝ := ⨆ x, F x with hN
    have hFN : ∀ x (hx : x ∈ ball x₀ ρ), g x ^ e * |u x| ≤ N := fun x hx =>
      le_ciSup hFb ⟨x, hx⟩
    have hN0 : 0 ≤ N := le_trans
      (mul_nonneg (Real.rpow_nonneg (hg0 x₀ (mem_ball_self hρ)).le _) (abs_nonneg _))
      (hFN x₀ (mem_ball_self hρ))
    set K : ℝ := 2 ^ (d + 2) * 2 ^ e with hK
    have hK0 : 0 < K := by positivity
    have step : ∀ x ∈ ball x₀ ρ, g x ^ e * |u x| ≤ K * (N ^ (1 - p) * A) + ρ * σ ρ := by
      intro x hx
      have hgx := hg0 x hx
      set h : ℝ := g x / 2 with hh
      have hh0 : 0 < h := by positivity
      set r : ℝ := ρ * h with hr
      have hr0 : 0 < r := by positivity
      have hdist : dist x x₀ = ρ * (1 - g x) := by simp only [hg]; field_simp; ring
      have hs : ball x r ⊆ ball x₀ ρ := ball_subset_ball' (by
        rw [hdist, hr, hh]; nlinarith)
      have hrρ : r ≤ ρ / 2 := by rw [hr, hh]; nlinarith [hg1 x]
      have hy : ∀ y ∈ ball x r, |u y| ≤ (N ^ (1 - p) * h ^ (-(e * (1 - p)))) * |u y| ^ p := by
        intro y hy
        have hgy : h ≤ g y := by
          rw [mem_ball] at hy
          have h1 : dist y x₀ ≤ r + ρ * (1 - g x) := by
            linarith [dist_triangle y x x₀]
          have h2 : dist y x₀ / ρ ≤ h + (1 - g x) := by
            rw [div_le_iff₀ hρ]; rw [hr] at h1; linarith
          simp only [hg] at h2 ⊢
          simp only [hh, hg] at h2 ⊢
          linarith
        have h1 : h ^ e * |u y| ≤ N := (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hh0.le hgy he0) (abs_nonneg _)).trans (hFN y (hs hy))
        have h2 : |u y| ≤ N * h ^ (-e) := by
          rw [Real.rpow_neg hh0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith
        have h3 : |u y| ^ (1 - p) ≤ N ^ (1 - p) * h ^ (-(e * (1 - p))) := by
          refine (Real.rpow_le_rpow (abs_nonneg _) h2 (by linarith)).trans_eq ?_
          rw [Real.mul_rpow hN0 (by positivity), ← Real.rpow_mul hh0.le, neg_mul]
        calc |u y| = |u y| ^ (1 - p) * |u y| ^ p := by
              rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) hp.le, sub_add_cancel,
                Real.rpow_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
      have h1 := hL1 x r hr0 hrρ hs
      have h2 : ⨍ y in ball x r, |u y| ≤
          (N ^ (1 - p) * h ^ (-(e * (1 - p)))) * ⨍ y in ball x r, |u y| ^ p := by
        refine (average_ball_mono (hint.mono_set hs).abs
          (((hbdd p hp).mono_set hs).const_mul _) hy).trans_eq ?_
        rw [setAverage_eq, setAverage_eq, integral_const_mul]
        simp only [smul_eq_mul]; ring
      have h3 := average_ball_le hr0 hρ hs (hbdd p hp) fun y => Real.rpow_nonneg (abs_nonneg (u y)) p
      have h4 : (ρ / r) ^ d = h ^ (-(d : ℝ)) := by
        rw [hr, Real.rpow_neg hh0.le, Real.rpow_natCast, ← inv_pow]
        congr 1; field_simp
      rw [h4] at h3
      have hexp : h ^ (-(e * (1 - p))) * h ^ (-(d : ℝ)) = h ^ (-e) := by
        rw [← Real.rpow_add hh0]; congr 1
        rw [he]; field_simp; ring
      have h5 : ⨍ y in ball x r, |u y| ≤ h ^ (-e) * (N ^ (1 - p) * A) := by
        refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
        rw [← hexp]; ring
      have h6 : g x ^ e * h ^ (-e) = 2 ^ e := by
        rw [hh, Real.div_rpow hgx.le zero_le_two, Real.rpow_neg hgx.le, Real.rpow_neg zero_le_two]
        have := (Real.rpow_pos_of_pos hgx e).ne'
        field_simp
      have h7 : g x ^ e ≤ 1 := Real.rpow_le_one hgx.le (hg1 x) he0
      calc g x ^ e * |u x|
          ≤ g x ^ e * (2 ^ (d + 2) * (h ^ (-e) * (N ^ (1 - p) * A)) + ρ * σ ρ) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact add_le_add_left (mul_le_mul_of_nonneg_left h5 (by positivity)) _
        _ = 2 ^ (d + 2) * (g x ^ e * h ^ (-e)) * (N ^ (1 - p) * A) + g x ^ e * (ρ * σ ρ) := by ring
        _ ≤ K * (N ^ (1 - p) * A) + ρ * σ ρ := by
            rw [h6]
            exact add_le_add_right (mul_le_of_le_one_left hs0 h7) _
    have hNle : N ≤ K * (N ^ (1 - p) * A) + ρ * σ ρ := ciSup_le fun x => step x x.2
    have hNfin : N ≤ (2 * K) ^ (1 / p) * A ^ (1 / p) + 2 * (ρ * σ ρ) := by
      rcases le_or_gt (K * (N ^ (1 - p) * A)) (N / 2) with h | h
      · have : 0 ≤ (2 * K) ^ (1 / p) * A ^ (1 / p) := by positivity
        linarith
      · have hNpos : 0 < N := by
          rcases hN0.eq_or_lt with h0 | h0
          · rw [← h0, Real.zero_rpow (by linarith)] at h; simp at h
          · exact h0
        have h1 : N ^ p ≤ 2 * K * A := by
          have hq : 0 < N ^ (1 - p) := by positivity
          have : N ^ p * N ^ (1 - p) = N := by
            rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
          refine le_of_mul_le_mul_right ?_ hq
          rw [this]; linarith
        have h2 : N ≤ (2 * K * A) ^ (1 / p) := by
          calc N = (N ^ p) ^ (1 / p) := by
                rw [← Real.rpow_mul hN0, mul_one_div_cancel hp.ne', Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        rw [Real.mul_rpow (by positivity) hA] at h2
        linarith
    intro x hx
    have hxρ : x ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx
    have hgx : 1 / 2 ≤ g x := by
      rw [mem_ball] at hx
      have : dist x x₀ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
      simp only [hg]; linarith
    have h1 : |u x| ≤ 2 ^ e * N := by
      have h2 : (1 / 2 : ℝ) ^ e * |u x| ≤ N := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by norm_num) hgx he0) (abs_nonneg _)).trans (hFN x hxρ)
      rw [one_div, Real.inv_rpow zero_le_two, inv_mul_le_iff₀ (by positivity)] at h2
      exact h2
    refine h1.trans ((mul_le_mul_of_nonneg_left hNfin (by positivity)).trans ?_)
    have : maxConst d p * (A ^ (1 / p) + ρ * σ ρ) =
      2 ^ e * ((2 * K) ^ (1 / p) * A ^ (1 / p) + 2 * (ρ * σ ρ)) +
      ((2 ^ (d + 2) * 2 ^ d + 1) * (A ^ (1 / p) + ρ * σ ρ) +
        2 ^ e * (4 * A ^ (1 / p) + (2 * K) ^ (1 / p) * (ρ * σ ρ) + 2 * (ρ * σ ρ))) := by
      simp only [maxConst, hK, he]; ring
    rw [this]
    refine le_add_of_nonneg_right ?_
    positivity

/-- **Proposition 2.** -/
theorem maximum_principle (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E d → ℝ) (σ : ℝ → ℝ) (P : E d → E d),
      ContinuousOn u (ball 0 1) → (∃ M, ∀ x ∈ ball (0 : E d) 1, |u x| ≤ M) → IsModulus σ →
      (∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
        -(‖x - y‖ * σ ‖x - y‖) ≤ u x - u y - ⟪P y, x - y⟫) →
      ∀ x₀ ∈ ball (0 : E d) 1, ∀ ρ : ℝ, 0 < ρ → ball x₀ ρ ⊆ ball 0 1 → ∀ x ∈ ball x₀ (ρ / 2),
        |u x| ≤ C * ((⨍ y in ball x₀ ρ, |u y| ^ p) ^ (1 / p) + ρ * σ ρ) := by
  refine ⟨maxConst d p, maxConst_pos d p, ?_⟩
  rintro u σ P hu ⟨M, hM⟩ hσ h x₀ - ρ hρ hs
  exact abs_le_of_midpoint hσ hρ hp (hu.mono hs) (fun x hx => hM x (hs hx))
    fun m hm a ha b hb hab => midpoint_le h (hs hm) (hs ha) (hs hb) hab

end GomesPimentel
