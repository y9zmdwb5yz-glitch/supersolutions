module

public import GomesPimentel.Defs

@[expose] public section

/-!
# From affine approximation to Hölder continuity of the gradient
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace GomesPimentel

variable {d : ℕ}

/-- `u` is approximated by an affine function to order `1 + μ` at every point of `S`, uniformly at
scales below `r₀`. -/
def AffineApprox (S : Set (E d)) (r₀ L μ : ℝ) (u : E d → ℝ) (P : E d → E d) : Prop :=
  ∀ x₀ ∈ S, ∀ r, 0 < r → r < r₀ → ∀ x ∈ ball x₀ r, |u x - u x₀ - ⟪P x₀, x - x₀⟫| ≤ L * r ^ (1 + μ)

variable {S : Set (E d)} {r₀ L μ : ℝ} {u : E d → ℝ} {P : E d → E d}

lemma AffineApprox.hasGradientAt (h : AffineApprox S r₀ L μ u P) (hr₀ : 0 < r₀)
    (hμ : 0 < μ) {x₀ : E d} (hx₀ : x₀ ∈ S) : HasGradientAt u (P x₀) x₀ := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : Tendsto (fun x : E d => L * 2 ^ (1 + μ) * ‖x - x₀‖ ^ μ) (𝓝 x₀) (𝓝 0) := by
    have h2 : ContinuousAt (fun x : E d => L * 2 ^ (1 + μ) * ‖x - x₀‖ ^ μ) x₀ :=
      continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hμ.le))
    have h3 := h2.tendsto
    rwa [sub_self, norm_zero, Real.zero_rpow hμ.ne', mul_zero] at h3
  filter_upwards [h1.eventually_lt_const hc, ball_mem_nhds x₀ (half_pos hr₀)] with x hx hxr
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [mem_ball, dist_eq_norm] at hxr
  have h4 := h x₀ hx₀ (2 * ‖x - x₀‖) (by positivity) (by linarith) x (by
    rw [mem_ball, dist_eq_norm]; linarith)
  rw [Real.norm_eq_abs]
  refine h4.trans ?_
  rw [Real.mul_rpow zero_le_two hn.le, Real.rpow_add hn, Real.rpow_one]
  calc L * (2 ^ (1 + μ) * (‖x - x₀‖ * ‖x - x₀‖ ^ μ))
      = L * 2 ^ (1 + μ) * ‖x - x₀‖ ^ μ * ‖x - x₀‖ := by ring
    _ ≤ c * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hx.le hn.le

lemma AffineApprox.holder (h : AffineApprox S r₀ L μ u P) (hL : 0 ≤ L) (hμ : 0 < μ)
    {x y : E d} (hx : x ∈ S) (hy : y ∈ S) (hxy : ‖x - y‖ < r₀) :
    ‖P x - P y‖ ≤ 8 * L * ‖x - y‖ ^ μ := by
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hμ.ne']
  set s := ‖x - y‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set Q := P x - P y with hQ
  rcases eq_or_ne Q 0 with hQ0 | hQ0
  · rw [hQ0, norm_zero]; positivity
  have hQn : 0 < ‖Q‖ := norm_pos_iff.2 hQ0
  set e : E d := (s / 4 / ‖Q‖) • Q with he
  have hen : ‖e‖ = s / 4 := by
    rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  set m : E d := (1 / 2 : ℝ) • (x + y) with hm
  have hmx : m - x = (-(1 / 2) : ℝ) • (x - y) := by rw [hm]; module
  have hmy : m - y = (1 / 2 : ℝ) • (x - y) := by rw [hm]; module
  have nmx : ‖m - x‖ = s / 2 := by rw [hmx, norm_smul]; norm_num; ring
  have nmy : ‖m - y‖ = s / 2 := by rw [hmy, norm_smul]; norm_num; ring
  have key : ∀ e' : E d, ‖e'‖ = s / 4 → m + e' ∈ ball x s ∧ m + e' ∈ ball y s := fun e' he' => by
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans_lt (by rw [nmx, he']; linarith)
    · rw [mem_ball, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans_lt (by rw [nmy, he']; linarith)
  obtain ⟨a1, a2⟩ := key e hen
  obtain ⟨b1, b2⟩ := key (-e) (by rw [norm_neg, hen])
  have c1 := abs_le.1 (h x hx s hs0 hxy _ a1)
  have c2 := abs_le.1 (h y hy s hs0 hxy _ a2)
  have c3 := abs_le.1 (h x hx s hs0 hxy _ b1)
  have c4 := abs_le.1 (h y hy s hs0 hxy _ b2)
  have hin : ⟪Q, e⟫ = s / 4 * ‖Q‖ := by
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hin2 : ⟪Q, e⟫ = ⟪P x, e⟫ - ⟪P y, e⟫ := by rw [hQ, inner_sub_left]
  simp only [inner_sub_right, inner_add_right, inner_neg_right] at c1 c2 c3 c4
  have h5 : s / 2 * ‖Q‖ ≤ 4 * (L * s ^ (1 + μ)) := by
    linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
  rw [Real.rpow_add hs0, Real.rpow_one] at h5
  refine le_of_mul_le_mul_left ?_ hs0
  linarith

/-- Affine approximation of order `1 + μ` gives `C^{1+μ}_loc`. -/
lemma AffineApprox.isC1HolderLoc (h : AffineApprox S r₀ L μ u P) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hμ : 0 < μ) {M : ℝ} (hM : ∀ x ∈ S, ‖P x‖ ≤ M) : IsC1HolderLoc μ S u := by
  refine ⟨fun x hx => (h.hasGradientAt hr₀ hμ hx).differentiableAt, fun K hK _ =>
    ⟨8 * L + 2 * M / r₀ ^ μ, fun x hx y hy => ?_⟩⟩
  rw [(h.hasGradientAt hr₀ hμ (hK hx)).gradient, (h.hasGradientAt hr₀ hμ (hK hy)).gradient]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (hK hx))
  have hp : 0 ≤ ‖x - y‖ ^ μ := by positivity
  rcases lt_or_ge ‖x - y‖ r₀ with hlt | hge
  · refine (h.holder hL hμ (hK hx) (hK hy) hlt).trans (mul_le_mul_of_nonneg_right ?_ hp)
    have : 0 ≤ 2 * M / r₀ ^ μ := by positivity
    linarith
  · have h1 : r₀ ^ μ ≤ ‖x - y‖ ^ μ := Real.rpow_le_rpow hr₀.le hge hμ.le
    have h2 : ‖P x - P y‖ ≤ 2 * M := by
      linarith [norm_sub_le (P x) (P y), hM x (hK hx), hM y (hK hy)]
    have h3 : 2 * M ≤ 2 * M / r₀ ^ μ * ‖x - y‖ ^ μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have : 0 ≤ 8 * L * ‖x - y‖ ^ μ := by positivity
    rw [add_mul]; linarith

end GomesPimentel
