module

public import GomesPimentel.Defs

@[expose] public section

/-!
# Semi-convex functions have non-empty sub-differentials

This proves the part of Lemma 3 of the paper (cited there from the literature) that Theorems 2 and 3
use. The sub-differential is produced by the Hahn-Banach theorem from the upper directional
derivative, which is sublinear.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GomesPimentel

variable {d : ℕ}

/-- Difference quotient of `u` at `x`. -/
noncomputable def dq (u : E d → ℝ) (x v : E d) (t : ℝ) : ℝ := (u (x + t • v) - u x) / t

/-- Upper directional derivative of `u` at `x`. -/
noncomputable def dirDeriv (u : E d → ℝ) (x v : E d) : ℝ := limsup (dq u x v) (𝓝[>] 0)

variable {ω : ℝ → ℝ} {Ω : Set (E d)} {u : E d → ℝ} {x : E d}

lemma eventually_mem_ray (hΩ : IsOpen Ω) (hx : x ∈ Ω) (v : E d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ Ω := by
  have h : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ Ω :=
    h.eventually_mem (hΩ.mem_nhds (by simpa using hx))
  exact this.filter_mono nhdsWithin_le_nhds

/-- Monotonicity of difference quotients up to the semi-convexity error. -/
lemma dq_le (hu : IsSemiconvex ω Ω u) (hω : IsModulus ω) (hx : x ∈ Ω) {v : E d} {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hT : x + T • v ∈ Ω) :
    dq u x v t ≤ dq u x v T + ‖v‖ * ω (T * ‖v‖) := by
  have hT0 : 0 < T := ht.trans_le htT
  have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT0).2 htT⟩
  have h := hu _ hT x hx (t / T) hs
  have e1 : (t / T) • (x + T • v) + (1 - t / T) • x = x + t • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hT0.ne', sub_smul, one_smul]; abel
  have e2 : ‖x + T • v - x‖ = T * ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT0.le]
  rw [e1, e2] at h
  have hω0 : 0 ≤ ω (T * ‖v‖) := hω.nonneg _ (by positivity)
  simp only [dq]
  rw [div_le_iff₀ ht]
  have h3 : t / T * (1 - t / T) * (T * ‖v‖) * ω (T * ‖v‖) ≤ t * (‖v‖ * ω (T * ‖v‖)) := by
    have : t / T * (1 - t / T) * (T * ‖v‖) * ω (T * ‖v‖) =
        (1 - t / T) * (t * (‖v‖ * ω (T * ‖v‖))) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) (by linarith [hs.1])
  have h4 : (((u (x + T • v) - u x) / T) + ‖v‖ * ω (T * ‖v‖)) * t =
      t / T * u (x + T • v) + (1 - t / T) * u x - u x + t * (‖v‖ * ω (T * ‖v‖)) := by
    field_simp; ring
  rw [h4]; linarith

lemma dq_add_le (hu : IsSemiconvex ω Ω u) {v w : E d} {t : ℝ} (ht : 0 < t)
    (hv : x + (2 * t) • v ∈ Ω) (hw : x + (2 * t) • w ∈ Ω) :
    dq u x (v + w) t ≤ dq u x v (2 * t) + dq u x w (2 * t) +
      ‖v - w‖ / 2 * ω (2 * t * ‖v - w‖) := by
  have h := hu _ hv _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : (1 / 2 : ℝ) • (x + (2 * t) • v) + (1 - 1 / 2 : ℝ) • (x + (2 * t) • w) =
      x + t • (v + w) := by module
  have e2 : ‖x + (2 * t) • v - (x + (2 * t) • w)‖ = 2 * t * ‖v - w‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [e1, e2] at h
  simp only [dq]
  rw [div_le_iff₀ ht]
  have : ((u (x + (2 * t) • v) - u x) / (2 * t) + (u (x + (2 * t) • w) - u x) / (2 * t) +
      ‖v - w‖ / 2 * ω (2 * t * ‖v - w‖)) * t =
      1 / 2 * u (x + (2 * t) • v) + 1 / 2 * u (x + (2 * t) • w) - u x +
        1 / 2 * (1 / 2) * (2 * t * ‖v - w‖) * ω (2 * t * ‖v - w‖) := by
    field_simp; ring
  rw [this]; linarith

lemma tendsto_modulus (hω : IsModulus ω) {c : ℝ} (hc : 0 ≤ c) (K : ℝ) :
    Tendsto (fun t => K * ω (2 * t * c)) (𝓝[>] 0) (𝓝 0) ∨ c = 0 := by
  rcases hc.eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  have h1 : Tendsto (fun t : ℝ => 2 * t * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 2 * t * c) (𝓝 0) (𝓝 (2 * 0 * c)) := by
        exact Continuous.tendsto (by fun_prop) 0
      rw [mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      exact mem_Ioi.2 (by positivity)
  simpa using (hω.tendsto_zero.comp h1).const_mul K

/-- Difference quotients are bounded near `0`. -/
lemma dq_bounded (hΩ : IsOpen Ω) (hu : IsSemiconvex ω Ω u) (hω : IsModulus ω) (hx : x ∈ Ω)
    (v : E d) : ∃ A B, ∀ᶠ t in 𝓝[>] (0 : ℝ), A ≤ dq u x v t ∧ dq u x v t ≤ B := by
  obtain ⟨T, hT⟩ := ((eventually_mem_ray hΩ hx v).and
    ((eventually_mem_ray hΩ hx (-v)).and self_mem_nhdsWithin)).exists
  obtain ⟨hTv, hTv', hT0⟩ := hT
  have hT0' : (0 : ℝ) < T := hT0
  refine ⟨-(dq u x (-v) T + ‖v‖ * ω (T * ‖v‖)) - ‖v + v‖ / 2 * ω (T * ‖v + v‖),
    dq u x v T + ‖v‖ * ω (T * ‖v‖), ?_⟩
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T := by
    filter_upwards [Ioo_mem_nhdsGT hT0'] with t ht using ht.2
  filter_upwards [h1, self_mem_nhdsWithin, eventually_mem_ray hΩ hx v,
    eventually_mem_ray hΩ hx (-v)] with t ht ht0 h2 h3
  have ht0' : (0 : ℝ) < t := ht0
  refine ⟨?_, dq_le hu hω hx ht0' ht.le hTv⟩
  have h4 := dq_le hu hω hx ht0' ht.le hTv'
  rw [norm_neg] at h4
  have h5 := dq_add_le (t := t / 2) hu (by positivity)
    (v := v) (w := -v) (by rwa [mul_div_cancel₀ t two_ne_zero])
    (by rwa [mul_div_cancel₀ t two_ne_zero])
  rw [mul_div_cancel₀ t two_ne_zero, add_neg_cancel, sub_neg_eq_add] at h5
  have h6 : dq u x 0 (t / 2) = 0 := by simp [dq]
  have h7 : ω (t * ‖v + v‖) ≤ ω (T * ‖v + v‖) :=
    hω.mono _ _ (by positivity) (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ ‖v + v‖ / 2 by positivity)
  linarith

lemma dirDeriv_le (hΩ : IsOpen Ω) (hu : IsSemiconvex ω Ω u) (hω : IsModulus ω) (hx : x ∈ Ω)
    {v : E d} (hv : x + v ∈ Ω) : dirDeriv u x v ≤ u (x + v) - u x + ‖v‖ * ω ‖v‖ := by
  obtain ⟨A, B, hAB⟩ := dq_bounded hΩ hu hω hx v
  refine limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := A)
    (hAB.mono fun t h => h.1).frequently) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have := dq_le hu hω hx ht.1 ht.2.le (v := v) (by rwa [one_smul])
  simpa [dq] using this

lemma dirDeriv_add_le (hΩ : IsOpen Ω) (hu : IsSemiconvex ω Ω u) (hω : IsModulus ω) (hx : x ∈ Ω)
    (v w : E d) : dirDeriv u x (v + w) ≤ dirDeriv u x v + dirDeriv u x w := by
  have h2 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 (2 * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      exact mem_Ioi.2 (by positivity)
  obtain ⟨A₁, B₁, h₁⟩ := dq_bounded hΩ hu hω hx v
  obtain ⟨A₂, B₂, h₂⟩ := dq_bounded hΩ hu hω hx w
  obtain ⟨A₃, B₃, h₃⟩ := dq_bounded hΩ hu hω hx (v + w)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dq u x v t < dirDeriv u x v + η / 3 :=
    eventually_lt_of_limsup_lt (by simp only [dirDeriv]; linarith)
      (isBoundedUnder_of_eventually_le (h₁.mono fun t h => h.2))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dq u x w t < dirDeriv u x w + η / 3 :=
    eventually_lt_of_limsup_lt (by simp only [dirDeriv]; linarith)
      (isBoundedUnder_of_eventually_le (h₂.mono fun t h => h.2))
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖v - w‖ / 2 * ω (2 * t * ‖v - w‖) < η / 3 := by
    rcases tendsto_modulus hω (norm_nonneg (v - w)) (‖v - w‖ / 2) with h | h
    · exact h.eventually_lt_const (by positivity)
    · exact Eventually.of_forall fun t => by rw [h]; simp; positivity
  refine limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := A₃)
    (h₃.mono fun t h => h.1).frequently) ?_
  filter_upwards [h2.eventually e1, h2.eventually e2, e3, self_mem_nhdsWithin,
    h2.eventually (eventually_mem_ray hΩ hx v), h2.eventually (eventually_mem_ray hΩ hx w)]
    with t a1 a2 a3 a4 a5 a6
  have := dq_add_le hu (show (0 : ℝ) < t from a4) a5 a6
  linarith

lemma dirDeriv_smul (u : E d → ℝ) (x v : E d) {c : ℝ} (hc : 0 < c) (hb : ∃ A B,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A ≤ dq u x v t ∧ dq u x v t ≤ B) :
    dirDeriv u x (c • v) = c * dirDeriv u x v := by
  have e : dq u x (c • v) = fun t => c * dq u x v (c * t) := by
    ext t
    simp only [dq, smul_smul]
    rw [mul_comm t c]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  have hm : map (fun t : ℝ => c * t) (𝓝[>] 0) = 𝓝[>] 0 := by
    have := (Homeomorph.mulLeft₀ c hc.ne').isEmbedding.map_nhdsWithin_eq (Ioi 0) 0
    simp only [Homeomorph.coe_mulLeft₀, mul_zero] at this
    rw [this, image_mul_left_Ioi hc, mul_zero]
  obtain ⟨A, B, h⟩ := hb
  have e2 : limsup (fun t => dq u x v (c * t)) (𝓝[>] 0) = dirDeriv u x v := by
    rw [dirDeriv]
    conv_rhs => rw [← hm]
    rfl
  rw [dirDeriv, e, ← e2]
  have hm' : ∀ᶠ t in 𝓝[>] (0 : ℝ), A ≤ dq u x v (c * t) ∧ dq u x v (c * t) ≤ B := by
    rw [← hm] at h; exact h
  have := (OrderIso.mulLeft₀ c hc).limsup_apply (f := 𝓝[>] (0 : ℝ))
    (u := fun t => dq u x v (c * t))
    (isBoundedUnder_of_eventually_le (hm'.mono fun t h => h.2))
    (IsCoboundedUnder.of_frequently_ge (a := A) (hm'.mono fun t h => h.1).frequently)
    (isBoundedUnder_of_eventually_le (a := c * B) (hm'.mono fun t h =>
      mul_le_mul_of_nonneg_left h.2 hc.le))
    (IsCoboundedUnder.of_frequently_ge (a := c * A) (hm'.mono fun t h =>
      mul_le_mul_of_nonneg_left h.1 hc.le).frequently)
  exact this.symm

/-- **Lemma 3 of the paper** (existence part): the sub-differential of a semi-convex function is
non-empty at every point of an open set. -/
theorem exists_subgradient (hΩ : IsOpen Ω) (hu : IsSemiconvex ω Ω u) (hω : IsModulus ω)
    (hx : x ∈ Ω) :
    ∃ P : E d, ∀ y ∈ Ω, u x + ⟪P, y - x⟫ - ‖y - x‖ * ω ‖y - x‖ ≤ u y := by
  obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (E := E d) ⟨⊥, 0⟩ (dirDeriv u x)
    (fun c hc v => dirDeriv_smul u x v hc (dq_bounded hΩ hu hω hx v))
    (dirDeriv_add_le hΩ hu hω hx) (by
      rintro ⟨v, hv⟩
      have hv0 : v = 0 := by simpa using hv
      subst hv0
      have : dirDeriv u x 0 = 0 := by
        have : dq u x 0 = fun _ => 0 := by ext t; simp [dq]
        rw [dirDeriv, this]; simp
      simp [this])
  refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm g.toContinuousLinearMap, fun y hy => ?_⟩
  have h1 := dirDeriv_le hΩ hu hω hx (v := y - x) (by rwa [add_sub_cancel])
  have h2 := hg (y - x)
  rw [InnerProductSpace.toDual_symm_apply]
  rw [add_sub_cancel] at h1
  simp only [LinearMap.coe_toContinuousLinearMap']
  linarith

/-- **Lemma 3 of the paper** (quantitative part): a bound for sub-differentials. -/
lemma norm_subgradient_le {P : E d} {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (hωr : 0 ≤ ω r) (hball : closedBall x r ⊆ Ω)
    (hM : ∀ y ∈ closedBall x r, |u y| ≤ M)
    (hP : ∀ y ∈ Ω, u x + ⟪P, y - x⟫ - ‖y - x‖ * ω ‖y - x‖ ≤ u y) :
    ‖P‖ ≤ 2 * M / r + ω r := by
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [norm_zero]; positivity
  have hn : 0 < ‖P‖ := norm_pos_iff.2 hP0
  set y := x + (r / ‖P‖) • P with hy
  have hyx : y - x = (r / ‖P‖) • P := by rw [hy, add_sub_cancel_left]
  have hnorm : ‖y - x‖ = r := by
    rw [hyx, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hyb : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm, hnorm]
  have h := hP y (hball hyb)
  have h1 : ⟪P, y - x⟫ = r * ‖P‖ := by
    rw [hyx, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  rw [h1, hnorm] at h
  have h2 := (abs_le.1 (hM y hyb)).2
  have h3 := (abs_le.1 (hM x (mem_closedBall_self hr.le))).1
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith

end GomesPimentel
