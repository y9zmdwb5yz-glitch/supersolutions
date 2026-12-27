module

public import GomesPimentel.MaxPrinciple
public import GomesPimentel.Semiconvex
public import GomesPimentel.Viscosity
public import GomesPimentel.Campanato

@[expose] public section

/-!
# Theorems 2 and 3: gradient regularity of semi-convex super-solutions

Both theorems are deduced from the weak Harnack inequality at unit scale. The case of a ball
`B_ρ(x₀)` is reduced to the unit ball by rescaling.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace GomesPimentel

variable {d : ℕ}

/-! ### `L^p` averages -/

/-- The `L^s` average of `g` over `B_ρ(x)`. -/
noncomputable def avg (s : ℝ) (g : E d → ℝ) (x : E d) (ρ : ℝ) : ℝ :=
  (⨍ y in ball x ρ, |g y| ^ s) ^ (1 / s)

lemma avg_nonneg (s : ℝ) (g : E d → ℝ) (x : E d) (ρ : ℝ) : 0 ≤ avg s g x ρ :=
  Real.rpow_nonneg (average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma integrableOn_rpow_of_memLp {s : ℝ} (hs : 0 < s) {g : E d → ℝ} {S : Set (E d)}
    (h : MemLp g (ENNReal.ofReal s) (volume.restrict S)) :
    IntegrableOn (fun x => |g x| ^ s) S := by
  have := h.integrable_norm_rpow (by simpa using hs) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hs.le, IntegrableOn] using this

lemma lpNorm_eq {s : ℝ} (hs : 0 < s) {g : E d → ℝ} {S : Set (E d)}
    (h : MemLp g (ENNReal.ofReal s) (volume.restrict S)) :
    lpNorm g (ENNReal.ofReal s) (volume.restrict S) = (∫ x in S, |g x| ^ s) ^ (1 / s) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hs) ENNReal.ofReal_ne_top
    h.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, one_div]
  simp only [Real.norm_eq_abs]

lemma lpNorm_ball_eq_avg {s : ℝ} (hs : 0 < s) {g : E d → ℝ} {x : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (h : MemLp g (ENNReal.ofReal s) (volume.restrict (ball x ρ))) :
    lpNorm g (ENNReal.ofReal s) (volume.restrict (ball x ρ)) =
      volume.real (ball x ρ) ^ (1 / s) * avg s g x ρ := by
  have hV := volume_real_ball_pos x hρ
  have h0 : 0 ≤ ⨍ y in ball x ρ, |g y| ^ s :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [lpNorm_eq hs h, avg, ← Real.mul_rpow hV.le h0, setAverage_eq, smul_eq_mul,
    mul_inv_cancel_left₀ hV.ne']

/-- Averages increase with the exponent. -/
lemma avg_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {g : E d → ℝ} {x : E d} {ρ : ℝ}
    (hρ : 0 < ρ) (h1 : IntegrableOn (fun y => |g y| ^ p) (ball x ρ))
    (h2 : IntegrableOn (fun y => |g y| ^ q) (ball x ρ)) : avg p g x ρ ≤ avg q g x ρ := by
  have hq : 0 < q := hp.trans_le hpq
  have e : ∀ y, |(|g y| ^ p)| ^ (q / p) = |g y| ^ q := fun y => by
    rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
  have h3 := average_le_rpow (u := fun y => |g y| ^ p) hρ ((one_le_div hp).2 hpq) h1.abs
    (by simpa only [e] using h2)
  simp only [e] at h3
  have h4 : ⨍ y in ball x ρ, |(|g y| ^ p)| = ⨍ y in ball x ρ, |g y| ^ p := by
    congr 1; ext y; exact abs_of_nonneg (by positivity)
  rw [h4] at h3
  have hA : 0 ≤ ⨍ y in ball x ρ, |g y| ^ p :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ ⨍ y in ball x ρ, |g y| ^ q :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine (Real.rpow_le_rpow hA h3 (by positivity)).trans_eq ?_
  rw [avg, ← Real.rpow_mul hB]
  congr 1; field_simp

/-- Quasi-triangle inequality for averages. -/
lemma avg_add_le {p : ℝ} (hp : 0 < p) {g h : E d → ℝ} {x : E d} {ρ c : ℝ}
    (hc : 0 ≤ c) (hg : IntegrableOn (fun y => |g y| ^ p) (ball x ρ))
    (hh : IntegrableOn (fun y => |h y| ^ p) (ball x ρ))
    (hgh : IntegrableOn (fun y => |(g y + c * |h y|)| ^ p) (ball x ρ)) :
    avg p (fun y => g y + c * |h y|) x ρ ≤
      2 * 2 ^ (1 / p) * (avg p g x ρ + c * avg p h x ρ) := by
  have hA : 0 ≤ ⨍ y in ball x ρ, |g y| ^ p :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ ⨍ y in ball x ρ, |h y| ^ p :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have key : ⨍ y in ball x ρ, |(g y + c * |h y|)| ^ p ≤
      2 ^ p * ((⨍ y in ball x ρ, |g y| ^ p) + c ^ p * ⨍ y in ball x ρ, |h y| ^ p) := by
    have h1 : IntegrableOn (fun y => 2 ^ p * (|g y| ^ p + c ^ p * |h y| ^ p)) (ball x ρ) :=
      (hg.add (hh.const_mul _)).const_mul _
    refine (average_ball_mono hgh h1 fun y _ => ?_).trans_eq ?_
    · have h2 : |(g y + c * |h y|)| ≤ |g y| + c * |h y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (a := c * |h y|) (by positivity)])
      refine (Real.rpow_le_rpow (abs_nonneg _) h2 hp.le).trans ?_
      refine (add_rpow_le_two (abs_nonneg _) (by positivity) hp).trans_eq ?_
      rw [Real.mul_rpow hc (abs_nonneg _)]
    · rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_const_mul,
        integral_add hg (hh.const_mul _), integral_const_mul]
      simp only [smul_eq_mul]; ring
  have h0 : 0 ≤ ⨍ y in ball x ρ, |(g y + c * |h y|)| ^ p :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs : 0 < 1 / p := by positivity
  have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  refine (Real.rpow_le_rpow h0 key hs.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_rpow_le_two hA (by positivity) hs).trans_eq ?_) zero_le_two
  rw [Real.mul_rpow hcp hB, ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]
  rfl

/-- Averages of rescaled functions. -/
lemma avg_scale {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (g : E d → ℝ) (x₀ : E d) {ρ : ℝ}
    (hρ : 0 < ρ) : avg p (fun y => c * g (x₀ + ρ • y)) 0 1 = c * avg p g x₀ ρ := by
  have h1 := average_scale x₀ hρ 1 fun x => |g x| ^ p
  rw [mul_one] at h1
  have hB : 0 ≤ ⨍ y in ball x₀ ρ, |g y| ^ p :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have h2 : ⨍ y in ball (0 : E d) 1, |c * g (x₀ + ρ • y)| ^ p =
      c ^ p * ⨍ y in ball (0 : E d) 1, |g (x₀ + ρ • y)| ^ p := by
    have h3 : ∀ y : E d, |c * g (x₀ + ρ • y)| ^ p = c ^ p * |g (x₀ + ρ • y)| ^ p := fun y => by
      rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    simp only [h3]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  rw [avg, h2, h1, Real.mul_rpow (by positivity) hB, ← Real.rpow_mul hc,
    mul_one_div_cancel hp.ne', Real.rpow_one, avg]

lemma memLp_rescale {p c : ℝ} {g : E d → ℝ} {x₀ : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ball x₀ ρ ⊆ ball 0 1)
    (h : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :
    MemLp (fun y => c * g (x₀ + ρ • y)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  have h1 := memLp_scale x₀ hρ (h.mono_measure (Measure.restrict_mono hB le_rfl))
  have h2 := preimage_scale_ball x₀ hρ 1
  rw [mul_one] at h2
  rw [h2] at h1
  exact h1.const_mul c

/-- The average over a small ball in terms of the norm on the unit ball. -/
lemma avg_le_lpNorm {s : ℝ} (hs : 0 < s) {g : E d → ℝ} {x : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ball x ρ ⊆ ball 0 1)
    (h : MemLp g (ENNReal.ofReal s) (volume.restrict (ball 0 1))) :
    avg s g x ρ ≤ ((volume.real (ball (0 : E d) 1))⁻¹ ^ (1 / s) *
      lpNorm g (ENNReal.ofReal s) (volume.restrict (ball 0 1))) * ρ ^ (1 - d / s - 1) := by
  have hV := volume_real_ball_pos (0 : E d) one_pos
  have hI : 0 ≤ ∫ y in ball (0 : E d) 1, |g y| ^ s :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : ⨍ y in ball x ρ, |g y| ^ s ≤ (volume.real (ball (0 : E d) 1))⁻¹ *
      (∫ y in ball (0 : E d) 1, |g y| ^ s) * (ρ ^ d)⁻¹ := by
    have h2 : ∫ y in ball x ρ, |g y| ^ s ≤ ∫ y in ball (0 : E d) 1, |g y| ^ s :=
      setIntegral_mono_set (integrableOn_rpow_of_memLp hs h)
        (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) (ae_of_all _ hB)
    rw [setAverage_eq, volume_real_ball x hρ, smul_eq_mul, mul_inv]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have h0 : 0 ≤ ⨍ y in ball x ρ, |g y| ^ s :=
    average_ball_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hI,
    lpNorm_eq hs h]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hρ.le, ← Real.rpow_mul hρ.le]
  congr 1; ring

/-! ### Weak Harnack inequality at unit scale -/

/-- The weak Harnack inequality in `B₁`, evaluated at the origin. -/
def UnitHarnack (d : ℕ) (lam Lam p q : ℝ) : Prop :=
  ∀ Γ : ℝ, 0 ≤ Γ → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ γ f u : E d → ℝ,
    MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
    lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
    MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
    IsLpSupersolution lam Lam p γ f (ball 0 1) u →
    (∀ x ∈ ball (0 : E d) 1, 0 ≤ u x) →
      (⨍ x in ball (0 : E d) (1 / 2), u x ^ ε) ^ (1 / ε) ≤ C * (u 0 + avg p f 0 1)

lemma lpNorm_mono_ball {s r : ℝ} (hs : 0 < s) {g : E d → ℝ} (hr : r ≤ 1)
    (h : MemLp g (ENNReal.ofReal s) (volume.restrict (ball 0 1))) :
    lpNorm g (ENNReal.ofReal s) (volume.restrict (ball 0 r)) ≤
      lpNorm g (ENNReal.ofReal s) (volume.restrict (ball 0 1)) := by
  have hsub : ball (0 : E d) r ⊆ ball 0 1 := ball_subset_ball hr
  rw [lpNorm_eq hs h, lpNorm_eq hs (h.mono_measure (Measure.restrict_mono hsub le_rfl))]
  refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    (by positivity)
  exact setIntegral_mono_set (integrableOn_rpow_of_memLp hs h)
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) (ae_of_all _ hsub)

lemma WeakHarnackLp.unit {lam Lam p q : ℝ} (hp : 0 < p) (h : WeakHarnackLp d lam Lam p q) :
    UnitHarnack d lam Lam p q := by
  intro Γ hΓ
  obtain ⟨ε, C, C', hε, hC, hC', H⟩ := h Γ hΓ
  set V := volume.real (ball (0 : E d) 1) ^ (1 / p)
  have hV : 0 < V := Real.rpow_pos_of_pos (volume_real_ball_pos (0 : E d) one_pos) _
  refine ⟨ε, C * (1 + C' * V), hε, by positivity, fun γ f u h1 h2 h3 h4 h5 => ?_⟩
  have h6 := H γ f u h1 h2 h3 h4 h5 0 (mem_ball_self one_pos) 1 one_pos subset_rfl 0
    (mem_ball_self (by norm_num))
  rw [Real.one_rpow, mul_one] at h6
  have h7 := lpNorm_mono_ball (r := 3 * 1 / 4) hp (by norm_num) h3
  rw [lpNorm_ball_eq_avg hp one_pos h3] at h7
  have h8 := avg_nonneg p f 0 1
  have h9 := h5 0 (mem_ball_self one_pos)
  refine h6.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h10 := mul_le_mul_of_nonneg_left h7 hC'.le
  have h11 : 0 ≤ C' * V * u 0 := by positivity
  nlinarith

lemma WeakHarnackLd.unit {lam Lam p q : ℝ} (hd : 0 < d) (hp : d ≤ p)
    (h : WeakHarnackLd d lam Lam p q) : UnitHarnack d lam Lam p q := by
  intro Γ hΓ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := hd'.trans_le hp
  obtain ⟨ε, C, hε, hC, H⟩ := h Γ hΓ
  set V := volume.real (ball (0 : E d) 1) ^ (1 / (d : ℝ))
  have hV : 0 < V := Real.rpow_pos_of_pos (volume_real_ball_pos (0 : E d) one_pos) _
  refine ⟨ε, C * (1 + V), hε, by positivity, fun γ f u h1 h2 h3 h4 h5 => ?_⟩
  have h6 := H γ f u h1 h2 h3 h4 h5 0 (mem_ball_self one_pos) 1 one_pos subset_rfl 0
    (mem_ball_self (by norm_num))
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top _ _)
  have h3' : MemLp f (ENNReal.ofReal d) (volume.restrict (ball (0 : E d) 1)) :=
    h3.mono_exponent (ENNReal.ofReal_le_ofReal hp)
  have h7 := lpNorm_mono_ball (r := 3 * 1 / 4) hd' (by norm_num) h3'
  rw [lpNorm_ball_eq_avg hd' one_pos h3', ENNReal.ofReal_natCast] at h7
  have h8 := avg_mono_exponent hd' hp one_pos (integrableOn_rpow_of_memLp hd' h3')
    (integrableOn_rpow_of_memLp hp0 h3)
  have h8' := mul_le_mul_of_nonneg_left h8 hV.le
  have h9 := h5 0 (mem_ball_self one_pos)
  have h10 := avg_nonneg p f 0 1
  refine h6.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h11 : 0 ≤ V * u 0 := by positivity
  rw [one_mul]
  nlinarith

/-! ### The core estimate -/

lemma isModulus_rpow {Cα α : ℝ} (hC : 0 ≤ Cα) (hα : 0 < α) : IsModulus fun t => Cα * t ^ α where
  nonneg t ht := by positivity
  mono s t hs hst := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hα.le) hC
  tendsto_zero := by
    have h : ContinuousAt (fun t : ℝ => Cα * t ^ α) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
    have h2 := h.tendsto
    rw [Real.zero_rpow hα.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- A continuous function is bounded by its `L^∞` norm at every point of an open ball. -/
lemma abs_le_lpNorm_top {u : E d → ℝ} {x : E d} {r : ℝ} (hu : ContinuousOn u (ball x r))
    (h : MemLp u ∞ (volume.restrict (ball x r))) :
    ∀ y ∈ ball x r, |u y| ≤ lpNorm u ∞ (volume.restrict (ball x r)) := by
  set N := lpNorm u ∞ (volume.restrict (ball x r))
  by_contra! hcon
  obtain ⟨y, hy, hyN⟩ := hcon
  have h1 : ∀ᵐ z ∂volume.restrict (ball x r), |u z| ≤ N := ae_le_lpNorm_exponent_top h
  rw [ae_restrict_iff' measurableSet_ball] at h1
  have h2 : ∀ᶠ z in 𝓝 y, z ∈ ball x r ∧ N < |u z| :=
    (isOpen_ball.eventually_mem hy).and
      ((hu.continuousAt (isOpen_ball.mem_nhds hy)).abs.eventually_const_lt hyN)
  have h3 : volume {z | ¬(z ∈ ball x r → |u z| ≤ N)} = 0 := h1
  have h4 : {z | ¬(z ∈ ball x r → |u z| ≤ N)} ∈ 𝓝 y := by
    filter_upwards [h2] with z hz hcon
    exact absurd (hcon hz.1) (not_le.2 hz.2)
  exact (Measure.measure_pos_of_mem_nhds volume h4).ne' h3

/-- The one-scale estimate: weak Harnack plus the maximum principle. -/
lemma one_scale {lam Lam p q Γ ε C : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hdq : d < q) (hε : 0 < ε)
    (hC : 0 < C)
    (H : ∀ γ f u : E d → ℝ,
      MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
      lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      IsLpSupersolution lam Lam p γ f (ball 0 1) u →
      (∀ x ∈ ball (0 : E d) 1, 0 ≤ u x) →
        (⨍ x in ball (0 : E d) (1 / 2), u x ^ ε) ^ (1 / ε) ≤ C * (u 0 + avg p f 0 1))
    {γ f u : E d → ℝ} (hγ : MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)))
    (hγΓ : lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hu : IsLpSupersolution lam Lam p γ f (ball 0 1) u)
    {Cα α : ℝ} (hCα : 0 ≤ Cα) (hα : 0 < α) {P : E d → E d}
    (hP : ∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
      -(‖x - y‖ * (Cα * ‖x - y‖ ^ α)) ≤ u x - u y - ⟪P y, x - y⟫)
    {x₀ : E d} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : ball x₀ ρ ⊆ ball 0 1) :
    ∀ x ∈ ball x₀ (ρ / 4), |u x - u x₀ - ⟪P x₀, x - x₀⟫| ≤
      maxConst d ε * (2 ^ (1 / ε) * (C * (Cα * ρ ^ (1 + α) +
        2 * 2 ^ (1 / p) * (ρ ^ 2 * avg p f x₀ ρ + ‖P x₀‖ * (ρ ^ 2 * avg q γ x₀ ρ))) +
          Cα * ρ ^ (1 + α)) + Cα * ρ ^ (1 + α)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : 0 < q := hd0.trans_lt hdq
  have hω := isModulus_rpow hCα hα
  have hx₀ : x₀ ∈ ball (0 : E d) 1 := hB (mem_ball_self hρ)
  set b := P x₀
  set c := Cα * ρ ^ (1 + α) with hcdef
  have hc : 0 ≤ c := by positivity
  -- the affine function
  set a : ℝ := u x₀ - ⟪b, x₀⟫ - c with ha
  set w : E d → ℝ := fun x => u x - u x₀ - ⟪b, x - x₀⟫ with hw
  have hwa : ∀ x, w x + c = u x - (a + ⟪b, x⟫) := fun x => by
    simp only [hw, ha, inner_sub_right]; ring
  have hwc : ContinuousOn w (ball 0 1) :=
    (hu.1.sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))
  have hpos : ∀ x ∈ ball x₀ ρ, 0 ≤ w x + c := fun x hx => by
    have h1 := hP x (hB hx) x₀ hx₀
    rw [mem_ball, dist_eq_norm] at hx
    have h2 : ‖x - x₀‖ * (Cα * ‖x - x₀‖ ^ α) ≤ c := by
      rw [hcdef, Real.rpow_add hρ, Real.rpow_one]
      have h3 : ‖x - x₀‖ ^ α ≤ ρ ^ α := Real.rpow_le_rpow (norm_nonneg _) hx.le hα.le
      have h4 : 0 ≤ ‖x - x₀‖ ^ α := by positivity
      calc ‖x - x₀‖ * (Cα * ‖x - x₀‖ ^ α) = Cα * (‖x - x₀‖ * ‖x - x₀‖ ^ α) := by ring
        _ ≤ Cα * (ρ * ρ ^ α) := mul_le_mul_of_nonneg_left
            (mul_le_mul hx.le h3 h4 hρ.le) hCα
    linarith
  -- rescaled weak Harnack inequality
  have hsol := (hu.sub_affine a b).rescale hρ hB
  have hbγ : MemLp (fun x => f x + ‖b‖ * |γ x|) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : E d) 1)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) :=
      isFiniteMeasure_restrict.2 (volume_ball_ne_top _ _)
    exact hf.add ((hγ.mono_exponent (ENNReal.ofReal_le_ofReal hpq)).abs.const_mul _)
  have hγρ : MemLp (fun y => ρ * γ (x₀ + ρ • y)) (ENNReal.ofReal q)
      (volume.restrict (ball (0 : E d) 1)) := memLp_rescale hρ hB hγ
  have hγρΓ : lpNorm (fun y => ρ * γ (x₀ + ρ • y)) (ENNReal.ofReal q)
      (volume.restrict (ball (0 : E d) 1)) ≤ Γ := by
    refine le_trans ?_ hγΓ
    rw [lpNorm_ball_eq_avg hq one_pos hγρ, avg_scale hq hρ.le γ x₀ hρ]
    have h1 := avg_le_lpNorm hq hρ hB hγ
    set N := lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball (0 : E d) 1))
    have hN : 0 ≤ N := lpNorm_nonneg
    set V := volume.real (ball (0 : E d) 1)
    have hV : 0 < V := volume_real_ball_pos (0 : E d) one_pos
    have h2 : ρ * ρ ^ (1 - d / q - 1) ≤ 1 := by
      have : ρ * ρ ^ (1 - d / q - 1) = ρ ^ (1 - d / q) := by
        conv_lhs => rw [← Real.rpow_one ρ, ← Real.rpow_mul hρ.le, one_mul, ← Real.rpow_add hρ]
        congr 1; ring
      rw [this]
      exact Real.rpow_le_one hρ.le hρ1 (sub_nonneg.2 ((div_le_one hq).2 hdq.le))
    have h3 : V ^ (1 / q) * V⁻¹ ^ (1 / q) = 1 := by
      rw [← Real.mul_rpow hV.le (by positivity), mul_inv_cancel₀ hV.ne', Real.one_rpow]
    calc V ^ (1 / q) * (ρ * avg q γ x₀ ρ)
        ≤ V ^ (1 / q) * (ρ * ((V⁻¹ ^ (1 / q) * N) * ρ ^ (1 - d / q - 1))) := by gcongr
      _ = (V ^ (1 / q) * V⁻¹ ^ (1 / q)) * N * (ρ * ρ ^ (1 - d / q - 1)) := by ring
      _ ≤ N := by rw [h3, one_mul]; exact mul_le_of_le_one_right hN h2
  have hH := H _ _ _ hγρ hγρΓ (memLp_rescale (c := ρ ^ 2) hρ hB hbγ) hsol (fun y hy => by
    rw [← hwa]
    refine hpos _ ?_
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hy)
  rw [avg_scale hp (by positivity) (fun x => f x + ‖b‖ * |γ x|) x₀ hρ] at hH
  have e0 : u (x₀ + ρ • (0 : E d)) - (a + ⟪b, x₀ + ρ • (0 : E d)⟫) = c := by
    rw [smul_zero, add_zero, ha]; ring
  rw [e0, average_scale x₀ hρ (1 / 2) fun x => (u x - (a + ⟪b, x⟫)) ^ ε] at hH
  simp only [← hwa] at hH
  rw [show ρ * (1 / 2) = ρ / 2 by ring] at hH
  have hr : ∀ {s : ℝ} {g : E d → ℝ}, 0 < s →
      MemLp g (ENNReal.ofReal s) (volume.restrict (ball 0 1)) →
      IntegrableOn (fun y => |g y| ^ s) (ball x₀ ρ) := fun hs hg =>
    (integrableOn_rpow_of_memLp hs hg).mono_set hB
  have hγp : MemLp γ (ENNReal.ofReal p) (volume.restrict (ball (0 : E d) 1)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) :=
      isFiniteMeasure_restrict.2 (volume_ball_ne_top _ _)
    exact hγ.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  have hsum := avg_add_le hp (norm_nonneg b) (hr hp hf) (hr hp hγp) (hr hp hbγ)
  have hγavg := avg_mono_exponent hp hpq hρ (hr hp hγp) (hr hq hγ)
  have hF : ρ ^ 2 * avg p (fun x => f x + ‖b‖ * |γ x|) x₀ ρ ≤
      2 * 2 ^ (1 / p) * (ρ ^ 2 * avg p f x₀ ρ + ‖b‖ * (ρ ^ 2 * avg q γ x₀ ρ)) := by
    have h1 := hsum.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hγavg (norm_nonneg b)) _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  -- pass from `w + c` to `|w|`
  have hw2 := average_abs_le hε hc (half_pos hρ) (hwc.mono hB) (by linarith) hpos
  -- the maximum principle in `B_{ρ/2}(x₀)`
  have hB2 : ball x₀ (ρ / 2) ⊆ ball x₀ ρ := ball_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (ρ / 2)).exists_bound_of_continuousOn
    (hwc.mono ((closedBall_subset_ball (by linarith)).trans hB))
  have hmid : ∀ m ∈ ball x₀ (ρ / 2), ∀ s ∈ ball x₀ (ρ / 2), ∀ t ∈ ball x₀ (ρ / 2),
      s - m = -(t - m) → 2 * w m ≤ w s + w t + 2 * (‖s - m‖ * (Cα * ‖s - m‖ ^ α)) := by
    intro m hm s hs t ht hst
    have h1 := midpoint_le (σ := fun t => Cα * t ^ α) hP (hB (hB2 hm)) (hB (hB2 hs))
      (hB (hB2 ht)) hst
    have h2 : ⟪b, s - x₀⟫ + ⟪b, t - x₀⟫ = 2 * ⟪b, m - x₀⟫ := by
      have : s - x₀ + (t - x₀) = (2 : ℝ) • (m - x₀) := by
        have : s = -(t - m) + m := by rw [← hst]; abel
        rw [this, two_smul]; abel
      rw [← inner_add_right, this, inner_smul_right]
    simp only [hw]; linarith
  intro x hx
  have hmax := abs_le_of_midpoint hω (half_pos hρ) hε (hwc.mono (hB2.trans hB))
    (fun y hy => hM y (ball_subset_closedBall hy)) hmid x (by convert hx using 2; ring)
  refine hmax.trans (mul_le_mul_of_nonneg_left ?_ (maxConst_pos d ε).le)
  have h2ε : (0 : ℝ) < 2 ^ (1 / ε) := by positivity
  have hlast : ρ / 2 * (Cα * (ρ / 2) ^ α) ≤ c := by
    rw [hcdef, Real.rpow_add hρ, Real.rpow_one]
    have h3 : (ρ / 2) ^ α ≤ ρ ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα.le
    calc ρ / 2 * (Cα * (ρ / 2) ^ α) ≤ ρ * (Cα * ρ ^ α) := by gcongr; linarith
      _ = Cα * (ρ * ρ ^ α) := by ring
  refine add_le_add (hw2.trans (mul_le_mul_of_nonneg_left ?_ h2ε.le)) hlast
  refine add_le_add_left (hH.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) _
  exact add_le_add_right hF _

/-- The regularity theorem in the form common to Theorems 2 and 3. -/
theorem regularity_of_unitHarnack {lam Lam p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hdq : d < q)
    (hWH : UnitHarnack d lam Lam p q) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u γ f : E d → ℝ) (Cα Cf Cγ α β θ : ℝ), 0 ≤ Cα → 0 < α → α ≤ 1 → 0 < β → 0 < θ →
      MemLp γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) →
      lpNorm γ (ENNReal.ofReal q) (volume.restrict (ball 0 1)) ≤ Γ →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      IsLpSupersolution lam Lam p γ f (ball 0 1) u →
      IsSemiconvex (fun t => Cα * t ^ α) (ball 0 1) u →
      (∀ x₀ ∈ ball (0 : E d) (1 / 2), ∀ ρ, 0 < ρ → ρ < 1 / 2 → avg p f x₀ ρ ≤ Cf * ρ ^ (β - 1)) →
      (∀ x₀ ∈ ball (0 : E d) (1 / 2), ∀ ρ, 0 < ρ → ρ < 1 / 2 → avg q γ x₀ ρ ≤ Cγ * ρ ^ (θ - 1)) →
      IsC1HolderLoc (min α (min β θ)) (ball 0 (1 / 2)) u ∧
      ∀ x ∈ ball (0 : E d) (1 / 64), ∀ y ∈ ball (0 : E d) (1 / 64),
        ‖∇ u x - ∇ u y‖ ≤ C * (Cα + Cα * Cγ + Cf +
          Cγ * lpNorm u ∞ (volume.restrict (ball 0 (3 / 4)))) * ‖x - y‖ ^ min α (min β θ) := by
  obtain ⟨ε, C, hε, hC, H⟩ := hWH Γ hΓ
  set D : ℝ := maxConst d ε * (2 ^ (1 / ε) * (C * (1 + 2 * 2 ^ (1 / p)) + 1) + 1) with hD
  have hm := maxConst_pos d ε
  have hD0 : 0 < D := by positivity
  refine ⟨8 * (16 * D * 16), by positivity, ?_⟩
  intro u γ f Cα Cf Cγ α β θ hCα hα hα1 hβ hθ hγ hγΓ hf hu hsc hfg hγg
  set μ := min α (min β θ)
  have hμ : 0 < μ := lt_min hα (lt_min hβ hθ)
  have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hα1
  have hω := isModulus_rpow hCα hα
  have h0half : (0 : E d) ∈ ball (0 : E d) (1 / 2) := mem_ball_self (by norm_num)
  have hq4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hCf : 0 ≤ Cf := nonneg_of_mul_nonneg_left
    ((avg_nonneg p f 0 (1 / 4)).trans (hfg 0 h0half (1 / 4) hq4 (by norm_num)))
    (Real.rpow_pos_of_pos hq4 _)
  have hCγ : 0 ≤ Cγ := nonneg_of_mul_nonneg_left
    ((avg_nonneg q γ 0 (1 / 4)).trans (hγg 0 h0half (1 / 4) hq4 (by norm_num)))
    (Real.rpow_pos_of_pos hq4 _)
  -- boundedness of `u` in `B_{3/4}`
  set U := lpNorm u ∞ (volume.restrict (ball (0 : E d) (3 / 4))) with hUdef
  have hU0 : 0 ≤ U := lpNorm_nonneg
  have hsub34 : closedBall (0 : E d) (3 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have huc : ContinuousOn u (ball (0 : E d) (3 / 4)) :=
    hu.1.mono (ball_subset_closedBall.trans hsub34)
  have hUmem : MemLp u ∞ (volume.restrict (ball (0 : E d) (3 / 4))) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) (3 / 4)).exists_bound_of_continuousOn
      (hu.1.mono hsub34)
    refine memLp_top_of_bound (huc.aestronglyMeasurable measurableSet_ball) M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      using hM y (ball_subset_closedBall hy)
  have hUle := abs_le_lpNorm_top huc hUmem
  -- sub-gradients
  have hex : ∀ y : E d, ∃ P : E d, y ∈ ball (0 : E d) 1 → ∀ x ∈ ball (0 : E d) 1,
      u y + ⟪P, x - y⟫ - ‖x - y‖ * (Cα * ‖x - y‖ ^ α) ≤ u x := fun y => by
    by_cases hy : y ∈ ball (0 : E d) 1
    · obtain ⟨P, hP⟩ := exists_subgradient isOpen_ball hsc hω hy
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose P hP using hex
  have hP' : ∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
      -(‖x - y‖ * (Cα * ‖x - y‖ ^ α)) ≤ u x - u y - ⟪P y, x - y⟫ := fun x hx y hy => by
    linarith [hP y hy x hx]
  have hPb : ∀ x ∈ ball (0 : E d) (1 / 2), ‖P x‖ ≤ 16 * U + Cα := fun x hx => by
    have hs : closedBall x (1 / 8) ⊆ ball (0 : E d) (3 / 4) := by
      intro y hy
      rw [mem_closedBall] at hy
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle y x 0]
    have h1 := norm_subgradient_le (ω := fun t => Cα * t ^ α) (r := 1 / 8) (by norm_num) hU0
      (hω.nonneg _ (by norm_num)) (hs.trans (ball_subset_closedBall.trans hsub34))
      (fun y hy => hUle y (hs hy)) (hP x (ball_subset_ball (by norm_num) hx))
    have h2 : Cα * (1 / 8 : ℝ) ^ α ≤ Cα :=
      mul_le_of_le_one_right hCα (Real.rpow_le_one (by norm_num) (by norm_num) hα.le)
    linarith
  set K : ℝ := Cα + Cα * Cγ + Cf + Cγ * U with hK
  have hK0 : 0 ≤ K := by positivity
  set L : ℝ := 16 * D * 16 * K with hL
  have hL0 : 0 ≤ L := by positivity
  have happ : AffineApprox (ball (0 : E d) (1 / 2)) (1 / 8) L μ u P := by
    intro x₀ hx₀ r hr hr8 x hx
    have hρ : 0 < 4 * r := by positivity
    have hρ2 : 4 * r < 1 / 2 := by linarith
    have hB : ball x₀ (4 * r) ⊆ ball (0 : E d) 1 := ball_subset_ball' (by
      rw [mem_ball] at hx₀; linarith)
    have h1 := one_scale (ε := ε) hp hpq hdq hε hC H hγ hγΓ hf hu hCα hα hP' hρ (by linarith) hB x
      (by convert hx using 2; ring)
    refine h1.trans ?_
    set ρ := 4 * r with hρdef
    have hρ1 : ρ ≤ 1 := by linarith
    set S := ρ ^ (1 + μ)
    have hS : 0 ≤ S := by positivity
    have hpow : ∀ s, μ ≤ s → ρ ^ (1 + s) ≤ S := fun s hs =>
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    have hsq : ∀ s : ℝ, ρ ^ 2 * ρ ^ (s - 1) = ρ ^ (1 + s) := fun s => by
      rw [← Real.rpow_natCast, ← Real.rpow_add hρ]; congr 1; push_cast; ring
    have t1 : Cα * ρ ^ (1 + α) ≤ Cα * S :=
      mul_le_mul_of_nonneg_left (hpow α (min_le_left _ _)) hCα
    have t2 : ρ ^ 2 * avg p f x₀ ρ ≤ Cf * S := by
      calc ρ ^ 2 * avg p f x₀ ρ ≤ ρ ^ 2 * (Cf * ρ ^ (β - 1)) :=
            mul_le_mul_of_nonneg_left (hfg x₀ hx₀ ρ hρ hρ2) (by positivity)
        _ = Cf * ρ ^ (1 + β) := by rw [← hsq]; ring
        _ ≤ Cf * S := mul_le_mul_of_nonneg_left
            (hpow β ((min_le_right _ _).trans (min_le_left _ _))) hCf
    have t3 : ρ ^ 2 * avg q γ x₀ ρ ≤ Cγ * S := by
      calc ρ ^ 2 * avg q γ x₀ ρ ≤ ρ ^ 2 * (Cγ * ρ ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left (hγg x₀ hx₀ ρ hρ hρ2) (by positivity)
        _ = Cγ * ρ ^ (1 + θ) := by rw [← hsq]; ring
        _ ≤ Cγ * S := mul_le_mul_of_nonneg_left
            (hpow θ ((min_le_right _ _).trans (min_le_right _ _))) hCγ
    have t4 : ‖P x₀‖ * (ρ ^ 2 * avg q γ x₀ ρ) ≤ (16 * U + Cα) * (Cγ * S) :=
      mul_le_mul (hPb x₀ hx₀) t3
        (mul_nonneg (by positivity) (avg_nonneg _ _ _ _)) (by positivity)
    set W := 16 * K * S with hW
    have w1 : Cα * ρ ^ (1 + α) ≤ W := by
      refine t1.trans ?_
      rw [hW]
      refine mul_le_mul_of_nonneg_right ?_ hS
      have : 0 ≤ Cα * Cγ := by positivity
      have : 0 ≤ Cγ * U := by positivity
      rw [hK]; linarith
    have w2 : ρ ^ 2 * avg p f x₀ ρ + ‖P x₀‖ * (ρ ^ 2 * avg q γ x₀ ρ) ≤ W := by
      refine (add_le_add t2 t4).trans ?_
      rw [hW, show Cf * S + (16 * U + Cα) * (Cγ * S) =
        (Cf + 16 * (Cγ * U) + Cα * Cγ) * S by ring]
      refine mul_le_mul_of_nonneg_right ?_ hS
      have : 0 ≤ Cα * Cγ := by positivity
      rw [hK]; linarith
    have hW0 : 0 ≤ W := by positivity
    have w3 : maxConst d ε * (2 ^ (1 / ε) * (C * (Cα * ρ ^ (1 + α) +
        2 * 2 ^ (1 / p) * (ρ ^ 2 * avg p f x₀ ρ + ‖P x₀‖ * (ρ ^ 2 * avg q γ x₀ ρ))) +
          Cα * ρ ^ (1 + α)) + Cα * ρ ^ (1 + α)) ≤ D * W := by
      calc _ ≤ maxConst d ε * (2 ^ (1 / ε) * (C * (W + 2 * 2 ^ (1 / p) * W) + W) + W) := by
            gcongr
        _ = D * W := by rw [hD]; ring
    refine w3.trans ?_
    have hS4 : S ≤ 16 * r ^ (1 + μ) := by
      simp only [S, hρdef]
      rw [Real.mul_rpow (by norm_num) hr.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (4 : ℝ) ^ (1 + μ) ≤ 4 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by norm_num
    calc D * W = D * (16 * K) * S := by rw [hW]; ring
      _ ≤ D * (16 * K) * (16 * r ^ (1 + μ)) := mul_le_mul_of_nonneg_left hS4 (by positivity)
      _ = L * r ^ (1 + μ) := by rw [hL]; ring
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨happ.isC1HolderLoc h8 hL0 hμ hPb, fun x hx y hy => ?_⟩
  have hs : ball (0 : E d) (1 / 64) ⊆ ball 0 (1 / 2) := ball_subset_ball (by norm_num)
  rw [(happ.hasGradientAt h8 hμ (hs hx)).gradient, (happ.hasGradientAt h8 hμ (hs hy)).gradient]
  have hxy : ‖x - y‖ < 1 / 8 := by
    rw [← dist_eq_norm]
    rw [mem_ball] at hx hy
    linarith [dist_triangle_right x y 0]
  refine (happ.holder hL0 hμ (hs hx) (hs hy) hxy).trans_eq ?_
  rw [hL]; ring

/-- **Theorem 2.** -/
theorem holder_gradient_of_growth {lam Lam p q : ℝ} (_hlam : 0 < lam) (_hLam : lam ≤ Lam)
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
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, H⟩ := regularity_of_unitHarnack hp0 (hpd.trans hdq).le hdq (hWH.unit hp0) hΓ
  refine ⟨C, hC, fun u γ f Cα Cf Cγ α β θ hCα hα hβ hθ hγ hγΓ hf hu hsc hg => ?_⟩
  obtain ⟨h1, h2⟩ := H u γ f Cα Cf Cγ α β θ hCα hα.1 hα.2 hβ.1 hθ.1 hγ hγΓ hf hu hsc
    (fun x₀ hx₀ ρ h0 h1 => (hg x₀ hx₀ ρ ⟨h0, h1⟩).1) (fun x₀ hx₀ ρ h0 h1 => (hg x₀ hx₀ ρ ⟨h0, h1⟩).2)
  refine ⟨h1, fun x hx y hy => (h2 x hx y hy).trans ?_⟩
  have hCγ : 0 ≤ Cγ := by
    have hq4 : (0 : ℝ) < 1 / 4 := by norm_num
    exact nonneg_of_mul_nonneg_left ((avg_nonneg q γ 0 (1 / 4)).trans
      (hg 0 (mem_ball_self (by norm_num)) (1 / 4) ⟨hq4, by norm_num⟩).2)
      (Real.rpow_pos_of_pos hq4 _)
  gcongr
  linarith

/-- **Theorem 3.** -/
theorem holder_gradient_of_supercritical {lam Lam p q : ℝ} (_hlam : 0 < lam) (_hLam : lam ≤ Lam)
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
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun u γ f Cα α _ hα _ _ _ _ _ _ => ⟨⟨fun x _ => ?_, fun K _ _ =>
      ⟨0, fun x _ y _ => ?_⟩⟩, fun x _ y _ => ?_⟩⟩
    · exact (hasFDerivAt_of_subsingleton u x).differentiableAt
    · simp [Subsingleton.elim x y]
    · rw [Subsingleton.elim x y, sub_self, norm_zero]
      have : 0 ≤ lpNorm u ∞ (volume.restrict (ball (0 : E 0) (3 / 4))) := lpNorm_nonneg
      positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := hd'.trans hpd
  have hq0 : 0 < q := hp0.trans_le hpq
  obtain ⟨C, hC, H⟩ := regularity_of_unitHarnack hp0 hpq (hpd.trans_le hpq)
    (hWH.unit hd hpd.le) hΓ
  set V := volume.real (ball (0 : E d) 1)
  have hV : 0 < V := volume_real_ball_pos (0 : E d) one_pos
  set A := V⁻¹ ^ (1 / p) * F with hA
  set B := V⁻¹ ^ (1 / q) * Γ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C * (1 + B + A), by positivity, ?_⟩
  intro u γ f Cα α hCα hα hγ hγΓ hf hfF hu hsc
  have hβ : 0 < 1 - d / p := sub_pos.2 ((div_lt_one hp0).2 hpd)
  have hθ : 1 - d / p ≤ 1 - d / q := by
    have := div_le_div_of_nonneg_left hd'.le hp0 hpq; linarith
  have hsub : ∀ x₀ ∈ ball (0 : E d) (1 / 2), ∀ ρ, ρ < 1 / 2 → ball x₀ ρ ⊆ ball (0 : E d) 1 :=
    fun x₀ hx₀ ρ hρ => ball_subset_ball' (by rw [mem_ball] at hx₀; linarith)
  obtain ⟨h1, h2⟩ := H u γ f Cα A B α (1 - d / p) (1 - d / q) hCα hα.1 hα.2 hβ
    (hβ.trans_le hθ) hγ hγΓ hf hu hsc
    (fun x₀ hx₀ ρ h0 h1 => (avg_le_lpNorm hp0 h0 (hsub x₀ hx₀ ρ h1) hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfF (by positivity)) (by positivity)))
    (fun x₀ hx₀ ρ h0 h1 => (avg_le_lpNorm hq0 h0 (hsub x₀ hx₀ ρ h1) hγ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγΓ (by positivity)) (by positivity)))
  rw [min_eq_left hθ] at h1 h2
  refine ⟨h1, fun x hx y hy => (h2 x hx y hy).trans ?_⟩
  set U := lpNorm u ∞ (volume.restrict (ball (0 : E d) (3 / 4)))
  have hU : 0 ≤ U := lpNorm_nonneg
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have : (1 + B + A) * (Cα + U + 1) - (Cα + Cα * B + A + B * U) =
      U + 1 + B + A * Cα + A * U := by ring
  have : 0 ≤ U + 1 + B + A * Cα + A * U := by positivity
  linarith

end GomesPimentel
