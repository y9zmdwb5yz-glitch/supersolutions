module

public import GomesPimentel.WeakCalculus

@[expose] public section

/-!
# Stability of `Lᵖ`-viscosity super-solutions

Super-solutions remain super-solutions, with a modified right-hand side, after subtracting an affine
function and after rescaling a ball `B_ρ(x₀)` to the unit ball.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GomesPimentel

variable {d : ℕ}

/-- The essential lower limit is non-positive iff the function is frequently (in the sense of
`𝓝 x₀ ⊓ ae`) below every positive level. -/
lemma liminf_le_zero_iff {F : Filter (E d)} {g : E d → ℝ} :
    liminf (fun x => (g x : EReal)) F ≤ 0 ↔ ∀ η > 0, ∃ᶠ x in F, g x < η := by
  constructor
  · intro h η hη
    have : liminf (fun x => (g x : EReal)) F < (η : EReal) := h.trans_lt (by exact_mod_cast hη)
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) this).mono fun x hx => by
      exact_mod_cast hx
  · intro h
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨η, hη0, hηc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hη : 0 < η := by exact_mod_cast hη0
    refine lt_of_le_of_lt ?_ hηc
    exact liminf_le_of_frequently_le ((h η hη).mono fun x hx => by exact_mod_cast hx.le)
      (by isBoundedDefault)

lemma pucciInf_smul (lam Lam : ℝ) {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin d) (Fin d) ℝ) :
    pucciInf lam Lam (c • M) = c * pucciInf lam Lam M := by
  simp only [pucciInf, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact (Real.mul_iInf_of_nonneg hc _).symm

lemma pd_affine (a : ℝ) (b : E d) (i : Fin d) (x : E d) :
    pd i (fun x => a + ⟪b, x⟫) x = b i := by
  have : HasFDerivAt (fun x : E d => a + ⟪b, x⟫) (innerSL ℝ b) x :=
    ((innerSL ℝ b).hasFDerivAt).const_add a
  rw [pd, this.fderiv]
  simp [EuclideanSpace.inner_single_right]

lemma contDiff_affine (a : ℝ) (b : E d) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : E d => a + ⟪b, x⟫ :=
  contDiff_const.add (contDiff_const.inner ℝ contDiff_id)

/-- Subtracting an affine function: `u ∈ S̄(γ,f)` implies `u - ℓ ∈ S̄(γ, f + |Dℓ||γ|)`. -/
lemma IsLpSupersolution.sub_affine {lam Lam p : ℝ} {γ f : E d → ℝ} {Ω : Set (E d)}
    {u : E d → ℝ} (h : IsLpSupersolution lam Lam p γ f Ω u) (a : ℝ) (b : E d) :
    IsLpSupersolution lam Lam p γ (fun x => f x + ‖b‖ * |γ x|) Ω
      fun x => u x - (a + ⟪b, x⟫) := by
  have hℓ := contDiff_affine a b
  refine ⟨h.1.sub hℓ.continuous.continuousOn, fun φ G H hφ x₀ hx₀ hmin => ?_⟩
  have hℓw : ∀ i, IsWeakPartialDeriv Ω i (fun x => a + ⟪b, x⟫) fun _ => b i := fun i => by
    have := isWeakPartialDeriv_of_smooth (Ω := Ω) i hℓ
    rwa [show pd i (fun x : E d => a + ⟪b, x⟫) = fun _ => b i from
      funext fun x => pd_affine a b i x] at this
  have hc : ∀ i, MemLpLoc p Ω fun _ => b i := fun i =>
    memLpLoc_of_continuousOn continuousOn_const
  have hW : IsW2pLoc p Ω (fun x => φ x + (a + ⟪b, x⟫)) (fun x => G x + b) H := by
    refine ⟨hφ.1.add hℓ.continuous.continuousOn, fun i => ?_, hφ.3, fun i => ?_, fun i j => ?_⟩
    · exact (hφ.2 i).add (hc i)
    · exact (hφ.4 i).add (hℓw i) (ContinuousOn.li hφ.1) (hφ.2 i).li
        (ContinuousOn.li hℓ.continuous.continuousOn) (hc i).li
    · have h0 : IsWeakPartialDeriv Ω j (fun _ : E d => b i) fun _ => 0 := by
        have := isWeakPartialDeriv_of_smooth (Ω := Ω) j (contDiff_const (c := b i))
        rwa [show pd j (fun _ : E d => b i) = fun _ => 0 from
          funext fun x => by simp [pd]] at this
      have := (hφ.5 i j).add h0 (hφ.2 i).li (hφ.3 i j).li (hc i).li
        (ContinuousOn.li continuousOn_const)
      simpa using this
  have hmin' : IsLocalMin (fun x => u x - (φ x + (a + ⟪b, x⟫))) x₀ := by
    convert hmin using 2; ring
  refine le_trans (liminf_le_liminf (Eventually.of_forall fun x => ?_)) (h.2 _ _ _ hW x₀ hx₀ hmin')
  have h1 : ‖G x + b‖ ≤ ‖G x‖ + ‖b‖ := norm_add_le _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (γ x))
  exact_mod_cast (by linarith : pucciInf lam Lam (H x) - |γ x| * ‖G x‖ - (f x + ‖b‖ * |γ x|) ≤
    pucciInf lam Lam (H x) - |γ x| * ‖G x + b‖ - f x)

/-- The inverse rescaling respects neighbourhoods and null sets. -/
lemma tendsto_scale_symm (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (y₀ : E d) :
    Tendsto (scale x₀ ρ hρ).symm (𝓝 (scale x₀ ρ hρ y₀) ⊓ ae volume) (𝓝 y₀ ⊓ ae volume) := by
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · have := (scale x₀ ρ hρ).symm.continuous.tendsto (scale x₀ ρ hρ y₀)
    rw [Homeomorph.symm_apply_apply] at this
    exact this.mono_left inf_le_left
  · have hq : QuasiMeasurePreserving (scale x₀ ρ hρ).symm volume volume := by
      refine ⟨(scale x₀ ρ hρ).symm.continuous.measurable.aemeasurable, ?_⟩
      rw [scale_symm, map_scale]
      exact Measure.smul_absolutelyContinuous
    exact (QuasiMeasurePreserving.tendsto_ae hq).mono_left inf_le_right

/-- Localisation: test functions on a ball around the contact point suffice. If `u` is a
super-solution in `Ω` and `φ ∈ W^{2,p}_loc(U)` with `U ⊆ Ω` open touches `u` at `x₀ ∈ U`, then the
differential inequality holds for `φ`. -/
lemma IsLpSupersolution.of_local {lam Lam p : ℝ} {γ f : E d → ℝ} {Ω U : Set (E d)}
    {u : E d → ℝ} (h : IsLpSupersolution lam Lam p γ f Ω u) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {φ : E d → ℝ} {G : E d → E d} {H : E d → Matrix (Fin d) (Fin d) ℝ}
    (hφ : IsW2pLoc p U φ G H) {x₀ : E d} (hx₀ : x₀ ∈ U)
    (hmin : IsLocalMin (fun x => u x - φ x) x₀) :
    liminf (fun x => ((pucciInf lam Lam (H x) - |γ x| * ‖G x‖ - f x : ℝ) : EReal))
      (𝓝 x₀ ⊓ ae volume) ≤ 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let B : ContDiffBump x₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set η : E d → ℝ := fun x => B x
  have hη : IsTest U η := by
    refine ⟨B.contDiff, B.hasCompactSupport, ?_⟩
    rw [B.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrU
  have hη1 : ∀ᶠ x in 𝓝 x₀, η x = 1 := B.eventuallyEq_one
  set G' : E d → E d := fun x => η x • G x + φ x • (WithLp.toLp 2 fun i => pd i η x) with hG'
  set H' : E d → Matrix (Fin d) (Fin d) ℝ := fun x => Matrix.of fun i j =>
    (H x i j * η x + G x i * pd j η x) + (G x j * pd i η x + φ x * pd j (pd i η) x) with hH'
  have hφc := memLpLoc_of_continuousOn (p := p) hφ.1
  have eG : ∀ i, (fun x => G' x i) = fun x => G x i * η x + φ x * pd i η x := fun i => by
    ext x; simp [hG', mul_comm]
  have hW : IsW2pLoc p Ω (fun x => φ x * η x) G' H' := by
    refine ⟨(continuous_mul_test hU hφ.1 hη).continuousOn, fun i => ?_, fun i j => ?_, fun i => ?_,
      fun i j => ?_⟩
    · rw [eG]
      exact ((hφ.2 i).mul_test hη).add (hφc.mul_test (hη.pd i))
    · exact (((hφ.3 i j).mul_test hη).add ((hφ.2 i).mul_test (hη.pd j))).add
        (((hφ.2 j).mul_test (hη.pd i)).add (hφc.mul_test ((hη.pd i).pd j)))
    · rw [eG]
      exact (hφ.4 i).cutoff hφc.li (hφ.2 i).li hη
    · rw [eG]
      exact ((hφ.5 i j).cutoff (hφ.2 i).li (hφ.3 i j).li hη).add
        ((hφ.4 j).cutoff hφc.li (hφ.2 j).li (hη.pd i))
        ((hφ.2 i).mul_test hη).li
        (((hφ.3 i j).mul_test hη).add ((hφ.2 i).mul_test (hη.pd j))).li
        (hφc.mul_test (hη.pd i)).li
        (((hφ.2 j).mul_test (hη.pd i)).add (hφc.mul_test ((hη.pd i).pd j))).li
  have hmin' : IsLocalMin (fun x => u x - φ x * η x) x₀ := by
    have h1 : η x₀ = 1 := hη1.self_of_nhds
    filter_upwards [hmin, hη1] with x hx h2
    simpa [h1, h2] using hx
  have hev : ∀ᶠ x in 𝓝 x₀, G' x = G x ∧ H' x = H x := by
    have hz : ∀ i, ∀ᶠ x in 𝓝 x₀, pd i η x = 0 := fun i => by
      filter_upwards [eventually_eventually_nhds.2 hη1] with x hx
      have : η =ᶠ[𝓝 x] fun _ => 1 := hx
      rw [pd, this.fderiv_eq]; simp
    have hz2 : ∀ i j, ∀ᶠ x in 𝓝 x₀, pd j (pd i η) x = 0 := fun i j => by
      filter_upwards [eventually_eventually_nhds.2 (hz i)] with x hx
      have : pd i η =ᶠ[𝓝 x] fun _ => 0 := hx
      rw [pd, this.fderiv_eq]; simp
    filter_upwards [hη1, eventually_all.2 hz, eventually_all.2 fun i => eventually_all.2 (hz2 i)]
      with x h1 h2 h3
    constructor
    · ext i; simp [hG', h1, h2]
    · ext i j; simp [hH', h1, h2, h3]
  have := h.2 _ _ _ hW x₀ (hUΩ hx₀) hmin'
  rwa [liminf_congr (v := fun x =>
    ((pucciInf lam Lam (H x) - |γ x| * ‖G x‖ - f x : ℝ) : EReal))] at this
  filter_upwards [hev.filter_mono inf_le_left] with x hx
  rw [hx.1, hx.2]

/-- Rescaling `B_ρ(x₀)` to `B₁`. -/
lemma IsLpSupersolution.rescale {lam Lam p : ℝ} {γ f : E d → ℝ} {Ω : Set (E d)}
    {u : E d → ℝ} (h : IsLpSupersolution lam Lam p γ f Ω u) {x₀ : E d} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ball x₀ ρ ⊆ Ω) :
    IsLpSupersolution lam Lam p (fun y => ρ * γ (x₀ + ρ • y)) (fun y => ρ ^ 2 * f (x₀ + ρ • y))
      (ball 0 1) fun y => u (x₀ + ρ • y) := by
  set T := scale x₀ ρ hρ with hT
  have hTB : T ⁻¹' ball x₀ ρ = ball 0 1 := by
    have := preimage_scale_ball x₀ hρ 1
    rwa [mul_one] at this
  have hSB : T.symm ⁻¹' ball 0 1 = ball x₀ ρ := preimage_symm_unit_ball x₀ hρ
  refine ⟨?_, fun φ G H hφ y₀ hy₀ hmin => ?_⟩
  · have : MapsTo T (ball 0 1) (ball x₀ ρ) := fun y hy => by
      rw [← hTB] at hy; exact hy
    exact (h.1.mono hB).comp T.continuous.continuousOn this
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  set φ' : E d → ℝ := fun x => φ (T.symm x)
  set G' : E d → E d := fun x => ρ⁻¹ • G (T.symm x)
  set H' : E d → Matrix (Fin d) (Fin d) ℝ := fun x => (ρ⁻¹ ^ 2) • H (T.symm x)
  have hW : IsW2pLoc p (ball x₀ ρ) φ' G' H' := by
    have e := scale_symm x₀ hρ
    refine ⟨?_, fun i => ?_, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
    · refine hφ.1.comp T.symm.continuous.continuousOn fun x hx => ?_
      rw [← hSB] at hx; exact hx
    · have := (hφ.2 i).scale (-(ρ⁻¹ • x₀)) hρ' ρ⁻¹
      rw [← e, ← hT, hSB] at this
      exact this
    · have := (hφ.3 i j).scale (-(ρ⁻¹ • x₀)) hρ' (ρ⁻¹ ^ 2)
      rw [← e, ← hT, hSB] at this
      exact this
    · have := (hφ.4 i).scale (-(ρ⁻¹ • x₀)) hρ'
      rw [← e, ← hT, hSB] at this
      exact this
    · have := (hφ.5 i j).scale (-(ρ⁻¹ • x₀)) hρ'
      rw [← e, ← hT, hSB] at this
      rw [isWeakPartialDeriv_iff] at this ⊢
      intro ψ hψ
      have h1 := this ψ hψ
      have e1 : ∫ x, G' x i * pd j ψ x = ρ⁻¹ * ∫ x, G (T.symm x) i * pd j ψ x := by
        rw [← integral_const_mul]; congr 1; ext x; simp [G']; ring
      have e2 : ∫ x, H' x i j * ψ x = ρ⁻¹ * ∫ x, ρ⁻¹ * H (T.symm x) i j * ψ x := by
        rw [← integral_const_mul]; congr 1; ext x; simp [H']; ring
      rw [e1, e2, h1]; ring
  have hx₀ : T y₀ ∈ ball x₀ ρ := by rw [← hTB] at hy₀; exact hy₀
  have hmin' : IsLocalMin (fun x => u x - φ' x) (T y₀) := by
    have h1 : Tendsto T.symm (𝓝 (T y₀)) (𝓝 y₀) := by
      have := T.symm.continuous.tendsto (T y₀)
      rwa [Homeomorph.symm_apply_apply] at this
    filter_upwards [h1.eventually hmin] with x hx
    have h2 : x₀ + ρ • T.symm x = x := T.apply_symm_apply x
    rw [h2] at hx
    change u (T y₀) - φ (T.symm (T y₀)) ≤ u x - φ (T.symm x)
    rw [T.symm_apply_apply]
    exact hx
  have key := h.of_local isOpen_ball hB hW hx₀ hmin'
  rw [liminf_le_zero_iff] at key ⊢
  intro η hη
  have k := key (ρ⁻¹ ^ 2 * η) (by positivity)
  intro hcon
  refine k ?_
  filter_upwards [(tendsto_scale_symm x₀ hρ y₀).eventually hcon] with x hx hlt
  refine hx ?_
  rw [← hT]
  have h2 : x₀ + ρ • T.symm x = x := T.apply_symm_apply x
  rw [h2, abs_mul, abs_of_pos hρ]
  simp only [H', G'] at hlt
  rw [pucciInf_smul _ _ (by positivity), norm_smul, Real.norm_of_nonneg hρ'.le] at hlt
  have h3 := mul_lt_mul_of_pos_left hlt (show 0 < ρ ^ 2 by positivity)
  have h4 : ρ ^ 2 * (ρ⁻¹ ^ 2 * η) = η := by field_simp
  rw [h4] at h3
  refine lt_of_eq_of_lt ?_ h3
  field_simp

end GomesPimentel
