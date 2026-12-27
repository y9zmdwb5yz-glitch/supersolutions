module

public import GomesPimentel.Flipping

@[expose] public section

/-!
# Weak derivatives: sums, products with smooth cut-offs, and affine changes of variables

These are the facts needed to show that `Lᵖ`-viscosity super-solutions are stable under the
subtraction of affine functions and under rescaling.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GomesPimentel

variable {d : ℕ}

/-- Integrable on compact subsets. -/
def LI (Ω : Set (E d)) (f : E d → ℝ) : Prop := ∀ K ⊆ Ω, IsCompact K → IntegrableOn f K

lemma MemLpLoc.li {p : ℝ} {Ω : Set (E d)} {f : E d → ℝ} (h : MemLpLoc p Ω f) : LI Ω f :=
  fun K hK hc => (h K hK hc).2

lemma ContinuousOn.li {Ω : Set (E d)} {f : E d → ℝ} (h : ContinuousOn f Ω) : LI Ω f :=
  fun _ hK hc => (h.mono hK).integrableOn_compact hc

/-- A smooth function with compact support in `Ω`. -/
structure IsTest (Ω : Set (E d)) (ψ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  compact : HasCompactSupport ψ
  supp : tsupport ψ ⊆ Ω

/-- Classical partial derivative. -/
noncomputable def pd (i : Fin d) (ψ : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ ψ x (EuclideanSpace.single i 1)

lemma IsTest.pd {Ω : Set (E d)} {ψ : E d → ℝ} (h : IsTest Ω ψ) (i : Fin d) :
    IsTest Ω (pd i ψ) where
  smooth := by
    have : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := h.smooth.fderiv_right (by simp)
    exact this.clm_apply contDiff_const
  compact := by
    have := h.compact.fderiv (𝕜 := ℝ)
    exact this.comp_left (g := fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)
  supp := by
    refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ (f := ψ)).trans h.supp)
    intro x hx hx'
    exact hx (by simp [GomesPimentel.pd, hx'])

lemma IsTest.mul {Ω : Set (E d)} {η ψ : E d → ℝ} (h : IsTest Ω η)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : IsTest Ω fun x => η x * ψ x where
  smooth := h.smooth.mul hψ
  compact := h.compact.mul_right
  supp := (tsupport_mul_subset_left).trans h.supp

/-- A locally integrable function times a compactly supported continuous one is integrable. -/
lemma LI.integrable_mul {Ω : Set (E d)} {f ψ : E d → ℝ} (hf : LI Ω f) (hψ : IsTest Ω ψ) :
    Integrable fun x => f x * ψ x := by
  have h := (hf _ hψ.supp hψ.compact).mul_continuousOn
    hψ.smooth.continuous.continuousOn hψ.compact
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  intro x hx
  exact subset_tsupport ψ (right_ne_zero_of_mul hx)

lemma isWeakPartialDeriv_iff {Ω : Set (E d)} {i : Fin d} {f g : E d → ℝ} :
    IsWeakPartialDeriv Ω i f g ↔
      ∀ ψ, IsTest Ω ψ → ∫ x, f x * pd i ψ x = -∫ x, g x * ψ x :=
  ⟨fun h ψ hψ => h ψ hψ.1 hψ.2 hψ.3, fun h ψ h1 h2 h3 => h ψ ⟨h1, h2, h3⟩⟩

lemma pd_mul {η ψ : E d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (i : Fin d) (x : E d) :
    pd i (fun x => η x * ψ x) x = η x * pd i ψ x + ψ x * pd i η x := by
  have h1 := (hη.differentiable (by simp)) x
  have h2 := (hψ.differentiable (by simp)) x
  simp only [pd]
  rw [fderiv_fun_mul h1 h2]
  simp

/-- Product rule for a weak derivative and a cut-off function. -/
lemma IsWeakPartialDeriv.cutoff {U Ω : Set (E d)} {i : Fin d} {f g η : E d → ℝ}
    (h : IsWeakPartialDeriv U i f g) (hf : LI U f) (hg : LI U g) (hη : IsTest U η) :
    IsWeakPartialDeriv Ω i (fun x => f x * η x) fun x => g x * η x + f x * pd i η x := by
  rw [isWeakPartialDeriv_iff] at h ⊢
  intro ψ hψ
  have h1 := h _ (hη.mul hψ.smooth)
  have i1 : Integrable fun x => f x * (η x * pd i ψ x) := hf.integrable_mul
    (hη.mul (hψ.pd i).smooth)
  have i2 : Integrable fun x => f x * (pd i η x * ψ x) := hf.integrable_mul
    ((hη.pd i).mul hψ.smooth)
  have i3 : Integrable fun x => g x * (η x * ψ x) := hg.integrable_mul (hη.mul hψ.smooth)
  have e1 : (fun x => f x * pd i (fun x => η x * ψ x) x) =
      fun x => f x * (η x * pd i ψ x) + f x * (pd i η x * ψ x) := by
    ext x; rw [pd_mul hη.smooth hψ.smooth]; ring
  rw [e1, integral_add i1 i2] at h1
  have e2 : (fun x => (g x * η x + f x * pd i η x) * ψ x) =
      fun x => g x * (η x * ψ x) + f x * (pd i η x * ψ x) := by ext x; ring
  have e3 : (fun x => f x * η x * pd i ψ x) = fun x => f x * (η x * pd i ψ x) := by ext x; ring
  rw [e2, e3, integral_add i3 i2]
  linarith

lemma IsWeakPartialDeriv.add {Ω : Set (E d)} {i : Fin d} {f g f' g' : E d → ℝ}
    (h : IsWeakPartialDeriv Ω i f g) (h' : IsWeakPartialDeriv Ω i f' g')
    (hf : LI Ω f) (hg : LI Ω g) (hf' : LI Ω f') (hg' : LI Ω g') :
    IsWeakPartialDeriv Ω i (fun x => f x + f' x) fun x => g x + g' x := by
  rw [isWeakPartialDeriv_iff] at h h' ⊢
  intro ψ hψ
  simp only [add_mul]
  rw [integral_add (hf.integrable_mul (hψ.pd i)) (hf'.integrable_mul (hψ.pd i)),
    integral_add (hg.integrable_mul hψ) (hg'.integrable_mul hψ), h ψ hψ, h' ψ hψ]
  ring

/-- Smooth functions are weakly differentiable. -/
lemma isWeakPartialDeriv_of_smooth {Ω : Set (E d)} (i : Fin d) {f : E d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsWeakPartialDeriv Ω i f (pd i f) := by
  rw [isWeakPartialDeriv_iff]
  intro ψ hψ
  have hfc : LI Ω f := ContinuousOn.li hf.continuous.continuousOn
  have hdc : LI Ω (pd i f) := ContinuousOn.li (Continuous.continuousOn (by
    have : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact (this.clm_apply contDiff_const).continuous))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hdc.integrable_mul hψ)
    (hfc.integrable_mul (hψ.pd i)) (hfc.integrable_mul hψ)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hψ.smooth.differentiable (by simp)) x)

/-! ### Affine changes of variables -/

/-- The homeomorphism `y ↦ x₀ + ρ y`. -/
noncomputable def scale (x₀ : E d) (ρ : ℝ) (hρ : 0 < ρ) : E d ≃ₜ E d :=
  (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft x₀)

@[simp] lemma scale_apply (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (y : E d) :
    scale x₀ ρ hρ y = x₀ + ρ • y := rfl

lemma scale_symm (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) :
    (scale x₀ ρ hρ).symm = scale (-(ρ⁻¹ • x₀)) ρ⁻¹ (inv_pos.2 hρ) := by
  ext1 x
  rw [Homeomorph.symm_apply_eq]
  simp only [scale_apply, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  abel

/-- The factor by which `scale x₀ ρ` changes the Lebesgue measure. -/
noncomputable def jac (d : ℕ) (ρ : ℝ) : ℝ≥0∞ := ENNReal.ofReal |(ρ ^ d)⁻¹|

lemma jac_ne_zero {ρ : ℝ} (hρ : 0 < ρ) : jac d ρ ≠ 0 := by
  rw [jac, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma jac_ne_top {ρ : ℝ} : jac d ρ ≠ ∞ := ENNReal.ofReal_ne_top

lemma map_scale (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (scale x₀ ρ hρ) volume = jac d ρ • volume := by
  have h1 : (scale x₀ ρ hρ : E d → E d) = (fun y => x₀ + y) ∘ fun y => ρ • y := rfl
  rw [h1, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul ρ),
    Measure.map_addHaar_smul volume hρ.ne',
    Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
    (measurePreserving_add_left volume x₀).map_eq, finrank_euclideanSpace_fin, jac]

lemma map_scale_restrict (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (s : Set (E d)) :
    Measure.map (scale x₀ ρ hρ) (volume.restrict (scale x₀ ρ hρ ⁻¹' s)) =
      jac d ρ • volume.restrict s := by
  rw [← (scale x₀ ρ hρ).measurableEmbedding.restrict_map, map_scale, Measure.restrict_smul]

lemma setIntegral_scale (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (s : Set (E d)) (g : E d → ℝ) :
    ∫ y in scale x₀ ρ hρ ⁻¹' s, g (scale x₀ ρ hρ y) = (jac d ρ).toReal * ∫ x in s, g x := by
  rw [← (scale x₀ ρ hρ).measurableEmbedding.integral_map, map_scale_restrict,
    integral_smul_measure, smul_eq_mul]

lemma integral_scale (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (g : E d → ℝ) :
    ∫ y, g (scale x₀ ρ hρ y) = (jac d ρ).toReal * ∫ x, g x := by
  simpa using setIntegral_scale x₀ hρ univ g

lemma preimage_scale_ball (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) :
    scale x₀ ρ hρ ⁻¹' ball x₀ (ρ * r) = ball 0 r := by
  ext y
  simp only [mem_preimage, scale_apply, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hρ.le, sub_zero]
  exact mul_lt_mul_iff_right₀ hρ

lemma preimage_symm_unit_ball (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) :
    (scale x₀ ρ hρ).symm ⁻¹' ball 0 1 = ball x₀ ρ := by
  have := preimage_scale_ball x₀ hρ 1
  rw [mul_one] at this
  rw [← this, ← preimage_comp]
  simp

lemma average_scale (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) (g : E d → ℝ) :
    ⨍ y in ball (0 : E d) r, g (x₀ + ρ • y) = ⨍ x in ball x₀ (ρ * r), g x := by
  have h1 := setIntegral_scale x₀ hρ (ball x₀ (ρ * r)) g
  have h2 := setIntegral_scale x₀ hρ (ball x₀ (ρ * r)) fun _ => 1
  rw [preimage_scale_ball] at h1 h2
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h2
  simp only [scale_apply] at h1
  have hj : (jac d ρ).toReal ≠ 0 := (ENNReal.toReal_pos (jac_ne_zero hρ) jac_ne_top).ne'
  rw [setAverage_eq, setAverage_eq, h1, h2, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp

lemma memLp_scale (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) {s : Set (E d)} {g : E d → ℝ} {p : ℝ≥0∞}
    (h : MemLp g p (volume.restrict s)) :
    MemLp (fun y => g (scale x₀ ρ hρ y)) p (volume.restrict (scale x₀ ρ hρ ⁻¹' s)) := by
  have h1 : MemLp g p (Measure.map (scale x₀ ρ hρ) (volume.restrict (scale x₀ ρ hρ ⁻¹' s))) := by
    rw [map_scale_restrict]; exact h.smul_measure jac_ne_top
  exact ((scale x₀ ρ hρ).measurableEmbedding.memLp_map_measure_iff).1 h1

lemma MemLpLoc.scale {p : ℝ} {U : Set (E d)} {g : E d → ℝ} (h : MemLpLoc p U g) (x₀ : E d)
    {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    MemLpLoc p (scale x₀ ρ hρ ⁻¹' U) fun y => c * g (scale x₀ ρ hρ y) := by
  intro K hK hc
  have hK' : GomesPimentel.scale x₀ ρ hρ '' K ⊆ U := image_subset_iff.2 hK
  have h1 := h _ hK' (hc.image (GomesPimentel.scale x₀ ρ hρ).continuous)
  have e : GomesPimentel.scale x₀ ρ hρ ⁻¹' (GomesPimentel.scale x₀ ρ hρ '' K) = K :=
    preimage_image_eq _ (GomesPimentel.scale x₀ ρ hρ).injective
  refine ⟨?_, ?_⟩
  · have := memLp_scale x₀ hρ h1.1
    rw [e] at this
    exact this.const_mul c
  · have := memLp_scale x₀ hρ (memLp_one_iff_integrable.2 h1.2)
    rw [e] at this
    exact (memLp_one_iff_integrable.1 this).const_mul c

lemma pd_comp_scale {ψ : E d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) (x₀ : E d) {ρ : ℝ}
    (hρ : 0 < ρ) (y : E d) :
    pd i (fun y => ψ (scale x₀ ρ hρ y)) y = ρ * pd i ψ (scale x₀ ρ hρ y) := by
  have h1 : HasFDerivAt (fun y => scale x₀ ρ hρ y) (ρ • ContinuousLinearMap.id ℝ (E d)) y := by
    simpa using ((hasFDerivAt_id y).const_smul ρ).const_add x₀
  have h2 := ((hψ.differentiable (by simp)) (scale x₀ ρ hρ y)).hasFDerivAt.comp y h1
  simp only [pd]
  rw [show (fun y => ψ (scale x₀ ρ hρ y)) = ψ ∘ fun y => scale x₀ ρ hρ y from rfl, h2.fderiv]
  simp

lemma IsTest.scale {U : Set (E d)} {ψ : E d → ℝ} (h : IsTest U ψ) (x₀ : E d) {ρ : ℝ}
    (hρ : 0 < ρ) : IsTest (scale x₀ ρ hρ ⁻¹' U) fun y => ψ (scale x₀ ρ hρ y) where
  smooth := h.smooth.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
  compact := h.compact.comp_homeomorph (GomesPimentel.scale x₀ ρ hρ)
  supp := by
    have : tsupport (fun y => ψ (GomesPimentel.scale x₀ ρ hρ y)) =
        GomesPimentel.scale x₀ ρ hρ ⁻¹' tsupport ψ :=
      tsupport_comp_eq_preimage ψ (GomesPimentel.scale x₀ ρ hρ)
    rw [this]
    exact preimage_mono h.supp

lemma IsWeakPartialDeriv.scale {U : Set (E d)} {i : Fin d} {f g : E d → ℝ}
    (h : IsWeakPartialDeriv U i f g) (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) :
    IsWeakPartialDeriv (scale x₀ ρ hρ ⁻¹' U) i (fun y => f (scale x₀ ρ hρ y))
      fun y => ρ * g (scale x₀ ρ hρ y) := by
  rw [isWeakPartialDeriv_iff] at h ⊢
  intro ψ hψ
  set T := GomesPimentel.scale x₀ ρ hρ with hT
  have hψ' : IsTest U fun x => ψ (T.symm x) := by
    have := hψ.scale (-(ρ⁻¹ • x₀)) (inv_pos.2 hρ)
    rw [← scale_symm x₀ hρ, ← hT, ← preimage_comp] at this
    simpa using this
  have h1 := h _ hψ'
  have e1 : ∀ x, pd i (fun x => ψ (T.symm x)) x = ρ⁻¹ * pd i ψ (T.symm x) := fun x => by
    rw [hT, scale_symm x₀ hρ]; exact pd_comp_scale hψ.smooth i _ _ x
  have e2 := integral_scale x₀ hρ fun x => f x * (ρ⁻¹ * pd i ψ (T.symm x))
  have e3 := integral_scale x₀ hρ fun x => g x * ψ (T.symm x)
  simp only [← hT, Homeomorph.symm_apply_apply] at e2 e3
  simp only [e1] at h1
  have e4 : ∫ y, f (T y) * pd i ψ y = ρ * ∫ y, f (T y) * (ρ⁻¹ * pd i ψ y) := by
    rw [← integral_const_mul]; congr 1; ext y; field_simp
  have e5 : ∫ y, ρ * g (T y) * ψ y = ρ * ∫ y, g (T y) * ψ y := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  rw [e4, e5, e2, e3, h1]; ring

/-! ### Products with cut-offs and local integrability -/

lemma memLp_mul_test {U : Set (E d)} {g η : E d → ℝ} {p : ℝ≥0∞} (hη : IsTest U η)
    (h : MemLp g p (volume.restrict (tsupport η))) : MemLp (fun x => g x * η x) p volume := by
  obtain ⟨C, hC⟩ := hη.compact.exists_bound_of_continuous hη.smooth.continuous
  have h1 : MemLp (fun x => g x * η x) p (volume.restrict (tsupport η)) := by
    refine h.of_le_mul (c := C)
      (h.aestronglyMeasurable.mul hη.smooth.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  rw [← memLp_indicator_iff_restrict (isClosed_tsupport η).measurableSet.nullMeasurableSet] at h1
  convert h1 using 1
  ext x
  by_cases hx : x ∈ tsupport η
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]

lemma MemLpLoc.mul_test {p : ℝ} {U Ω : Set (E d)} {g η : E d → ℝ} (h : MemLpLoc p U g)
    (hη : IsTest U η) : MemLpLoc p Ω fun x => g x * η x := fun K _ _ =>
  ⟨(memLp_mul_test hη (h _ hη.supp hη.compact).1).restrict K,
    (memLp_one_iff_integrable.1 (memLp_mul_test hη
      (memLp_one_iff_integrable.2 (h _ hη.supp hη.compact).2))).integrableOn⟩

lemma MemLpLoc.add {p : ℝ} {Ω : Set (E d)} {g g' : E d → ℝ} (h : MemLpLoc p Ω g)
    (h' : MemLpLoc p Ω g') : MemLpLoc p Ω fun x => g x + g' x := fun K hK hc =>
  ⟨(h K hK hc).1.add (h' K hK hc).1, (h K hK hc).2.add (h' K hK hc).2⟩

lemma memLpLoc_of_continuousOn {p : ℝ} {Ω : Set (E d)} {g : E d → ℝ} (h : ContinuousOn g Ω) :
    MemLpLoc p Ω g := fun K hK hc => by
  refine ⟨?_, (h.mono hK).integrableOn_compact hc⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (h.mono hK)
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  refine MemLp.of_bound ((h.mono hK).aestronglyMeasurable hc.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using hC x hx

lemma continuous_mul_test {U : Set (E d)} (hU : IsOpen U) {g η : E d → ℝ} (h : ContinuousOn g U)
    (hη : IsTest U η) : Continuous fun x => g x * η x := by
  refine continuous_of_tsupport fun x hx => ?_
  have hx' : x ∈ U := hη.supp (tsupport_mul_subset_right hx)
  exact (h.continuousAt (hU.mem_nhds hx')).mul hη.smooth.continuous.continuousAt

end GomesPimentel
