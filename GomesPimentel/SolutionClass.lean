module

public import GomesPimentel.Flipping

@[expose] public section

/-!
# Theorem 4: inclusion in the class of super-solutions
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace GomesPimentel

variable {d : ℕ}

/-- The quadratic form of a matrix on Euclidean space. -/
noncomputable abbrev quad (M : Matrix (Fin d) (Fin d) ℝ) (y : E d) : ℝ :=
  ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M y, y⟫

lemma quad_eq (M : Matrix (Fin d) (Fin d) ℝ) (y : E d) :
    quad M y = star (WithLp.ofLp y) ⬝ᵥ M.mulVec (WithLp.ofLp y) := by
  rw [quad, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.ofLp_toEuclideanCLM]

/-- Step 1 of the proof of Theorem 4: `-‖M⁻‖ |y|² ≤ My·y`. -/
lemma neg_norm_negPart_le_quad {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (y : E d) :
    -(‖M⁻‖ * ‖y‖ ^ 2) ≤ quad M y := by
  have h1 : quad M y = quad (M⁺) y - quad (M⁻) y := by
    conv_lhs => rw [← CFC.posPart_sub_negPart M hM]
    rw [quad, map_sub]
    exact inner_sub_left _ _ _
  have h2 : 0 ≤ quad (M⁺) y := by
    rw [quad_eq]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.posPart_nonneg M)).dotProduct_mulVec_nonneg _
  have h3 : quad (M⁻) y ≤ ‖M⁻‖ * ‖y‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have := (Matrix.toEuclideanCLM (𝕜 := ℝ) (M⁻)).le_opNorm y
    rw [← Matrix.l2_opNorm_toEuclideanCLM (M⁻), pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  linarith

/-- Lemma 4 of the paper, in the form that is needed: a quadratic form bounded above by `a|y|²`
has positive part of norm at most `a`. -/
lemma norm_posPart_le {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y : E d, quad M y ≤ a * ‖y‖ ^ 2) : ‖M⁺‖ ≤ a := by
  have hle : M ≤ algebraMap ℝ _ a := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_diagonal _).sub hM, fun v => ?_⟩
    have := h (WithLp.toLp 2 v)
    rw [quad_eq, EuclideanSpace.norm_sq_eq] at this
    have e : star v ⬝ᵥ ((algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) a - M).mulVec v) =
        a * (∑ i, v i ^ 2) - star v ⬝ᵥ M.mulVec v := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp [pow_two]
    rw [e]
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have hspec : ∀ x ∈ spectrum ℝ M, x ≤ a := (le_algebraMap_iff_spectrum_le (ha := hM)).1 hle
  rw [CFC.posPart_def]
  refine norm_cfcₙ_le fun x hx => ?_
  have hxa : x ≤ a := by
    rcases (quasispectrum_eq_spectrum_union_zero ℝ M ▸ hx : x ∈ spectrum ℝ M ∪ {0}) with h | h
    · exact hspec x h
    · rw [h]; exact ha
  rw [Real.norm_of_nonneg (posPart_nonneg x)]
  exact sup_le hxa ha

/-- `‖f‖_∞ + 1 ≤ ‖|f| + 1‖_∞` on a set of positive measure. -/
lemma lpNorm_top_add_one_le {f : E d → ℝ} {μ : Measure (E d)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hf : MemLp f ∞ μ) : lpNorm f ∞ μ + 1 ≤ lpNorm (fun x => |f x| + 1) ∞ μ := by
  have : (ae μ).NeBot := ae_neBot.2 hμ
  have hg : MemLp (fun x => |f x| + 1) ∞ μ := hf.abs.add (memLp_const 1)
  set L := lpNorm (fun x => |f x| + 1) ∞ μ
  have h1 : ∀ᵐ x ∂μ, |f x| ≤ L - 1 := by
    filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
    rw [Real.norm_of_nonneg (by positivity)] at hx
    linarith
  have h2 : lpNorm f ∞ μ ≤ L - 1 := by
    rw [lpNorm_exponent_top_eq_essSup hf]
    refine essSup_le_of_ae_le _ h1 ?_
    exact IsCoboundedUnder.of_frequently_ge (a := 0)
      (Eventually.of_forall fun x => norm_nonneg (f x)).frequently
  linarith

/-- **Theorem 4.** -/
theorem mem_superClass {C₁ ε : ℝ} {C₂ : ℝ → ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε)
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
  have hF := flipConst_pos (ε := ε) hC₁ (hC₂ ε hε)
  set C₀ := flipConst C₁ ε (C₂ ε)
  refine ⟨128 * C₀, by positivity, ?_⟩
  intro d z R u γ f hu _ hγ _ hf hWH hGMP
  refine ⟨hu, fun x₀ hx₀ b M hM htouch => ?_⟩
  have hR : 0 < R := pos_of_mem_ball hx₀
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  set μ := volume.restrict (ball z R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_ball_ne_top z R)
  have hμ : μ ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact volume_ball_ne_zero z hR
  set G := lpNorm γ ∞ μ
  set F := lpNorm f ∞ μ
  have hG : 0 ≤ G := lpNorm_nonneg
  have hF0 : 0 ≤ F := lpNorm_nonneg
  set m := ‖M⁻‖
  have hm : 0 ≤ m := norm_nonneg _
  have hfin : F + 1 ≤ lpNorm (fun x => |f x| + 1) ∞ μ := lpNorm_top_add_one_le hμ hf
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    (htouch.and (isOpen_ball.mem_nhds hx₀))
  -- subtract the tangent plane
  set a : ℝ := u x₀ - ⟪b, x₀⟫
  set w : E d → ℝ := fun x => u x - (a + ⟪b, x⟫) with hw
  have hw0 : w x₀ = 0 := by simp [hw, a]
  have hwc : ContinuousOn w (ball z R) :=
    hu.sub (Continuous.continuousOn (by fun_prop))
  have hwq : ∀ x ∈ ball x₀ δ, 1 / 2 * quad M (x - x₀) ≤ w x := fun x hx => by
    have := (hδs x hx).1
    rw [paraboloid, inner_sub_right b] at this
    simp only [hw, a, quad]
    linarith
  -- Step 2: flipping at every small scale
  have hflip : ∀ ρ, 0 < ρ → ρ ≤ δ → ∀ x ∈ ball x₀ (ρ / 4),
      |w x| ≤ C₀ * ((ρ / 2) ^ 2 + (G * ‖b‖ + F) * ρ ^ 2 + 1 / 2 * m * ρ ^ 2) := by
    intro ρ hρ hρδ
    have hsub : ball x₀ ρ ⊆ ball z R := fun x hx => (hδs x (ball_subset_ball hρδ hx)).2
    have hlow : ∀ x ∈ ball x₀ ρ, -(1 / 2 * m * ρ ^ 2) ≤ w x := fun x hx => by
      have h1 := hwq x (ball_subset_ball hρδ hx)
      have h2 := neg_norm_negPart_le_quad hMh (x - x₀)
      have h3 : ‖x - x₀‖ ^ 2 ≤ ρ ^ 2 := by
        rw [mem_ball, dist_eq_norm] at hx
        exact pow_le_pow_left₀ (norm_nonneg _) hx.le 2
      have h4 := mul_le_mul_of_nonneg_left h3 hm
      linarith
    exact flip_at_scale (σ := fun ρ => ρ ^ 2) (k := fun ρ => (G * ‖b‖ + F) * ρ ^ 2)
      (c := 1 / 2 * m * ρ ^ 2) hC₁ hε (hC₂ ε hε) hρ (by positivity) (by positivity)
      (by positivity) hsub hwc hw0 hlow
      (hWH a b _ (by positivity) x₀ ρ hρ hsub fun x hx => by linarith [hlow x hx]) (hGMP a b)
  -- Step 3: comparison of openings
  set T : ℝ := 1 + (G * ‖b‖ + F) + m
  have hT : 0 ≤ T := by positivity
  have hquad : ∀ y : E d, quad M y ≤ 128 * C₀ * T * ‖y‖ ^ 2 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp [quad]
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
    set t : ℝ := δ / (8 * ‖y‖) with ht
    have ht0 : 0 < t := by positivity
    have hty : ‖t • y‖ = δ / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]; field_simp
    have hx : x₀ + t • y ∈ ball x₀ (δ / 4) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hty]; linarith
    have h1 := hwq _ (ball_subset_ball (by linarith) hx)
    have h2 := (le_abs_self _).trans (hflip δ hδ le_rfl _ hx)
    rw [add_sub_cancel_left] at h1
    have h3 : quad M (t • y) = t ^ 2 * quad M y := by
      simp only [quad, map_smul, inner_smul_left, inner_smul_right]
      simp; ring
    rw [h3] at h1
    have hδt : δ ^ 2 = 64 * t ^ 2 * ‖y‖ ^ 2 := by rw [ht]; field_simp; norm_num
    have h4 : (δ / 2) ^ 2 + (G * ‖b‖ + F) * δ ^ 2 + 1 / 2 * m * δ ^ 2 ≤ T * δ ^ 2 := by
      have : 0 ≤ m * δ ^ 2 := by positivity
      simp only [T]; nlinarith [sq_nonneg δ]
    have h5 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hF.le))
    rw [hδt] at h5
    have ht2 : 0 < t ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ ht2
    linarith
  have := norm_posPart_le hMh (by positivity) hquad
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [T]; linarith

end GomesPimentel
