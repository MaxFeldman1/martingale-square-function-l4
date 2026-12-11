import Mathlib
import TauCeti.Probability.Martingale.Basic
import P4.Poly

open MeasureTheory

namespace P4

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The square function `T_n = X_0² + ∑_{j<n} (X_{j+1}-X_j)²`. -/
noncomputable def Tq (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  X 0 ω ^ 2 + ∑ j ∈ Finset.range n, (X (j + 1) ω - X j ω) ^ 2

lemma integrable_fourth {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω => f ω ^ 4) μ := by
  have := hf.integrable_norm_pow (p := 4) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

lemma sq_memLp_two {f : Ω → ℝ} (hf : MemLp f 4 μ) : MemLp (fun ω => f ω ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (f := fun ω => f ω ^ 2)
    (hf.aestronglyMeasurable.pow 2)).2 ?_
  refine (integrable_fourth hf).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [← pow_mul]

lemma mul_memLp_two {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω => f ω * g ω) 2 μ := by
  refine (memLp_two_iff_integrable_sq (f := fun ω => f ω * g ω)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).2 ?_
  have h1 := integrable_fourth hf
  have h2 := integrable_fourth hg
  refine ((h1.add h2).mono' ?_ ?_)
  · exact ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2)
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2), sq_nonneg (f ω), sq_nonneg (g ω),
      sq_nonneg (f ω * g ω), sq_nonneg (f ω ^ 2), sq_nonneg (g ω ^ 2)]

lemma integrable_mul_of_two {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  refine ((h1.add h2).mono' ?_ ?_)
  · exact hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f ω + g ω), sq_nonneg (f ω - g ω)]

section Main

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

lemma Tq_succ (X : ℕ → Ω → ℝ) (j : ℕ) :
    Tq X (j + 1) = fun ω => Tq X j ω + (X (j + 1) ω - X j ω) ^ 2 := by
  funext ω; simp [Tq, Finset.sum_range_succ, add_assoc]

lemma Tq_zero (X : ℕ → Ω → ℝ) : Tq X 0 = fun ω => X 0 ω ^ 2 := by
  funext ω; simp [Tq]

lemma Tq_stronglyMeasurable (hX : Martingale X ℱ μ) (j : ℕ) :
    StronglyMeasurable[ℱ j] (Tq X j) := by
  induction j with
  | zero =>
    rw [Tq_zero]
    exact ((hX.stronglyMeasurable 0).pow 2)
  | succ j ih =>
    rw [Tq_succ]
    have h1 : StronglyMeasurable[ℱ (j + 1)] (Tq X j) := ih.mono (ℱ.mono (Nat.le_succ j))
    have h2 : StronglyMeasurable[ℱ (j + 1)] (X j) :=
      (hX.stronglyMeasurable j).mono (ℱ.mono (Nat.le_succ j))
    exact h1.add (((hX.stronglyMeasurable (j + 1)).sub h2).pow 2)

lemma Tq_memLp (hX : Martingale X ℱ μ) {n : ℕ} (hn : MemLp (X n) 4 μ) :
    ∀ j ≤ n, MemLp (Tq X j) 2 μ := by
  have hL : ∀ j ≤ n, MemLp (X j) 4 μ := fun j hj => hX.memLp_of_le hj (by norm_num) hn
  intro j
  induction j with
  | zero => intro _; rw [Tq_zero]; exact sq_memLp_two (hL 0 (Nat.zero_le _))
  | succ j ih =>
    intro hj
    rw [Tq_succ]
    exact (ih (by omega)).add (sq_memLp_two ((hL (j + 1) hj).sub (hL j (by omega))))

lemma U_integrable {x t : Ω → ℝ} (hx : MemLp x 4 μ) (ht : MemLp t 2 μ) :
    Integrable (fun ω => U (x ω) (t ω)) μ := by
  have h1 := ht.integrable_sq
  have h2 := integrable_mul_of_two ht (sq_memLp_two hx)
  have h3 := integrable_fourth hx
  have := (h1.sub (h2.const_mul 2)).sub h3
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [U, Pi.sub_apply]; ring

theorem upper_bound (hX : Martingale X ℱ μ) (n : ℕ) (hn : MemLp (X n) 4 μ) :
    ∫ ω, Tq X n ω ^ 2 ∂μ ≤ (1 + Real.sqrt 2) ^ 2 * ∫ ω, X n ω ^ 4 ∂μ := by
  have hL : ∀ j ≤ n, MemLp (X j) 4 μ := fun j hj => hX.memLp_of_le hj (by norm_num) hn
  have hT := Tq_memLp hX hn
  -- one step
  have step : ∀ j < n, ∫ ω, U (X (j + 1) ω) (Tq X (j + 1) ω) ∂μ ≤
      ∫ ω, U (X j ω) (Tq X j ω) ∂μ := by
    intro j hj
    have hLj := hL j hj.le
    have hLj1 := hL (j + 1) hj
    have hd : MemLp (fun ω => X (j + 1) ω - X j ω) 4 μ := hLj1.sub hLj
    have hTj := hT j hj.le
    -- the linear term
    have hYd : Integrable (fun ω => (X j ω * (Tq X j ω + X j ω ^ 2)) *
        (X (j + 1) ω - X j ω)) μ := by
      have := integrable_mul_of_two (mul_memLp_two hLj hd) (hTj.add (sq_memLp_two hLj))
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]; ring
    have hdint : Integrable (fun ω => X (j + 1) ω - X j ω) μ := (hX.integrable (j + 1)).sub (hX.integrable j)
    have hYm : StronglyMeasurable[ℱ j] (fun ω => X j ω * (Tq X j ω + X j ω ^ 2)) :=
      (hX.stronglyMeasurable j).mul ((Tq_stronglyMeasurable hX j).add ((hX.stronglyMeasurable j).pow 2))
    have hzero : ∫ ω, (X j ω * (Tq X j ω + X j ω ^ 2)) * (X (j + 1) ω - X j ω) ∂μ = 0 := by
      have h1 := condExp_mul_of_aestronglyMeasurable_left (m := ℱ j) (μ := μ)
        hYm.aestronglyMeasurable hYd hdint
      have h2 : μ[(fun ω => X (j + 1) ω - X j ω) | ℱ j] =ᵐ[μ] 0 := by
        have := hX.condExp_sub_ae_eq (s := j) (t := j) (u := j + 1) le_rfl (Nat.le_succ j)
        filter_upwards [this] with ω hω
        simp only [Pi.sub_apply, sub_self] at hω
        exact hω
      have h3 : ∫ ω, ((fun ω => X j ω * (Tq X j ω + X j ω ^ 2)) *
          (fun ω => X (j + 1) ω - X j ω)) ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le j) (μ := μ)
          (f := (fun ω => X j ω * (Tq X j ω + X j ω ^ 2)) * (fun ω => X (j + 1) ω - X j ω))]
        have : ∀ᵐ ω ∂μ, (μ[(fun ω => X j ω * (Tq X j ω + X j ω ^ 2)) *
            (fun ω => X (j + 1) ω - X j ω) | ℱ j]) ω = 0 := by
          filter_upwards [h1, h2] with ω a b
          rw [a]; simp [b]
        rw [integral_congr_ae this]; simp
      simpa using h3
    have hUj := U_integrable hLj hTj
    have hUj1 := U_integrable hLj1 (hT (j + 1) hj)
    have hR : Integrable (fun ω => U (X j ω) (Tq X j ω) -
        4 * ((X j ω * (Tq X j ω + X j ω ^ 2)) * (X (j + 1) ω - X j ω))) μ :=
      hUj.sub (hYd.const_mul 4)
    calc ∫ ω, U (X (j + 1) ω) (Tq X (j + 1) ω) ∂μ
        ≤ ∫ ω, (U (X j ω) (Tq X j ω) -
          4 * ((X j ω * (Tq X j ω + X j ω ^ 2)) * (X (j + 1) ω - X j ω))) ∂μ := by
          refine integral_mono hUj1 hR fun ω => ?_
          have := U_step (X j ω) (Tq X j ω) (X (j + 1) ω - X j ω)
          have e : Tq X (j + 1) ω = Tq X j ω + (X (j + 1) ω - X j ω) ^ 2 := by
            rw [Tq_succ]
          rw [e]
          have e2 : X j ω + (X (j + 1) ω - X j ω) = X (j + 1) ω := by ring
          rw [e2] at this
          nlinarith [sq_nonneg ((X (j + 1) ω - X j ω) * (2 * X j ω + (X (j + 1) ω - X j ω)))]
      _ = ∫ ω, U (X j ω) (Tq X j ω) ∂μ - 4 * 0 := by
          rw [integral_sub hUj (hYd.const_mul 4), integral_const_mul, hzero]
      _ = _ := by ring
  have chain : ∀ j ≤ n, ∫ ω, U (X j ω) (Tq X j ω) ∂μ ≤ ∫ ω, U (X 0 ω) (Tq X 0 ω) ∂μ := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact (step j hj).trans (ih (by omega))
  have h0 : ∫ ω, U (X 0 ω) (Tq X 0 ω) ∂μ ≤ 0 := by
    have : ∀ ω, U (X 0 ω) (Tq X 0 ω) = -2 * X 0 ω ^ 4 := by
      intro ω; rw [Tq_zero]; simp only [U]; ring
    simp_rw [this]
    rw [integral_const_mul]
    have : 0 ≤ ∫ ω, X 0 ω ^ 4 ∂μ := integral_nonneg fun ω => by positivity
    linarith
  have hEU : ∫ ω, U (X n ω) (Tq X n ω) ∂μ ≤ 0 := (chain n le_rfl).trans h0
  have hUn := U_integrable hn (hT n le_rfl)
  have hT2 := (hT n le_rfl).integrable_sq
  have hX4 := integrable_fourth hn
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have pw : ∀ ω, Tq X n ω ^ 2 - (1 + Real.sqrt 2) ^ 2 * X n ω ^ 4 ≤
      (1 + 1 / Real.sqrt 2) * U (X n ω) (Tq X n ω) := by
    intro ω
    have := U_sq_identity (X n ω) (Tq X n ω)
    have h : 0 ≤ (Tq X n ω - (1 + Real.sqrt 2) * X n ω ^ 2) ^ 2 / Real.sqrt 2 := by positivity
    linarith
  have : ∫ ω, (Tq X n ω ^ 2 - (1 + Real.sqrt 2) ^ 2 * X n ω ^ 4) ∂μ ≤
      ∫ ω, (1 + 1 / Real.sqrt 2) * U (X n ω) (Tq X n ω) ∂μ :=
    integral_mono (hT2.sub (hX4.const_mul _)) (hUn.const_mul (1 + 1 / Real.sqrt 2)) pw
  rw [integral_sub hT2 (hX4.const_mul _), integral_const_mul, integral_const_mul] at this
  have h5 : 0 ≤ 1 + 1 / Real.sqrt 2 := by positivity
  nlinarith [mul_nonneg h5 (neg_nonneg.2 hEU)]

end Main

end P4
