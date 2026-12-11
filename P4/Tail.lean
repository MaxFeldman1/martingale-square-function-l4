import Mathlib
import P4.Poly
import P4.Gen

open MeasureTheory ProbabilityTheory

namespace P4

noncomputable section

def dl (h : ℝ) : ℝ := 2 * h * (2 + h) / (2 + 2 * h + h ^ 2)
def kk (h : ℝ) : ℝ := 2 * ((1 + h) ^ 4 - 1) / (2 + h)
def bb (h : ℝ) : ℝ := 1 + Real.sqrt (2 - dl h)
def pt (h : ℝ) : ℝ := 2 / (2 + h)
def eta (h : ℝ) : Bool → ℝ
  | true => h
  | false => -2

/-- tail increment: frozen if `t ≤ b x²`, else multiply by `η`. -/
def tinc (h : ℝ) (s : ℝ × ℝ) (b : Bool) : ℝ := if s.2 ≤ bb h * s.1 ^ 2 then 0 else s.1 * eta h b

def inc_t (h : ℝ) : ℕ → ℝ × ℝ → Bool → ℝ := fun _ => tinc h
def p_t (h : ℝ) : ℕ → ℝ := fun _ => pt h

def VV (h : ℝ) (s : ℝ × ℝ) : ℝ := U s.1 s.2 + dl h * s.1 ^ 4
def indA (h : ℝ) (s : ℝ × ℝ) : ℝ := if bb h * s.1 ^ 2 < s.2 then 1 else 0

section Alg

variable {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4)
include hh0 hh1

lemma dl_pos : 0 < dl h := by
  unfold dl; positivity

lemma dl_lt_one : dl h < 1 := by
  unfold dl
  rw [div_lt_one (by positivity)]
  nlinarith

lemma kk_pos : 0 < kk h := by
  unfold kk
  have : 1 < (1 + h) ^ 4 := by
    have : 1 < 1 + h := by linarith
    exact one_lt_pow₀ this (by norm_num)
  apply div_pos <;> nlinarith

lemma pt_mem : 0 ≤ pt h ∧ pt h ≤ 1 := by
  unfold pt
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

lemma sqrt_lt : Real.sqrt (2 - dl h) < 2 := by
  have := dl_pos hh0 hh1
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith

lemma one_lt_sqrt : 1 < Real.sqrt (2 - dl h) := by
  have := dl_lt_one hh0 hh1
  rw [Real.lt_sqrt (by norm_num)]; nlinarith

lemma bb_lt_five : bb h < 5 := by
  have := sqrt_lt hh0 hh1; unfold bb; linarith

lemma bb_gt_two : 2 < bb h := by
  have := one_lt_sqrt hh0 hh1; unfold bb; linarith

lemma bb_prod : (1 - Real.sqrt (2 - dl h)) * bb h = dl h - 1 := by
  have := dl_pos hh0 hh1
  have h2 : Real.sqrt (2 - dl h) ^ 2 = 2 - dl h := Real.sq_sqrt (by have := dl_lt_one hh0 hh1; linarith)
  unfold bb; nlinarith

end Alg

lemma stepf_frozen (h : ℝ) {s : ℝ × ℝ} (hs : s.2 ≤ bb h * s.1 ^ 2) (j : ℕ) (b : Bool) :
    stepf (inc_t h) j s b = s := by
  ext <;> simp [stepf, inc_t, tinc, hs]

lemma stepf_true (h : ℝ) {s : ℝ × ℝ} (hs : ¬ s.2 ≤ bb h * s.1 ^ 2) (j : ℕ) :
    stepf (inc_t h) j s true = (s.1 + s.1 * h, s.2 + (s.1 * h) ^ 2) := by
  simp [stepf, inc_t, tinc, hs, eta]

lemma stepf_false (h : ℝ) {s : ℝ × ℝ} (hs : ¬ s.2 ≤ bb h * s.1 ^ 2) (j : ℕ) :
    stepf (inc_t h) j s false = (s.1 + s.1 * (-2), s.2 + (s.1 * (-2)) ^ 2) := by
  simp [stepf, inc_t, tinc, hs, eta]

lemma Mop_t (h : ℝ) (j : ℕ) (φ : ℝ × ℝ → ℝ) (s : ℝ × ℝ) :
    Mop (inc_t h) (p_t h) j φ s =
      pt h * φ (stepf (inc_t h) j s true) + (1 - pt h) * φ (stepf (inc_t h) j s false) := rfl

lemma Mop_t_frozen (h : ℝ) {s : ℝ × ℝ} (hs : s.2 ≤ bb h * s.1 ^ 2) (j : ℕ)
    (φ : ℝ × ℝ → ℝ) : Mop (inc_t h) (p_t h) j φ s = φ s := by
  rw [Mop_t, stepf_frozen h hs, stepf_frozen h hs]; ring

section Alg2

variable {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4)
include hh0 hh1

lemma M_VV (j : ℕ) : Mop (inc_t h) (p_t h) j (VV h) = VV h := by
  funext s
  by_cases hs : s.2 ≤ bb h * s.1 ^ 2
  · exact Mop_t_frozen h hs j _
  · rw [Mop_t, stepf_true h hs, stepf_false h hs]
    simp only [VV, U, dl, pt]
    have h1 : (2 + h) ≠ 0 := by positivity
    have h2 : (2 + 2 * h + h ^ 2) ≠ 0 := by positivity
    field_simp
    ring

lemma M_x4 (j : ℕ) :
    Mop (inc_t h) (p_t h) j (fun s => s.1 ^ 4) =
      fun s => s.1 ^ 4 + kk h * (indA h s * s.1 ^ 4) := by
  funext s
  by_cases hs : s.2 ≤ bb h * s.1 ^ 2
  · rw [Mop_t_frozen h hs]
    have : indA h s = 0 := by simp [indA, not_lt.2 hs]
    simp [this]
  · have hi : indA h s = 1 := by simp [indA, not_le.1 hs]
    rw [Mop_t, stepf_true h hs, stepf_false h hs, hi]
    simp only [kk, pt]
    have h1 : (2 + h) ≠ 0 := by positivity
    field_simp
    ring

/-- the invariant of reachable states -/
def Inv (h : ℝ) (s : ℝ × ℝ) : Prop :=
  1 ≤ s.1 ^ 2 ∧ 0 ≤ s.2 ∧ (bb h / (1 + h) ^ 2) * s.1 ^ 2 ≤ s.2

lemma Inv_step (j : ℕ) (s : ℝ × ℝ) (b : Bool) (hs : Inv h s) :
    Inv h (stepf (inc_t h) j s b) := by
  by_cases hf : s.2 ≤ bb h * s.1 ^ 2
  · rw [stepf_frozen h hf]; exact hs
  · have hact : bb h * s.1 ^ 2 < s.2 := not_le.1 hf
    obtain ⟨h1, h2, h3⟩ := hs
    have hb2 := bb_gt_two hh0 hh1
    have hp1 : 0 < (1 + h) ^ 2 := by positivity
    have hab : bb h / (1 + h) ^ 2 ≤ bb h := by
      rw [div_le_iff₀ hp1]; nlinarith [sq_nonneg h, mul_pos hh0 hh0]
    cases b
    · rw [stepf_false h hf]
      refine ⟨?_, ?_, ?_⟩
      · simp only; nlinarith
      · simp only; nlinarith [sq_nonneg (s.1 * (-2))]
      · simp only
        have : bb h / (1 + h) ^ 2 * (s.1 + s.1 * (-2)) ^ 2 ≤ bb h * s.1 ^ 2 := by
          have : (s.1 + s.1 * (-2)) ^ 2 = s.1 ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        nlinarith [sq_nonneg (s.1 * (-2))]
    · rw [stepf_true h hf]
      refine ⟨?_, ?_, ?_⟩
      · simp only
        have : (s.1 + s.1 * h) ^ 2 = (1 + h) ^ 2 * s.1 ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg h, mul_pos hh0 hh0]
      · simp only; nlinarith [sq_nonneg (s.1 * h)]
      · simp only
        have : (s.1 + s.1 * h) ^ 2 = (1 + h) ^ 2 * s.1 ^ 2 := by ring
        rw [this, ← mul_assoc, div_mul_cancel₀ _ hp1.ne']
        nlinarith [sq_nonneg (s.1 * h)]

lemma VV_le (s : ℝ × ℝ) (ht : 0 ≤ s.2) : VV h s ≤ s.2 ^ 2 := by
  have := dl_lt_one hh0 hh1
  simp only [VV, U]
  nlinarith [mul_nonneg ht (sq_nonneg s.1), pow_two_nonneg (s.1 ^ 2)]

lemma VV_ge (s : ℝ × ℝ) : s.2 ^ 2 / 2 - 3 * s.1 ^ 4 ≤ VV h s := by
  have := dl_pos hh0 hh1
  simp only [VV, U]
  nlinarith [sq_nonneg (s.2 - 2 * s.1 ^ 2), pow_two_nonneg (s.1 ^ 2)]

lemma VV_frozen (s : ℝ × ℝ) (ht : 0 ≤ s.2) (hs : s.2 ≤ bb h * s.1 ^ 2) : VV h s ≤ 0 := by
  have hprod := bb_prod hh0 hh1
  have hsq : Real.sqrt (2 - dl h) ^ 2 = 2 - dl h :=
    Real.sq_sqrt (by have := dl_lt_one hh0 hh1; linarith)
  have hs1 := one_lt_sqrt hh0 hh1
  have e : VV h s = (s.2 - bb h * s.1 ^ 2) * (s.2 - (1 - Real.sqrt (2 - dl h)) * s.1 ^ 2) := by
    simp only [VV, U, bb]
    linear_combination s.1 ^ 4 * hsq
  rw [e]
  apply mul_nonpos_of_nonpos_of_nonneg
  · linarith
  · nlinarith [sq_nonneg s.1]

end Alg2

end

end P4
