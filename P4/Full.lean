import Mathlib
import P4.Prop5
import P4.Proc2

open MeasureTheory ProbabilityTheory

namespace P4

noncomputable section

/-- the full increment rule: two fair initial steps, then the tail dynamics -/
def finc (h : ℝ) : ℕ → ℝ × ℝ → Bool → ℝ
  | 0, _, b => if b then 1 else -1
  | 1, s, b => s.1 * (if b then 2 else -2)
  | _ + 2, s, b => tinc h s b

def pf (h : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | _ + 2 => pt h

lemma pf_mem {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4) : ∀ j, 0 ≤ pf h j ∧ pf h j ≤ 1 := by
  intro j
  match j with
  | 0 => simp [pf]; norm_num
  | 1 => simp [pf]; norm_num
  | j + 2 => simpa [pf] using pt_mem hh0 hh1

lemma tinc_mean {h : ℝ} (hh0 : 0 < h) (s : ℝ × ℝ) :
    pt h * tinc h s true + (1 - pt h) * tinc h s false = 0 := by
  unfold tinc
  split_ifs
  · ring
  · simp only [eta, pt]
    have : (2 + h) ≠ 0 := by positivity
    field_simp
    ring

lemma finc_mean {h : ℝ} (hh0 : 0 < h) (j : ℕ) (s : ℝ × ℝ) :
    pf h j * finc h j s true + (1 - pf h j) * finc h j s false = 0 := by
  match j with
  | 0 => simp [pf, finc]; norm_num
  | 1 => simp [pf, finc]; ring
  | j + 2 => exact tinc_mean hh0 s

/-- full-process mean operator at step `j + 2` is the tail operator -/
lemma Mop_full_tail (h : ℝ) (j : ℕ) (φ : ℝ × ℝ → ℝ) :
    Mop (finc h) (pf h) (j + 2) φ = Mop (inc_t h) (p_t h) 0 φ := rfl

/-- the tail operator -/
def Mt (h : ℝ) : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := Mop (inc_t h) (p_t h) 0

lemma Qop_tail (h : ℝ) (n : ℕ) : ∀ φ, Qop (inc_t h) (p_t h) n φ = (Mt h)^[n] φ := by
  induction n with
  | zero => intro φ; rfl
  | succ n ih =>
    intro φ
    show Qop (inc_t h) (p_t h) n (Mop (inc_t h) (p_t h) n φ) = _
    rw [Function.iterate_succ_apply]
    exact ih _

lemma Qop_full (h : ℝ) (n : ℕ) :
    ∀ φ, Qop (finc h) (pf h) (n + 2) φ = Qop (finc h) (pf h) 2 ((Mt h)^[n] φ) := by
  induction n with
  | zero => intro φ; rfl
  | succ n ih =>
    intro φ
    show Qop (finc h) (pf h) (n + 2) (Mop (finc h) (pf h) (n + 2) φ) = _
    rw [Mop_full_tail, ih, Function.iterate_succ_apply]
    rfl

lemma Mt_frozen (h : ℝ) {s : ℝ × ℝ} (hs : s.2 ≤ bb h * s.1 ^ 2) (φ : ℝ × ℝ → ℝ) :
    Mt h φ s = φ s := Mop_t_frozen h hs 0 φ

lemma Mt_iter_frozen (h : ℝ) {s : ℝ × ℝ} (hs : s.2 ≤ bb h * s.1 ^ 2) (n : ℕ) :
    ∀ φ, (Mt h)^[n] φ s = φ s := by
  induction n with
  | zero => intro φ; rfl
  | succ n ih => intro φ; rw [Function.iterate_succ_apply]; rw [ih, Mt_frozen h hs]

lemma Eop_full_formula {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4) (n : ℕ) (φ : ℝ × ℝ → ℝ) :
    Eop (finc h) (0, 0) (pf h) (n + 2) φ =
      (φ (3, 5) + φ (-3, 5) + (Mt h)^[n] φ (-1, 5) + (Mt h)^[n] φ (1, 5)) / 4 := by
  have hb := bb_gt_two hh0 hh1
  have f3 : (5 : ℝ) ≤ bb h * (3 : ℝ) ^ 2 := by nlinarith
  have f3' : (5 : ℝ) ≤ bb h * (-3 : ℝ) ^ 2 := by nlinarith
  unfold Eop
  rw [Qop_full]
  have e1 : Qop (finc h) (pf h) 2 ((Mt h)^[n] φ) (0, 0) =
      Mop (finc h) (pf h) 0 (Mop (finc h) (pf h) 1 ((Mt h)^[n] φ)) (0, 0) := rfl
  rw [e1]
  simp only [Mop, stepf, finc, pf]
  norm_num
  have a1 := Mt_iter_frozen h (s := (3, 5)) f3 n φ
  have a2 := Mt_iter_frozen h (s := (-3, 5)) f3' n φ
  rw [a1, a2]
  ring

end

end P4
