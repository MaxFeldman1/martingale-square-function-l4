import Mathlib
import P4.Full

open MeasureTheory ProbabilityTheory

namespace P4

noncomputable section

lemma exists_h (C : ℝ) (hC : C < (1 + Real.sqrt 2) ^ 2) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 4 ∧ C < (bb h / (1 + h) ^ 2) ^ 2 := by
  set f : ℝ → ℝ := fun h => ((1 + Real.sqrt (2 - dl h)) / (1 + h) ^ 2) ^ 2 with hf
  have hcont : ContinuousAt f 0 := by
    simp only [hf, dl]
    fun_prop (disch := norm_num)
  have hf0 : f 0 = (1 + Real.sqrt 2) ^ 2 := by simp [hf, dl]
  obtain ⟨δ', hδ', hd⟩ := Metric.continuousAt_iff.1 hcont ((1 + Real.sqrt 2) ^ 2 - C)
    (by linarith)
  refine ⟨min (δ' / 2) (1 / 8), by positivity, ?_, ?_⟩
  · have := min_le_right (δ' / 2) (1 / 8); linarith
  · have hlt : dist (min (δ' / 2) (1 / 8)) 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have := min_le_left (δ' / 2) (1 / 8); linarith
    have := hd hlt
    rw [Real.dist_eq, hf0] at this
    have h2 := (abs_lt.1 this).1
    have : f (min (δ' / 2) (1 / 8)) = (bb (min (δ' / 2) (1 / 8)) / (1 + min (δ' / 2) (1 / 8)) ^ 2) ^ 2 := rfl
    linarith

section Tail

variable {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4)
include hh0 hh1

lemma Et_eq (x0 : ℝ) (n : ℕ) (φ : ℝ × ℝ → ℝ) : Et h x0 n φ = (Mt h)^[n] φ (x0, 5) := by
  unfold Et Eop
  rw [Qop_tail]

lemma Et_t2_ge {x0 : ℝ} (hx : x0 ^ 2 = 1) (n : ℕ) :
    (bb h / (1 + h) ^ 2) ^ 2 * Et h x0 n (fun s => s.1 ^ 4) ≤ Et h x0 n (fun s => s.2 ^ 2) := by
  have hb := bb_gt_two hh0 hh1
  have ha : 0 ≤ bb h / (1 + h) ^ 2 := by positivity
  have := Emono hh0 hh1 hx n (φ := fun s => (bb h / (1 + h) ^ 2) ^ 2 * s.1 ^ 4)
    (ψ := fun s => s.2 ^ 2) (fun s hs => by
      have h3 := hs.2.2
      have h4 : 0 ≤ bb h / (1 + h) ^ 2 * s.1 ^ 2 := by positivity
      have := pow_le_pow_left₀ h4 h3 2
      calc (bb h / (1 + h) ^ 2) ^ 2 * s.1 ^ 4
          = (bb h / (1 + h) ^ 2 * s.1 ^ 2) ^ 2 := by ring
        _ ≤ s.2 ^ 2 := this)
  unfold Et at *
  rw [Eop_const_mul] at this
  exact this

lemma Et_x4_nonneg {x0 : ℝ} (hx : x0 ^ 2 = 1) (n : ℕ) : 0 ≤ Et h x0 n (fun s => s.1 ^ 4) := by
  have := Emono hh0 hh1 hx n (φ := fun _ => (0 : ℝ)) (ψ := fun s => s.1 ^ 4)
    (fun s _ => by positivity)
  rw [show Et h x0 n (fun _ => (0 : ℝ)) = 0 from Eop_const n 0] at this
  exact this

end Tail

/-- **Sharpness.** For every `C < (1+√2)²` there is a martingale on a finite probability space
(`Fin N → Bool` with a product of Bernoulli laws), with its prefix filtration, started at `0`,
such that `C · E X_N⁴ < E T_N²`. -/
theorem sharp (C : ℝ) (hC : C < (1 + Real.sqrt 2) ^ 2) :
    ∃ (N : ℕ) (q : Fin N → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      ∃ X : ℕ → (Fin N → Bool) → ℝ,
        Martingale X (Filt N) (PN q) ∧ X 0 = 0 ∧
          C * ∫ ω, X N ω ^ 4 ∂(PN q) < ∫ ω, Tq X N ω ^ 2 ∂(PN q) := by
  obtain ⟨h, hh0, hh1, hCa⟩ := exists_h C hC
  set a : ℝ := bb h / (1 + h) ^ 2 with ha
  set ε : ℝ := a ^ 2 - C with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨n, hn⟩ := F_unbounded hh0 hh1 (x0 := 1) (by norm_num) ((162 * C - 50) / ε)
  refine ⟨n + 2, fun i => pf h i.val, fun i => pf_mem hh0 hh1 i.val, Xr (finc h) (0, 0) (n + 2),
    martingale_Xr (pf_mem hh0 hh1) (finc_mean hh0) (n + 2), ?_, ?_⟩
  · funext ω; simp [Xr, Sf]
  · haveI := PN_prob (q := fun i : Fin (n + 2) => pf h i.val) (fun i => pf_mem hh0 hh1 i.val)
    have hp := pf_mem hh0 hh1
    have e1 : ∫ ω, Xr (finc h) (0, 0) (n + 2) (n + 2) ω ^ 4 ∂(PN fun i : Fin (n + 2) => pf h i.val)
        = Eop (finc h) (0, 0) (pf h) (n + 2) (fun s => s.1 ^ 4) := by
      rw [← integral_Sf hp (n + 2) (n + 2) le_rfl (fun s => s.1 ^ 4)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Xr_eq le_rfl]
    have e2 : ∫ ω, Tq (Xr (finc h) (0, 0) (n + 2)) (n + 2) ω ^ 2
        ∂(PN fun i : Fin (n + 2) => pf h i.val)
        = Eop (finc h) (0, 0) (pf h) (n + 2) (fun s => s.2 ^ 2) := by
      rw [← integral_Sf hp (n + 2) (n + 2) le_rfl (fun s => s.2 ^ 2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      show Tq (Xr (finc h) (0, 0) (n + 2)) (n + 2) ω ^ 2 =
        (Sf (finc h) (0, 0) (n + 2) (emb (n + 2) ω)).2 ^ 2
      rw [Tq_Xr (by simp) (n + 2) (n + 2) le_rfl ω]
    rw [e1, e2, Eop_full_formula hh0 hh1, Eop_full_formula hh0 hh1]
    have hm1 : ((1 : ℝ)) ^ 2 = 1 := by norm_num
    have hm2 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
    have F1 := Et_eq hh0 hh1 1 n (fun s : ℝ × ℝ => s.1 ^ 4)
    have F2 := Et_eq hh0 hh1 (-1) n (fun s : ℝ × ℝ => s.1 ^ 4)
    have G1 := Et_eq hh0 hh1 1 n (fun s : ℝ × ℝ => s.2 ^ 2)
    have G2 := Et_eq hh0 hh1 (-1) n (fun s : ℝ × ℝ => s.2 ^ 2)
    rw [← F1, ← F2, ← G1, ← G2]
    have g1 := Et_t2_ge hh0 hh1 hm1 n
    have g2 := Et_t2_ge hh0 hh1 hm2 n
    have f2 := Et_x4_nonneg hh0 hh1 hm2 n
    rw [div_lt_iff₀ hεpos] at hn
    norm_num
    nlinarith
end

end P4
