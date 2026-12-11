import Mathlib
import P4.Gen
import P4.Tail

open MeasureTheory ProbabilityTheory

namespace P4

noncomputable section

section Generic

variable {inc : ℕ → ℝ × ℝ → Bool → ℝ} {s0 : ℝ × ℝ} {p : ℕ → ℝ}

lemma Eop_mono (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (Inv : ℝ × ℝ → Prop)
    (hInv : ∀ j s b, Inv s → Inv (stepf inc j s b)) (h0 : Inv s0) (n : ℕ)
    {φ ψ : ℝ × ℝ → ℝ} (h : ∀ s, Inv s → φ s ≤ ψ s) :
    Eop inc s0 p n φ ≤ Eop inc s0 p n ψ :=
  Eop_mono_on hp Inv hInv n s0 h0 φ ψ h

/-- Path-level comparison, using that the second coordinate is nondecreasing. -/
lemma step3 (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hs0 : 0 ≤ s0.2) {m n : ℕ} (hmn : m ≤ n)
    {B : ℝ} (hB : ∀ ω : ℕ → Bool, (Sf inc s0 m ω).2 ^ 2 ≤ B)
    (ind : ℝ × ℝ → ℝ) (hind0 : ∀ s, 0 ≤ ind s) (hind1 : ∀ s, ind s ≤ 1) :
    Eop inc s0 p n (fun s => ind s * s.2 ^ 2) ≤
      Eop inc s0 p n (fun s => s.2 ^ 2) - Eop inc s0 p m (fun s => s.2 ^ 2) +
        B * Eop inc s0 p n ind := by
  haveI := PN_prob (q := fun i : Fin n => p i.val) (fun i => hp i.val)
  rw [← integral_Sf hp n n le_rfl, ← integral_Sf hp n n le_rfl,
    ← integral_Sf hp n m hmn, ← integral_Sf hp n n le_rfl]
  rw [← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun ω => ?_
  simp only
  have h1 := Sf_snd_mono (inc := inc) (s0 := s0) m (emb n ω) n hmn
  have h2 := Sf_snd_nonneg (inc := inc) (s0 := s0) hs0 m (emb n ω)
  have h3 := hB (emb n ω)
  have h4 := hind0 (Sf inc s0 n (emb n ω))
  have h5 := hind1 (Sf inc s0 n (emb n ω))
  have h6 : (Sf inc s0 m (emb n ω)).2 ^ 2 ≤ (Sf inc s0 n (emb n ω)).2 ^ 2 := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6),
    mul_nonneg h4 (sub_nonneg.2 h3)]

end Generic

lemma mono_sup_approx (u : ℕ → ℝ) (hm : Monotone u) (hb : BddAbove (Set.range u)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N0, ∀ n ≥ N0, (⨆ i, u i) - ε < u n ∧ u n ≤ ⨆ i, u i := by
  obtain ⟨N0, hN0⟩ := exists_lt_of_lt_ciSup (show (⨆ i, u i) - ε < ⨆ i, u i by linarith)
  exact ⟨N0, fun n hn => ⟨lt_of_lt_of_le hN0 (hm hn), le_ciSup hb n⟩⟩

lemma indA_nonneg {h : ℝ} (s : ℝ × ℝ) : 0 ≤ indA h s := by unfold indA; split_ifs <;> norm_num
lemma indA_le_one {h : ℝ} (s : ℝ × ℝ) : indA h s ≤ 1 := by unfold indA; split_ifs <;> norm_num

section Tail

variable {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4)
include hh0 hh1

/-- expectation along the tail process started at `(x0, 5)` -/
def Et (h x0 : ℝ) (n : ℕ) (φ : ℝ × ℝ → ℝ) : ℝ := Eop (inc_t h) (x0, 5) (p_t h) n φ

lemma hp_t : ∀ j, 0 ≤ p_t h j ∧ p_t h j ≤ 1 := fun _ => pt_mem hh0 hh1

lemma Inv0 {x0 : ℝ} (hx : x0 ^ 2 = 1) : Inv h (x0, 5) := by
  have h5 := bb_lt_five hh0 hh1
  have hp1 : 0 < (1 + h) ^ 2 := by positivity
  refine ⟨by simp [hx], by norm_num, ?_⟩
  simp only [hx, mul_one]
  have hb2 := bb_gt_two hh0 hh1
  rw [div_le_iff₀ hp1]
  nlinarith [sq_nonneg h]

lemma Emono {x0 : ℝ} (hx : x0 ^ 2 = 1) (n : ℕ) {φ ψ : ℝ × ℝ → ℝ}
    (hφψ : ∀ s, Inv h s → φ s ≤ ψ s) : Et h x0 n φ ≤ Et h x0 n ψ :=
  Eop_mono (hp_t hh0 hh1) (Inv h) (fun j s b hs => Inv_step hh0 hh1 j s b hs)
    (Inv0 hh0 hh1 hx) n hφψ

theorem F_unbounded {x0 : ℝ} (hx : x0 ^ 2 = 1) (K : ℝ) :
    ∃ n, K < Et h x0 n (fun s => s.1 ^ 4) := by
  by_contra hcon
  push_neg at hcon
  have hp := hp_t hh0 hh1
  have hδ := dl_pos hh0 hh1
  have hk := kk_pos hh0 hh1
  set V0 : ℝ := VV h (x0, 5) with hV0def
  have hx4 : x0 ^ 4 = 1 := by rw [show x0 ^ 4 = (x0 ^ 2) ^ 2 by ring, hx]; norm_num
  have hV0 : V0 = 14 + dl h := by
    simp only [hV0def, VV, U]
    rw [hx4, hx]; ring
  have hV0pos : 0 < V0 := by rw [hV0]; linarith
  -- invariance of V
  have hEV : ∀ n, Et h x0 n (VV h) = V0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold Et at *
      rw [Eop_succ, M_VV hh0 hh1 n]; exact ih
  set W : ℕ → ℝ := fun n => Et h x0 n (fun s => indA h s * s.1 ^ 4) with hWdef
  set F : ℕ → ℝ := fun n => Et h x0 n (fun s => s.1 ^ 4) with hFdef
  set G : ℕ → ℝ := fun n => Et h x0 n (fun s => s.2 ^ 2) with hGdef
  set P : ℕ → ℝ := fun n => Et h x0 n (indA h) with hPdef
  set Y : ℕ → ℝ := fun n => Et h x0 n (fun s => indA h s * s.2 ^ 2) with hYdef
  have hFs : ∀ n, F (n + 1) = F n + kk h * W n := by
    intro n
    simp only [hFdef, hWdef, Et]
    rw [Eop_succ, M_x4 hh0 hh1 n]
    rw [Eop_add n (fun s => s.1 ^ 4) (fun s => kk h * (indA h s * s.1 ^ 4)),
      Eop_const_mul n (kk h) (fun s => indA h s * s.1 ^ 4)]
  have hW0 : ∀ n, 0 ≤ W n := by
    intro n
    have := Emono hh0 hh1 hx n (φ := fun _ => (0 : ℝ)) (ψ := fun s => indA h s * s.1 ^ 4)
      (fun s _ => mul_nonneg (indA_nonneg s) (by positivity))
    rw [show Et h x0 n (fun _ => (0 : ℝ)) = 0 from Eop_const n 0] at this
    exact this
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n => by
    rw [hFs n]; nlinarith [mul_nonneg hk.le (hW0 n)]
  have hPW : ∀ n, P n ≤ W n := fun n =>
    Emono hh0 hh1 hx n fun s hs => by
      have h1 := hs.1
      have h2 := indA_nonneg (h := h) s
      have : 1 ≤ s.1 ^ 4 := by nlinarith
      nlinarith
  have hP0 : ∀ n, 0 ≤ P n := by
    intro n
    have := Emono hh0 hh1 hx n (φ := fun _ => (0 : ℝ)) (ψ := indA h)
      (fun s _ => indA_nonneg s)
    rw [show Et h x0 n (fun _ => (0 : ℝ)) = 0 from Eop_const n 0] at this
    exact this
  -- G monotone
  have hGs : ∀ n, G n ≤ G (n + 1) := by
    intro n
    simp only [hGdef, Et]
    rw [Eop_succ]
    refine Emono hh0 hh1 hx n (φ := fun s => s.2 ^ 2)
      (ψ := Mop (inc_t h) (p_t h) n (fun s => s.2 ^ 2)) (fun s hs => ?_)
    by_cases hf : s.2 ≤ bb h * s.1 ^ 2
    · rw [Mop_t_frozen h hf]
    · rw [Mop_t, stepf_true h hf, stepf_false h hf]
      have h0 := (pt_mem hh0 hh1).1
      have h1 : 0 ≤ 1 - pt h := by linarith [(pt_mem hh0 hh1).2]
      have ht := hs.2.1
      have hA : s.2 ^ 2 ≤ (s.2 + (s.1 * h) ^ 2) ^ 2 := by nlinarith [sq_nonneg (s.1 * h)]
      have hB : s.2 ^ 2 ≤ (s.2 + (s.1 * (-2)) ^ 2) ^ 2 := by nlinarith [sq_nonneg (s.1 * (-2))]
      simp only
      nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hB h1]
  have hGmono : Monotone G := monotone_nat_of_le_succ hGs
  -- G bounded
  have hGb : ∀ n, G n ≤ 2 * (V0 + 3 * K) := by
    intro n
    have h1 : Et h x0 n (fun s => (1 / 2) * s.2 ^ 2 + (-3) * s.1 ^ 4) ≤ Et h x0 n (VV h) :=
      Emono hh0 hh1 hx n fun s _ => by
        have := VV_ge hh0 hh1 s; linarith
    have h2 : Et h x0 n (fun s => (1 / 2) * s.2 ^ 2 + (-3) * s.1 ^ 4) =
        (1 / 2) * G n + (-3) * F n := by
      simp only [Et, hGdef, hFdef]
      rw [Eop_add n (fun s => (1 / 2) * s.2 ^ 2) (fun s => (-3) * s.1 ^ 4),
        Eop_const_mul n (1 / 2) (fun s => s.2 ^ 2), Eop_const_mul n (-3) (fun s => s.1 ^ 4)]
    rw [hEV n, h2] at h1
    have := hcon n
    simp only [hFdef] at *
    nlinarith
  -- lower bound for Y
  have hVY : ∀ n, V0 ≤ Y n := by
    intro n
    rw [← hEV n]
    refine Emono hh0 hh1 hx n fun s hs => ?_
    by_cases hf : s.2 ≤ bb h * s.1 ^ 2
    · have := VV_frozen hh0 hh1 s hs.2.1 hf
      have hi : indA h s = 0 := by simp [indA, not_lt.2 hf]
      rw [hi]; simpa using this
    · have hi : indA h s = 1 := by simp [indA, not_le.1 hf]
      rw [hi, one_mul]
      exact VV_le hh0 hh1 s hs.2.1
  -- the main contradiction
  have hGbdd : BddAbove (Set.range G) := ⟨2 * (V0 + 3 * K), by rintro _ ⟨n, rfl⟩; exact hGb n⟩
  have hFbdd : BddAbove (Set.range F) := ⟨K, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
  obtain ⟨m, hm⟩ := mono_sup_approx G hGmono hGbdd (ε := V0 / 2) (by linarith)
  have hm' := (hm m le_rfl).1
  obtain ⟨B, hB0, hB⟩ := Sf_bound (inc := inc_t h) (s0 := (x0, 5)) m
  set η : ℝ := kk h * V0 / (2 * (B + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := mono_sup_approx F hFmono hFbdd hηpos
  set n := max m N0 with hn
  have hmn : m ≤ n := le_max_left _ _
  have hnN : N0 ≤ n := le_max_right _ _
  have h3 := step3 (inc := inc_t h) (s0 := (x0, 5)) (p := p_t h) hp (by norm_num) hmn hB
    (indA h) indA_nonneg indA_le_one
  have h4 : Y n ≤ G n - G m + B * P n := h3
  have hFn := (hN0 n hnN).1
  have hFn1 := (hN0 (n + 1) (by omega)).2
  have hWn : kk h * W n < η := by
    have := hFs n; linarith
  have hPn : B * P n ≤ B * W n := mul_le_mul_of_nonneg_left (hPW n) hB0
  have hBp : 0 < B + 1 := by linarith
  have hη' : η = kk h * (V0 / (2 * (B + 1))) := by rw [hη]; ring
  have hW' : W n < V0 / (2 * (B + 1)) :=
    lt_of_mul_lt_mul_left (by rw [← hη']; exact hWn) hk.le
  have hBW : B * W n < V0 / 2 := by
    have h5 : B * W n ≤ B * (V0 / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hW'.le hB0
    have h6 : B * (V0 / (2 * (B + 1))) = V0 / 2 * (B / (B + 1)) := by
      field_simp
    have h7 : B / (B + 1) < 1 := (div_lt_one hBp).2 (by linarith)
    have h8 : V0 / 2 * (B / (B + 1)) < V0 / 2 := mul_lt_of_lt_one_right (by linarith) h7
    linarith
  have hGn := (hm n hmn).2
  have hVn := hVY n
  linarith

end Tail

end

end P4
