import Mathlib
import P4.Proc

open MeasureTheory ProbabilityTheory

namespace P4

variable {inc : ℕ → ℝ × ℝ → Bool → ℝ} {s0 : ℝ × ℝ} {p : ℕ → ℝ}

section Linear

lemma Mop_add (j : ℕ) (φ ψ : ℝ × ℝ → ℝ) :
    Mop inc p j (fun s => φ s + ψ s) = fun s => Mop inc p j φ s + Mop inc p j ψ s := by
  funext s; simp only [Mop]; ring

lemma Mop_const_mul (j : ℕ) (c : ℝ) (φ : ℝ × ℝ → ℝ) :
    Mop inc p j (fun s => c * φ s) = fun s => c * Mop inc p j φ s := by
  funext s; simp only [Mop]; ring

lemma Mop_const (j : ℕ) (c : ℝ) : Mop inc p j (fun _ => c) = fun _ => c := by
  funext s; simp only [Mop]; ring

lemma Qop_add (j : ℕ) : ∀ (φ ψ : ℝ × ℝ → ℝ),
    Qop inc p j (fun s => φ s + ψ s) = fun s => Qop inc p j φ s + Qop inc p j ψ s := by
  induction j with
  | zero => intro φ ψ; rfl
  | succ j ih => intro φ ψ; simp only [Qop]; rw [Mop_add, ih]

lemma Qop_const_mul (j : ℕ) : ∀ (c : ℝ) (φ : ℝ × ℝ → ℝ),
    Qop inc p j (fun s => c * φ s) = fun s => c * Qop inc p j φ s := by
  induction j with
  | zero => intro c φ; rfl
  | succ j ih => intro c φ; simp only [Qop]; rw [Mop_const_mul, ih]

lemma Qop_const (j : ℕ) : ∀ (c : ℝ), Qop inc p j (fun _ => c) = fun _ => c := by
  induction j with
  | zero => intro c; rfl
  | succ j ih => intro c; simp only [Qop]; rw [Mop_const, ih]

lemma Eop_add (j : ℕ) (φ ψ : ℝ × ℝ → ℝ) :
    Eop inc s0 p j (fun s => φ s + ψ s) = Eop inc s0 p j φ + Eop inc s0 p j ψ := by
  simp only [Eop]; rw [Qop_add]

lemma Eop_const_mul (j : ℕ) (c : ℝ) (φ : ℝ × ℝ → ℝ) :
    Eop inc s0 p j (fun s => c * φ s) = c * Eop inc s0 p j φ := by
  simp only [Eop]; rw [Qop_const_mul]

lemma Eop_const (j : ℕ) (c : ℝ) : Eop inc s0 p j (fun _ => c) = c := by
  simp only [Eop]; rw [Qop_const]

lemma Eop_sub (j : ℕ) (φ ψ : ℝ × ℝ → ℝ) :
    Eop inc s0 p j (fun s => φ s - ψ s) = Eop inc s0 p j φ - Eop inc s0 p j ψ := by
  have : (fun s => φ s - ψ s) = fun s => φ s + (-1) * ψ s := by funext s; ring
  rw [this, Eop_add, Eop_const_mul]; ring

lemma Eop_succ (j : ℕ) (φ : ℝ × ℝ → ℝ) :
    Eop inc s0 p (j + 1) φ = Eop inc s0 p j (Mop inc p j φ) := rfl

lemma Eop_congr (j : ℕ) {φ ψ : ℝ × ℝ → ℝ} (h : φ = ψ) :
    Eop inc s0 p j φ = Eop inc s0 p j ψ := by rw [h]

/-- Monotonicity of expectations along an invariant set of states. -/
lemma Eop_mono_on (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (Inv : ℝ × ℝ → Prop)
    (hInv : ∀ j s b, Inv s → Inv (stepf inc j s b)) (n : ℕ) :
    ∀ (s : ℝ × ℝ), Inv s → ∀ (φ ψ : ℝ × ℝ → ℝ), (∀ s, Inv s → φ s ≤ ψ s) →
      Qop inc p n φ s ≤ Qop inc p n ψ s := by
  induction n with
  | zero => intro s hs φ ψ h; exact h s hs
  | succ n ih =>
    intro s hs φ ψ h
    simp only [Qop]
    refine ih s hs _ _ fun s' hs' => ?_
    simp only [Mop]
    have h0 := (hp n).1
    have h1 : 0 ≤ 1 - p n := by linarith [(hp n).2]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (hInv _ _ _ hs')) h0)
      (mul_le_mul_of_nonneg_left (h _ (hInv _ _ _ hs')) h1)

end Linear

section Paths

lemma Sf_snd_mono (m : ℕ) (ω : ℕ → Bool) :
    ∀ n, m ≤ n → (Sf inc s0 m ω).2 ≤ (Sf inc s0 n ω).2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    simp only [Sf, stepf]
    nlinarith [sq_nonneg (inc n (Sf inc s0 n ω) (ω n))]

lemma Sf_snd_nonneg (hs0 : 0 ≤ s0.2) (n : ℕ) (ω : ℕ → Bool) : 0 ≤ (Sf inc s0 n ω).2 :=
  hs0.trans (by simpa [Sf] using Sf_snd_mono (inc := inc) (s0 := s0) 0 ω n (Nat.zero_le n))

lemma Sf_bound (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ω : ℕ → Bool, (Sf inc s0 m ω).2 ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun v : Fin m → Bool => (Sf inc s0 m (emb m v)).2 ^ 2)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun ω => ?_⟩
  have e : Sf inc s0 m ω = Sf inc s0 m (emb m (fun i : Fin m => ω i.val)) := by
    refine Sf_congr m fun k hk => ?_
    simp [emb, hk]
  rw [e]
  exact (hB ⟨_, rfl⟩).trans (le_max_left _ _)

end Paths

end P4
