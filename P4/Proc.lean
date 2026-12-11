import Mathlib
import P4.Indep

open MeasureTheory ProbabilityTheory

namespace P4

section Defs

variable (inc : ℕ → ℝ × ℝ → Bool → ℝ)

/-- One step of the state `(x, t)` with increment `inc j s b`. -/
def stepf (j : ℕ) (s : ℝ × ℝ) (b : Bool) : ℝ × ℝ :=
  (s.1 + inc j s b, s.2 + inc j s b ^ 2)

/-- The state process along an infinite path. -/
def Sf (s0 : ℝ × ℝ) : ℕ → (ℕ → Bool) → ℝ × ℝ
  | 0, _ => s0
  | j + 1, ω => stepf inc j (Sf s0 j ω) (ω j)

/-- One-step mean operator. -/
noncomputable def Mop (p : ℕ → ℝ) (j : ℕ) (φ : ℝ × ℝ → ℝ) (s : ℝ × ℝ) : ℝ :=
  p j * φ (stepf inc j s true) + (1 - p j) * φ (stepf inc j s false)

/-- Backward composition of the mean operators. -/
noncomputable def Qop (p : ℕ → ℝ) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, φ => φ
  | j + 1, φ => Qop p j (Mop inc p j φ)

/-- Expected value of `φ (state_j)`. -/
noncomputable def Eop (s0 : ℝ × ℝ) (p : ℕ → ℝ) (j : ℕ) (φ : ℝ × ℝ → ℝ) : ℝ := Qop inc p j φ s0

end Defs

/-- Embed a finite path into an infinite one (padding with `false`). -/
def emb (N : ℕ) (ω : Fin N → Bool) : ℕ → Bool := fun k => if h : k < N then ω ⟨k, h⟩ else false

section Key

variable {inc : ℕ → ℝ × ℝ → Bool → ℝ} {s0 : ℝ × ℝ} {p : ℕ → ℝ}

lemma Sf_congr (j : ℕ) {ω ω' : ℕ → Bool} (h : ∀ i < j, ω i = ω' i) :
    Sf inc s0 j ω = Sf inc s0 j ω' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Sf]
    rw [ih (fun i hi => h i (by omega)), h j (by omega)]

/-- Expectation of a function of the past and the present coordinate. -/
lemma exp_step {N : ℕ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin N)
    (Ψ : (Fin N → Bool) → Bool → ℝ)
    (hΨ : ∀ b ω, Ψ ω b = Ψ (trunc j.val ω) b) :
    ∫ ω, Ψ ω (ω j) ∂(PN (fun i : Fin N => p i.val)) =
      ∫ ω, (p j.val * Ψ ω true + (1 - p j.val) * Ψ ω false) ∂(PN (fun i : Fin N => p i.val)) := by
  have hq : ∀ i : Fin N, 0 ≤ p i.val ∧ p i.val ≤ 1 := fun i => hp i.val
  haveI := PN_prob hq
  have e : ∀ ω, Ψ ω (ω j) = Ψ ω true * (if ω j then 1 else 0) + Ψ ω false * (if ω j then 0 else 1) := by
    intro ω; cases ω j <;> simp
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_indep hq j (fun ω => Ψ ω true) (fun ω => hΨ true ω) (fun b => if b then 1 else 0),
    integral_indep hq j (fun ω => Ψ ω false) (fun ω => hΨ false ω) (fun b => if b then 0 else 1),
    integral_add (Integrable.of_finite) Integrable.of_finite, integral_const_mul,
    integral_const_mul]
  simp only [ite_true, ite_false, Bool.false_eq_true]
  ring

lemma emb_trunc {N : ℕ} (j : ℕ) (ω : Fin N → Bool) {k : ℕ} (hk : k < j) :
    emb N (trunc j ω) k = emb N ω k := by
  unfold emb trunc
  by_cases h : k < N
  · simp [h, hk]
  · simp [h]

/-- The expectation of a function of the state at time `j ≤ N` is `Eop`. -/
theorem integral_Sf (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (N : ℕ) :
    ∀ (j : ℕ), j ≤ N → ∀ φ : ℝ × ℝ → ℝ,
      ∫ ω, φ (Sf inc s0 j (emb N ω)) ∂(PN (fun i : Fin N => p i.val)) = Eop inc s0 p j φ := by
  intro j
  induction j with
  | zero =>
    intro _ φ
    haveI := PN_prob (q := fun i : Fin N => p i.val) (fun i => hp i.val)
    simp [Sf, Eop, Qop]
  | succ j ih =>
    intro hj φ
    have hjN : j < N := hj
    set jj : Fin N := ⟨j, hjN⟩
    have h1 := exp_step hp jj
      (fun ω b => φ (stepf inc j (Sf inc s0 j (emb N ω)) b)) (by
        intro b ω
        have hs : Sf inc s0 j (emb N ω) = Sf inc s0 j (emb N (trunc j ω)) :=
          Sf_congr j (fun i hi => (emb_trunc j ω hi).symm)
        show φ (stepf inc j (Sf inc s0 j (emb N ω)) b) =
          φ (stepf inc j (Sf inc s0 j (emb N (trunc j ω))) b)
        rw [hs])
    have e : ∀ ω : Fin N → Bool, φ (Sf inc s0 (j + 1) (emb N ω)) =
        φ (stepf inc j (Sf inc s0 j (emb N ω)) (ω jj)) := by
      intro ω; simp [Sf, emb, jj, hjN]
    simp_rw [e]
    rw [h1]
    have := ih (Nat.le_of_succ_le hj) (Mop inc p j φ)
    exact this

end Key

end P4
