import Mathlib
import P4.Main

open MeasureTheory

namespace P4

/-- **Main theorem.**
(1) For every real martingale `X` (any filtration on a probability space) with `X n ∈ L⁴`,
    `E T_n² ≤ (1+√2)² E X_n⁴`, where `T_n = X_0² + ∑_{j<n} (X_{j+1}-X_j)²`.
(2) The constant is sharp: for every `C < (1+√2)²` there is a martingale on a finite probability
    space (`Fin N → Bool` with a product of Bernoulli laws and the prefix filtration), started at
    `0`, with `C · E X_N⁴ < E T_N²`. -/
theorem main :
    (∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (_ : Martingale X ℱ μ) (n : ℕ), MemLp (X n) 4 μ →
        ∫ ω, Tq X n ω ^ 2 ∂μ ≤ (1 + Real.sqrt 2) ^ 2 * ∫ ω, X n ω ^ 4 ∂μ) ∧
    (∀ C : ℝ, C < (1 + Real.sqrt 2) ^ 2 →
      ∃ (N : ℕ) (q : Fin N → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
        ∃ X : ℕ → (Fin N → Bool) → ℝ,
          Martingale X (Filt N) (PN q) ∧ X 0 = 0 ∧
            C * ∫ ω, X N ω ^ 4 ∂(PN q) < ∫ ω, Tq X N ω ^ 2 ∂(PN q)) :=
  ⟨fun hX n hn => upper_bound hX n hn, sharp⟩

#print axioms main

end P4
