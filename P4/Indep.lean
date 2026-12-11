import Mathlib

open MeasureTheory ProbabilityTheory

namespace P4

/-- Bernoulli law on `Bool` with `P(true) = q`. -/
noncomputable def bern (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

lemma bern_prob {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (bern q) := by
  refine ⟨?_⟩
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma integral_bern {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (F : Bool → ℝ) :
    ∫ b, F b ∂(bern q) = q * F true + (1 - q) * F false := by
  simp only [bern]
  have f1 : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac true) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top]⟩
  have f2 : IsFiniteMeasure (ENNReal.ofReal (1 - q) • Measure.dirac false) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top]⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

variable {N : ℕ}

/-- Truncate a path: keep coordinates `< j`, zero the others. -/
def trunc (j : ℕ) (ω : Fin N → Bool) : Fin N → Bool := fun i => if i.val < j then ω i else false

/-- Product measure with coordinate laws `bern (q i)`. -/
noncomputable def PN (q : Fin N → ℝ) : Measure (Fin N → Bool) :=
  Measure.pi fun i => bern (q i)

lemma PN_prob {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : IsProbabilityMeasure (PN q) := by
  haveI : ∀ i, IsProbabilityMeasure (bern (q i)) := fun i => bern_prob (hq i).1 (hq i).2
  unfold PN; infer_instance

lemma indep_trunc{q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (j : Fin N) :
    IndepFun (trunc (N := N) j.val) (fun ω => ω j) (PN q) := by
  haveI : ∀ i, IsProbabilityMeasure (bern (q i)) := fun i => bern_prob (hq i).1 (hq i).2
  have hind : iIndepFun (fun (i : Fin N) (ω : Fin N → Bool) => ω i) (PN q) :=
    iIndepFun_pi (μ := fun i => bern (q i)) (X := fun _ => (id : Bool → Bool))
      (fun _ => aemeasurable_id)
  let S : Finset (Fin N) := Finset.univ.filter fun i => i.val < j.val
  let T : Finset (Fin N) := {j}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi hi'
    subst hi'; omega
  have h := hind.indepFun_finset S T hdisj (fun i => measurable_pi_apply i)
  let Φ : (S → Bool) → (Fin N → Bool) := fun v i => if hi : i ∈ S then v ⟨i, hi⟩ else false
  let Ψ : (T → Bool) → Bool := fun v => v ⟨j, Finset.mem_singleton_self j⟩
  have hΦ : Measurable Φ := Measurable.of_discrete
  have hΨ : Measurable Ψ := Measurable.of_discrete
  have := h.comp hΦ hΨ
  have e1 : trunc (N := N) j.val = Φ ∘ fun a (i : S) => a i := by
    funext ω i
    simp only [trunc, Function.comp, Φ, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl
  have e2 : (fun ω : Fin N → Bool => ω j) = Ψ ∘ fun a (i : T) => a i := rfl
  rw [e1, e2]
  exact this

lemma integral_indep {q : Fin N → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (j : Fin N)
    (g : (Fin N → Bool) → ℝ) (hg : ∀ ω, g ω = g (trunc j.val ω)) (F : Bool → ℝ) :
    ∫ ω, g ω * F (ω j) ∂(PN q) = (∫ ω, g ω ∂(PN q)) * (q j * F true + (1 - q j) * F false) := by
  haveI : ∀ i, IsProbabilityMeasure (bern (q i)) := fun i => bern_prob (hq i).1 (hq i).2
  haveI : IsProbabilityMeasure (PN q) := by unfold PN; infer_instance
  have hi := (indep_trunc hq j).comp (φ := g) (ψ := F) Measurable.of_discrete
    Measurable.of_discrete
  have e : (fun ω => g ω) = g ∘ trunc j.val := funext hg
  have h2 := hi.integral_fun_mul_eq_mul_integral
    (Measurable.of_discrete.aestronglyMeasurable) (Measurable.of_discrete.aestronglyMeasurable)
  simp only [Function.comp] at h2
  have e2 : ∀ ω, g (trunc j.val ω) = g ω := fun ω => (hg ω).symm
  simp only [e2] at h2
  rw [h2]
  congr 1
  have : ∫ ω, F (ω j) ∂(PN q) = ∫ b, F b ∂(bern (q j)) := by
    have hmp := measurePreserving_eval (fun i => bern (q i)) j
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  rw [this, integral_bern (hq j).1 (hq j).2]

end P4
