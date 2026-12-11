import Mathlib
import TauCeti.Probability.Martingale.Basic
import P4.Upper
import P4.Proc

open MeasureTheory ProbabilityTheory

namespace P4

variable {inc : ℕ → ℝ × ℝ → Bool → ℝ} {s0 : ℝ × ℝ} {p : ℕ → ℝ}

lemma measurable_trunc {N : ℕ} (j : ℕ) : Measurable (trunc (N := N) j) := Measurable.of_discrete

lemma trunc_trunc {N : ℕ} (j : ℕ) (ω : Fin N → Bool) : trunc j (trunc j ω) = trunc j ω := by
  funext i; simp only [trunc]; split_ifs <;> rfl

lemma trunc_trunc_le {N : ℕ} {j j' : ℕ} (h : j ≤ j') (ω : Fin N → Bool) :
    trunc j (trunc j' ω) = trunc j ω := by
  funext i
  simp only [trunc]
  by_cases hi : i.val < j
  · have : i.val < j' := lt_of_lt_of_le hi h
    simp [hi, this]
  · simp [hi]

/-- The prefix filtration on `Fin N → Bool`. -/
def Filt (N : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin N → Bool)) where
  seq j := MeasurableSpace.comap (trunc j) MeasurableSpace.pi
  mono' := by
    intro j j' h
    have e : trunc (N := N) j = trunc j ∘ trunc j' := funext fun ω => (trunc_trunc_le h ω).symm
    show MeasurableSpace.comap (trunc j) _ ≤ MeasurableSpace.comap (trunc j') _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_trunc j).comap_le
  le' j := (measurable_trunc j).comap_le

/-- The martingale along the process, frozen after time `N`. -/
noncomputable def Xr (inc : ℕ → ℝ × ℝ → Bool → ℝ) (s0 : ℝ × ℝ) (N j : ℕ)
    (ω : Fin N → Bool) : ℝ := (Sf inc s0 (min j N) (emb N ω)).1

lemma Xr_trunc (N j : ℕ) (ω : Fin N → Bool) :
    Xr inc s0 N j ω = Xr inc s0 N j (trunc j ω) := by
  unfold Xr
  rw [Sf_congr (min j N) (fun k hk => (emb_trunc j ω (lt_of_lt_of_le hk (min_le_left _ _))).symm)]

theorem martingale_Xr (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hmean : ∀ j s, p j * inc j s true + (1 - p j) * inc j s false = 0) (N : ℕ) :
    Martingale (Xr inc s0 N) (Filt N) (PN (fun i : Fin N => p i.val)) := by
  haveI := PN_prob (q := fun i : Fin N => p i.val) (fun i => hp i.val)
  refine martingale_of_setIntegral_eq_succ ?_ (fun i => Integrable.of_finite) ?_
  · intro j
    have e : Xr inc s0 N j = Xr inc s0 N j ∘ trunc j := funext fun ω => Xr_trunc N j ω
    rw [e]
    exact (Measurable.of_discrete.comp (comap_measurable (trunc j))).stronglyMeasurable
  · intro i s hs
    by_cases hi : i < N
    · obtain ⟨t, ht, rfl⟩ := hs
      set s := trunc i ⁻¹' t with hsdef
      have hsm : MeasurableSet s := MeasurableSet.of_discrete
      set ii : Fin N := ⟨i, hi⟩
      let g : (Fin N → Bool) → ℝ := s.indicator fun _ => 1
      have hg : ∀ ω, g ω = g (trunc i ω) := by
        intro ω
        have hm : ω ∈ s ↔ trunc i ω ∈ s := by
          simp only [hsdef, Set.mem_preimage, trunc_trunc]
        by_cases h : ω ∈ s
        · simp only [g]
          rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.1 h)]
        · simp only [g]
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hm.2 h'))]
      have key := exp_step (p := p) hp ii
        (fun ω b => g ω * inc i (Sf inc s0 i (emb N ω)) b) (by
          intro b ω
          have hs' : Sf inc s0 i (emb N ω) = Sf inc s0 i (emb N (trunc i ω)) :=
            Sf_congr i (fun k hk => (emb_trunc i ω hk).symm)
          show g ω * inc i (Sf inc s0 i (emb N ω)) b =
            g (trunc i ω) * inc i (Sf inc s0 i (emb N (trunc i ω))) b
          rw [← hg ω, hs'])
      have hz : ∀ ω, p ii.val * (g ω * inc i (Sf inc s0 i (emb N ω)) true) +
          (1 - p ii.val) * (g ω * inc i (Sf inc s0 i (emb N ω)) false) = 0 := by
        intro ω
        have := hmean i (Sf inc s0 i (emb N ω))
        show p i * _ + (1 - p i) * _ = 0
        linear_combination g ω * this
      simp_rw [hz] at key
      simp only [integral_zero] at key
      have hmin1 : min (i + 1) N = i + 1 := by omega
      have hmin0 : min i N = i := by omega
      have hdiff : ∀ ω, g ω * inc i (Sf inc s0 i (emb N ω)) (ω ii) =
          s.indicator (Xr inc s0 N (i + 1)) ω - s.indicator (Xr inc s0 N i) ω := by
        intro ω
        have e1 : Xr inc s0 N (i + 1) ω = Xr inc s0 N i ω +
            inc i (Sf inc s0 i (emb N ω)) (ω ii) := by
          simp only [Xr, hmin1, hmin0, Sf, stepf]
          simp [emb, hi, ii]
        simp only [g, Set.indicator]
        split_ifs
        · rw [e1]; ring
        · simp
      rw [← integral_indicator hsm, ← integral_indicator hsm]
      have := key
      simp_rw [hdiff] at this
      rw [integral_sub Integrable.of_finite Integrable.of_finite] at this
      linarith
    · have : min (i + 1) N = min i N := by omega
      simp only [Xr, this]

lemma Xr_eq {N j : ℕ} (hj : j ≤ N) (ω : Fin N → Bool) :
    Xr inc s0 N j ω = (Sf inc s0 j (emb N ω)).1 := by
  simp [Xr, min_eq_left hj]

lemma Tq_Xr (hs0 : s0.2 = s0.1 ^ 2) (N : ℕ) :
    ∀ j ≤ N, ∀ ω, Tq (Xr inc s0 N) j ω = (Sf inc s0 j (emb N ω)).2 := by
  intro j
  induction j with
  | zero =>
    intro _ ω
    rw [Tq_zero]
    simp [Xr, Sf, hs0]
  | succ j ih =>
    intro hj ω
    have := congrFun (Tq_succ (Xr inc s0 N) j) ω
    rw [this, ih (Nat.le_of_succ_le hj) ω, Xr_eq hj, Xr_eq (Nat.le_of_succ_le hj)]
    simp [Sf, stepf]

end P4
