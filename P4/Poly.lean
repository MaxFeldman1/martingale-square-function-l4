import Mathlib

namespace P4

/-- the potential -/
def U (x t : ℝ) : ℝ := t ^ 2 - 2 * t * x ^ 2 - x ^ 4

theorem U_step (x t d : ℝ) :
    U (x + d) (t + d ^ 2) - U x t = -4 * x * (t + x ^ 2) * d - 2 * d ^ 2 * (2 * x + d) ^ 2 := by
  unfold U; ring

theorem U_sq_identity (x t : ℝ) :
    (1 + 1 / Real.sqrt 2) * U x t - (t ^ 2 - (1 + Real.sqrt 2) ^ 2 * x ^ 4)
      = (t - (1 + Real.sqrt 2) * x ^ 2) ^ 2 / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold U
  field_simp
  ring_nf
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
  simp only [h2, h3]
  ring

end P4
