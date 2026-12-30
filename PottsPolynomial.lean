import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic

namespace RebuiltPotts

/-- Cleared denominator. x is the height difference on a directed wall. -/
theorem primal_residual (w x s : ℝ) :
    w*(w+x)^2 - (w^2+s^2)*(w+x) - (w^2-s^2)*x = w*(x^2-s^2) := by ring

theorem closest_pair_dual (w s : ℝ) :
    (w+s)^2 + (w-s)^2 = 2*(w^2+s^2) := by ring

theorem tricolour_cap (w x y z s : ℝ)
    (hw : 0 < w) (hs : 0 ≤ s) (ha : s ≤ y-x) (hb : s ≤ z-y) (hc : z-x ≤ w) :
    4*(w^2+s^2) ≤ 5*w^2 := by
  have t : 0 ≤ w-2*s := by linarith
  have u : 0 ≤ w+2*s := by linarith
  linarith [mul_nonneg t u]

theorem two_wall_minimum (w : ℝ) (hw : 0 < w) (k : ℝ)
    (hk : 0 < k*w) (hne : k = 0 ∨ 2 ≤ k) : 2*w ≤ k*w := by
  rcases hne with he|he
  · rw [he,zero_mul] at hk
    exact False.elim ((lt_irrefl _) hk)
  · exact mul_le_mul_of_nonneg_right he hw.le

#print axioms primal_residual
#print axioms closest_pair_dual
#print axioms tricolour_cap
#print axioms two_wall_minimum
end RebuiltPotts
