import MPSQuantifiedGramGluing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSLogarithmicGramTail

theorem geometric_tail_of_log_bound (q C t : ℝ) (hq : 0<q) (hq1 : q<1)
    (hC : 0<C) (ht : 0<t) (r J : ℕ)
    (hb : (Real.log C-Real.log t)/(-Real.log q)≤((J/r : ℕ) : ℝ)) :
    C*q^(J/r)≤t := by
  have hlogq : Real.log q<0 := Real.log_neg hq hq1
  have hn : 0< -Real.log q := by linarith
  have hb' := (div_le_iff₀ hn).mp hb
  apply (Real.log_le_log_iff (mul_pos hC (pow_pos hq _)) ht).mp
  rw [Real.log_mul hC.ne' (pow_pos hq _).ne',Real.log_pow]
  nlinarith

def tailBlock (q C t : ℝ) : ℕ :=
  ⌈(Real.log C-Real.log t)/(-Real.log q)⌉₊

/-- Quantitative tail length including integer rounding. The strict q>0
comes from the actual minorization d<1, so no logarithm of zero occurs. -/
theorem logarithmic_integer_tail (q C t : ℝ) (hq : 0<q) (hq1 : q<1)
    (hC : 1≤C) (ht : 0<t) (ht1 : t<1) (r : ℕ) (hr : 0<r) :
    C*q^((r*tailBlock q C t)/r)≤t ∧
      ((r*tailBlock q C t : ℕ) : ℝ)≤
        (r : ℝ)*(1+(Real.log C-Real.log t)/(-Real.log q)) := by
  have hC0 : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hn : 0< -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have hx : 0≤(Real.log C-Real.log t)/(-Real.log q) := by
    apply div_nonneg
    · linarith [Real.log_nonneg hC,Real.log_neg ht ht1]
    · exact hn.le
  have he : (r*tailBlock q C t)/r=tailBlock q C t := Nat.mul_div_right _ hr
  constructor
  · apply geometric_tail_of_log_bound q C t hq hq1 hC0 ht r (r*tailBlock q C t)
    rw [he]
    exact Nat.le_ceil _
  · have hb := (Nat.ceil_lt_add_one hx).le
    dsimp only [tailBlock]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r : (0 : ℝ)≤r)]

#print axioms geometric_tail_of_log_bound
#print axioms logarithmic_integer_tail
end B22Continuation.MPSLogarithmicGramTail
