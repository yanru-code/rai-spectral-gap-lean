import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import PSDTraceSupport

/-! Adapted from the user-supplied UNVERIFIED auxiliary draft. Only three missing
lemmas are selected; none is considered verified before actual kernel checking. -/
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
namespace B22Continuation.QFaceBoundaryBounds
open B22Continuation.PSDTraceSupport
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- A left partial trace with the same ordered product basis as the existing right trace. -/
def partialTraceLeft (T : Matrix (κ × ι) (κ × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑ k : κ, T (k,i) (k,j)

theorem partial_trace_left_pairing (T : Matrix (κ × ι) (κ × ι) ℂ)
    (A : Matrix ι ι ℂ) : ((partialTraceLeft T) * A).trace =
      (T * ((1 : Matrix κ κ ℂ) ⊗ₖ A)).trace := by
  simp [partialTraceLeft, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum] <;> 
    calc
      _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, T (k,i) (k,j) * A j i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm

/-- If a face-supported C is energy normalized and annihilates the coboundary
pairing, every feasible certificate is a lower bound for its objective.
This is weak duality only; attainment and equality require the remaining work. -/
theorem beta_weak_bound {C H G D : Matrix ι ι ℂ} {k : ℝ}
    (hC : C.PosSemidef) (hS : (H - k • G + D).PosSemidef)
    (hG : (C * G).trace.re = 1) (hD : (C * D).trace.re = 0) :
    k ≤ (C * H).trace.re := by
  have hp := trace_pairing_re_nonneg hC hS
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Complex.add_re, Complex.sub_re,
    Complex.smul_re, hG, hD, mul_one, add_zero] at hp
  simp only [smul_eq_mul] at hp
  nlinarith

/-- Trace bound used in beta compactness. The actual physical canonical gap
and the face property must be supplied by the upstream proof. -/
theorem beta_trace_bound {C G Q : Matrix ι ι ℂ} {g : ℝ}
    (hg : 0 < g) (hC : C.PosSemidef) (hgap : (G - g • Q).PosSemidef)
    (hQQ : Q * Q = Q) (hface : C = Q * C * Q)
    (henergy : (C * G).trace.re = 1) : C.trace.re ≤ 1 / g := by
  have hp := trace_pairing_re_nonneg hC hgap
  have hCQ := (face_left_right hQQ hface).2
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, henergy, hCQ] at hp
  apply (le_div_iff₀ hg).2
  simp only [smul_eq_mul] at hp
  nlinarith


/-- Trace-zero projected coboundaries remain trace-zero on the complement face. -/
theorem supported_constraint_trace_zero {F Q : Matrix ι ι ℂ}
    (hFP : F * (1-Q) = 0) (htr : F.trace = 0) : (Q * F).trace = 0 := by
  have hFQ : F * Q = F := by
    have h := hFP
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  rw [Matrix.trace_mul_comm, hFQ, htr]

theorem supported_constraint_on_face {F Q : Matrix ι ι ℂ}
    (hF : F.IsHermitian) (hQ : Q.IsHermitian)
    (hFP : F * (1-Q) = 0) : F = Q * F * Q := by
  have hFQ : F * Q = F := by
    have h := hFP
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  have hQF : Q * F = F := by
    have h := congrArg Matrix.conjTranspose hFQ
    simpa only [Matrix.conjTranspose_mul,hF.eq,hQ.eq] using h
  rw [hQF,hFQ]

#print axioms partial_trace_left_pairing
#print axioms beta_weak_bound
#print axioms beta_trace_bound
#print axioms supported_constraint_trace_zero
#print axioms supported_constraint_on_face
end B22Continuation.QFaceBoundaryBounds
