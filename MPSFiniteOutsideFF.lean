import MPSFiniteCorePhysical

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 160000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteOutsideFF
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSWhitenedGroundProjection B22Continuation.MPSCanonicalState
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSFiniteOutsidePhysical B22Continuation.MPSFiniteCorePhysical
open B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem physical_gamma_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (q : ℕ) (hq : 2≤q) (i : Fin (q-2+1)) :
    physicalWindow h q hq i*gamma A q=0 := by
  ext w ab
  let v : EuclideanSpace ℂ (Word σ q) := WithLp.toLp 2 (fun z => gamma A q z ab)
  have hv : v ∈ groundSpace A q := by
    apply (gamma_ground_range A q v).mp
    refine ⟨Pi.single ab 1,?_⟩
    funext z
    simp only [Matrix.mulVec_single_one,Matrix.col_apply,v,WithLp.ofLp_toLp]
  have hfix := groundProjection_fixes A q hv
  have hz := congrArg (fun T : Matrix (Word σ q) (Word σ q) ℂ => T*ᵥv.ofLp)
    (physical_local_ground_zero A rho hrho h hh hff q hq i)
  rw [← Matrix.mulVec_mulVec,hfix,Matrix.zero_mulVec] at hz
  have he := congrFun hz w
  simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,v,WithLp.ofLp_toLp,Pi.zero_apply,Matrix.zero_apply] using he

theorem finite_outside_local_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j : ℕ) (i : Fin (j+2-2+1)) :
    physicalWindow h (j+2) (by omega) i*outsideU A rho j=0 := by
  have hb : physicalWindow h (j+2) (by omega) i*(gamma A (j+2)*actualW rho)=0 := by
    rw [← Matrix.mul_assoc,physical_gamma_zero A rho hrho h hh hff,Matrix.zero_mul]
  ext w ab
  have he := congrArg (fun T : Matrix (Word σ (j+2)) (b×b) ℂ => T w ((Equiv.prodComm b b) ab)) hb
  simpa only [outsideU,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Matrix.zero_apply] using he

theorem finite_outside_open_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j : ℕ) :
    openAt h (j+2) (by omega)*outsideU A rho j=0 := by
  rw [openAt_window_sum,Matrix.sum_mul]
  exact Finset.sum_eq_zero (fun i _ => finite_outside_local_zero A rho hrho h hh hff j i)

def outsideInternal (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :=
  ((1 : Matrix (Word σ k) (Word σ k) ℂ) ⊗ₖ openAt h (j+2) (by omega)).submatrix
    (Fin.appendEquiv k (j+2)).symm (Fin.appendEquiv k (j+2)).symm

theorem actual_suffix_internal_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) :
    outsideInternal h j k*physicalU A rho j k=0 := by
  rw [outsideInternal,physicalU,Matrix.submatrix_mul_equiv,coreU,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,finite_outside_open_zero A rho hrho h hh hff,Matrix.kronecker_zero,Matrix.submatrix_zero]
  rfl

#print axioms physical_gamma_zero
#print axioms finite_outside_local_zero
#print axioms finite_outside_open_zero
#print axioms actual_suffix_internal_zero
end B22Continuation.MPSFiniteOutsideFF
