import MPSCommonLimitIdentification

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 65000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSWordNesting B22Continuation.PSDTraceSupport
open B22Continuation.QFaceBoundaryBounds B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSPhysicalConcatenation B22Continuation.MPSLocalExcitationPreparation
variable {b κ : Type*} [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]

/-- Exact old coordinates ((a,b),w),(c,d) to ((a,(w,(c,b))),d). -/
def tauCoords : (((b×b)×κ)×(b×b)) ≃ ((b×(κ×(b×b)))×b) where
  toFun z := ((z.1.1.1,(z.1.2,(z.2.1,z.1.1.2))),z.2.2)
  invFun z := (((z.1.1,z.1.2.2.2),z.1.2.1),(z.1.2.2.1,z.2))
  left_inv z := by rcases z with ⟨⟨⟨a,bv⟩,w⟩,⟨c,d⟩⟩; rfl
  right_inv z := by rcases z with ⟨⟨a,⟨w,⟨c,bv⟩⟩⟩,d⟩; rfl

def coreOrder : (((b×b)×κ)×(b×b)) ≃ (κ×((b×b)×(b×b))) where
  toFun z := (z.1.2,(z.1.1,z.2))
  invFun z := ((z.2.1,z.1),z.2.2)
  left_inv z := by rcases z with ⟨⟨⟨a,bv⟩,w⟩,⟨c,d⟩⟩; rfl
  right_inv z := by rcases z with ⟨w,⟨⟨a,bv⟩,⟨c,d⟩⟩⟩; rfl

def stateOuterEmbed (Z : Matrix (κ×(b×b)) (κ×(b×b)) ℂ) :=
  (((1 : Matrix b b ℂ) ⊗ₖ Z) ⊗ₖ (1 : Matrix b b ℂ)).submatrix tauCoords tauCoords

theorem amplified_outer_coordinates (Z : Matrix (κ×(b×b)) (κ×(b×b)) ℂ) :
    (amplify (outerEmbed (b:=b)) (Z.submatrix
      (Equiv.prodCongr (Equiv.refl κ) (Equiv.prodComm b b))
      (Equiv.prodCongr (Equiv.refl κ) (Equiv.prodComm b b)))).submatrix coreOrder coreOrder=
    stateOuterEmbed Z := rfl

def tau (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) :=
  partialTraceLeft (partialTraceRight (X.submatrix (tauCoords (b:=b) (κ:=κ)).symm (tauCoords (b:=b) (κ:=κ)).symm))

theorem tau_psd (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) (hX : X.PosSemidef) :
    (tau X).PosSemidef := by
  have hh := partial_trace_right_psd (hX.submatrix (tauCoords (b:=b) (κ:=κ)).symm)
  have hp := partial_trace_right_psd (hh.submatrix (Equiv.prodComm (κ×(b×b)) b))
  exact hp

theorem tau_trace (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) :
    (tau X).trace=X.trace := by
  have hl : ∀ Y : Matrix (b×(κ×(b×b))) (b×(κ×(b×b))) ℂ,
      (partialTraceLeft Y).trace=Y.trace := by
    intro Y
    change (∑ i : κ×(b×b), ∑ a : b, Y (a,i) (a,i))=∑ p : b×(κ×(b×b)), Y p p
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  change (partialTraceLeft (partialTraceRight
    (X.submatrix (tauCoords (b:=b) (κ:=κ)).symm (tauCoords (b:=b) (κ:=κ)).symm))).trace=X.trace
  calc
    _ = (partialTraceRight (X.submatrix (tauCoords (b:=b) (κ:=κ)).symm (tauCoords (b:=b) (κ:=κ)).symm)).trace := hl _
    _ = (X.submatrix (tauCoords (b:=b) (κ:=κ)).symm (tauCoords (b:=b) (κ:=κ)).symm).trace := partial_trace_right_trace _
    _ = _ := B22Continuation.MPSBoundaryTensor.trace_submatrix_equiv (tauCoords (b:=b) (κ:=κ)).symm X

theorem tau_pairing (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (Z : Matrix (κ×(b×b)) (κ×(b×b)) ℂ) :
    (tau X*Z).trace=(X*stateOuterEmbed Z).trace := by
  rw [tau,partial_trace_left_pairing,partial_trace_right_pairing]
  exact unshuffle_pairing tauCoords X _

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def chiColumn (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) :
    Matrix (Word σ k×(b×b)) Unit ℂ := fun i _ => coefficient A rho k i.1 i.2

def chiProjector (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) :=
  chiColumn A rho k*(chiColumn A rho k)ᴴ

theorem coreK_projector (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) :
    coreK A rho k*(coreK A rho k)ᴴ=stateOuterEmbed (chiProjector A rho k) := by
  ext ⟨⟨⟨a,bv⟩,w⟩,⟨c,d⟩⟩ ⟨⟨⟨aa,bb⟩,v⟩,⟨cc,dd⟩⟩
  by_cases ha : a=aa
  · subst aa
    by_cases hd : d=dd
    · subst dd
      simp [coreK,stateOuterEmbed,tauCoords,chiProjector,chiColumn,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
        Fintype.sum_prod_type,apply_ite,ite_and]
    · simp [coreK,stateOuterEmbed,tauCoords,chiProjector,chiColumn,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
        Fintype.sum_prod_type,apply_ite,ite_and,hd,Ne.symm hd]
  · simp [coreK,stateOuterEmbed,tauCoords,chiProjector,chiColumn,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,apply_ite,ite_and,ha,Ne.symm ha]

theorem tau_ground_overlap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ) :
    (tau X*chiProjector A rho k).trace=(X*(coreK A rho k*(coreK A rho k)ᴴ)).trace := by
  rw [tau_pairing,coreK_projector]

#print axioms amplified_outer_coordinates
#print axioms tau_psd
#print axioms tau_trace
#print axioms tau_pairing
#print axioms coreK_projector
#print axioms tau_ground_overlap
end B22Continuation.MPSActualOuterTrace
