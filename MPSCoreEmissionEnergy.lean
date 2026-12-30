import MPSEndpointEmission
import MPSActualOuterTrace

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCoreEmissionEnergy
open B22Continuation.MPSEndpointEmission B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.PSDTraceSupport B22Continuation.QFaceBoundaryBounds
variable {κ e v : Type*} [Fintype κ] [DecidableEq κ] [Fintype e] [DecidableEq e]
  [Fintype v] [DecidableEq v]

def coreStack (K : e → Matrix v v ℂ) : Matrix ((κ×e)×v) (κ×v) ℂ :=
  fun p q => if p.1.1=q.1 then K p.1.2 p.2 q.2 else 0

def column (Z : Matrix κ v ℂ) : Matrix (κ×v) Unit ℂ := fun p _ => Z p.1 p.2

def pureMatrix (Z : Matrix κ v ℂ) := column Z*(column Z)ᴴ

def emitted (K : e → Matrix v v ℂ) (Z : Matrix κ v ℂ) : Matrix (κ×e) v ℂ :=
  fun p a => ∑ u, K p.2 a u*Z p.1 u

theorem core_amplify_emission (K : e → Matrix v v ℂ)
    (X : Matrix (κ×e) (κ×e) ℂ) :
    amplify (emissionChannel K) X=(coreStack K)ᴴ*(X ⊗ₖ (1 : Matrix v v ℂ))*coreStack K := by
  ext ⟨w,a⟩ ⟨z,b⟩
  simp [amplify,emissionChannel,emissionStack,coreStack,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,apply_ite,ite_and,mul_comm,mul_left_comm,mul_assoc]

theorem emitted_column_action (K : e → Matrix v v ℂ) (Z : Matrix κ v ℂ)
    (p : κ×e) (a : v) : (coreStack (κ:=κ) K*column Z) (p,a) ()=emitted K Z p a := by
  simp [coreStack,column,emitted,Matrix.mul_apply,Fintype.sum_prod_type,apply_ite]

theorem emitted_partial_trace (K : e → Matrix v v ℂ) (Z : Matrix κ v ℂ) :
    partialTraceRight ((coreStack K*column Z)*(coreStack K*column Z)ᴴ)=emitted K Z*(emitted K Z)ᴴ := by
  ext p q
  change (∑ a : v,∑ u : Unit,(coreStack (κ:=κ) K*column Z) (p,a) u*
    star ((coreStack (κ:=κ) K*column Z) (q,a) u))=
    ∑ a : v,emitted K Z p a*star (emitted K Z q a)
  simp only [Fintype.sum_unique]
  simp only [show (default : Unit)=() from Subsingleton.elim _ _,emitted_column_action]

theorem emitted_energy_trace (K : e → Matrix v v ℂ) (Z : Matrix κ v ℂ)
    (X : Matrix (κ×e) (κ×e) ℂ) :
    (emitted K Z*(emitted K Z)ᴴ*X).trace=(pureMatrix Z*amplify (emissionChannel K) X).trace := by
  rw [← emitted_partial_trace,partial_trace_right_pairing,core_amplify_emission]
  let S : Matrix ((κ×e)×v) (κ×v) ℂ := coreStack K
  let C := column Z
  change ((S*C)*(S*C)ᴴ*(X ⊗ₖ (1 : Matrix v v ℂ))).trace=
    (C*Cᴴ*(Sᴴ*(X ⊗ₖ (1 : Matrix v v ℂ))*S)).trace
  have he : (S*C)*(S*C)ᴴ*(X ⊗ₖ (1 : Matrix v v ℂ))=
      S*(C*Cᴴ*Sᴴ*(X ⊗ₖ (1 : Matrix v v ℂ))) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

#print axioms core_amplify_emission
#print axioms emitted_column_action
#print axioms emitted_partial_trace
#print axioms emitted_energy_trace
end B22Continuation.MPSCoreEmissionEnergy
