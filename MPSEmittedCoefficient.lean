import MPSCoreEmissionEnergy
import MPSPreparedGNSGap
import MPSPhysicalCoreWindow

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSEmittedCoefficient
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSEndpointEmission B22Continuation.MPSCoreEmissionEnergy
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSLocalParent
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def coreMatrix {k : ℕ} (Z : Matrix (Word σ k) (b×b) ℂ) (w : Word σ k) : Matrix b b ℂ :=
  fun a c => Z w (c,a)

theorem emitted_entry_matrix (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ)
    (Z : Matrix (Word σ k) (b×b) ℂ) (w : Word σ k) (s p : σ) (c a : b) :
    emitted (endpointEmission A rho) Z (w,(s,p)) (c,a)=
      (leftEmission A rho s*coreMatrix Z w*A p) a c := by
  simp [emitted,endpointEmission,coreMatrix,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem emitted_core_left_action {e v κ : Type*} [Fintype e] [DecidableEq e]
    [Fintype v] [DecidableEq v] [Fintype κ] [DecidableEq κ]
    (K : e → Matrix v v ℂ) (O : Matrix κ κ ℂ) (C : Matrix κ v ℂ) :
    emitted K (O*C)=(O ⊗ₖ (1 : Matrix e e ℂ))*emitted K C := by
  ext ⟨w,s⟩ a
  simp [emitted,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Finset.mul_sum,apply_ite,mul_comm,mul_left_comm,mul_assoc]
  exact Finset.sum_comm

theorem emitted_coefficient (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (k : ℕ) :
    emitted (endpointEmission A rho) (coefficient A rho k)=
      (coefficient A rho (k+2)).submatrix (effectiveWordOrder k).symm id := by
  have hu : IsUnit (CFC.sqrt rho) := (CFC.isUnit_sqrt_iff rho hrho.posSemidef.nonneg).mpr hrho.isUnit
  have hi : invRoot rho*CFC.sqrt rho=1 :=
    Matrix.nonsing_inv_mul (CFC.sqrt rho) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  ext ⟨w,⟨s,p⟩⟩ ⟨c,a⟩
  rw [emitted_entry_matrix]
  have hc : coreMatrix (coefficient A rho k) w=CFC.sqrt rho*wordProduct A w := by
    ext u v
    exact coefficient_entry A rho k w (v,u)
  rw [hc]
  change (leftEmission A rho s*(CFC.sqrt rho*wordProduct A w)*A p) a c=
    coefficient A rho (k+2) (Fin.cons s (Fin.snoc w p)) (c,a)
  rw [coefficient_entry,wordProduct_cons,wordProduct_snoc]
  have he : leftEmission A rho s*(CFC.sqrt rho*wordProduct A w)*A p=
      CFC.sqrt rho*(A s*(wordProduct A w*A p)) := by
    calc
      _ = CFC.sqrt rho*A s*(invRoot rho*CFC.sqrt rho)*wordProduct A w*A p := by
        simp only [leftEmission,Matrix.mul_assoc]
      _ = _ := by simp only [hi,Matrix.mul_one,Matrix.mul_assoc]
  exact congrArg (fun M : Matrix b b ℂ => M a c) he

theorem physical_core_reindex (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    (window O 2 (1 : Fin 3)).submatrix (effectiveWordOrder k).symm (effectiveWordOrder k).symm=
      O ⊗ₖ (1 : Matrix (σ×σ) (σ×σ) ℂ) := by
  have he : window O 2 (1 : Fin 3)=embedLeft (embedRight O) := rfl
  rw [he]
  ext ⟨w,⟨s,p⟩⟩ ⟨v,⟨t,q⟩⟩
  simp [Matrix.submatrix_apply,effectiveWordOrder,embedLeft_entry,embedRight_entry,
    Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq,ite_and]

/-- The ACTUAL prepared vector after both physical endpoints, with the
full non-diagonal rho and every physical/virtual order retained. -/
theorem emitted_prepared (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (k : ℕ) (hspan : MPSWordSpan.wordSpan A k=⊤)
    (Z : Matrix (Word σ k) (b×b) ℂ) :
    emitted (endpointEmission A rho) Z=
      (window (prepareOperator (coefficient A rho k) Z) 2 (1 : Fin 3)*coefficient A rho (k+2)).submatrix
        (effectiveWordOrder k).symm id := by
  let O := prepareOperator (coefficient A rho k) Z
  have hm : O*coefficient A rho k=Z :=
    prepareOperator_mul _ _ (coefficient_column_injective A rho hrho k hspan)
  have ha := emitted_core_left_action (endpointEmission A rho) O (coefficient A rho k)
  rw [hm,emitted_coefficient A rho hrho k,← physical_core_reindex k O,Matrix.submatrix_mul_equiv] at ha
  exact ha

#print axioms emitted_entry_matrix
#print axioms emitted_core_left_action
#print axioms emitted_coefficient
#print axioms physical_core_reindex
#print axioms emitted_prepared
end B22Continuation.MPSEmittedCoefficient
