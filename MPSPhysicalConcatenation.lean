import MPSWhiteningTensorFormula

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPhysicalConcatenation
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSWhiteningPullback
open B22Continuation.MPSWhiteningTensorFormula B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- The manuscript's literal outer identity ⊗ chi_k, with the exact inner
order b,w,c of the old virtual/core coordinates. -/
def coreK (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) :
    Matrix (((b×b)×Word σ k)×(b×b)) (b×b) ℂ :=
  fun z ad => if z.1.1.1=ad.1 ∧ z.2.2=ad.2
    then coefficient A rho k z.1.2 (z.2.1,z.1.1.2) else 0

theorem coreK_isometry (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho) (k : ℕ) :
    (coreK A rho k)ᴴ*coreK A rho k=1 := by
  have htrace : ((coefficient A rho k)ᴴ*coefficient A rho k).trace=1 := by
    rw [Matrix.trace_mul_comm,coefficient_reduced_density A rho hrho,localDensity_trace_one A rho ht hf]
  have hsum : (∑ c : b, ∑ d : b, ∑ w : Word σ k,
      star (coefficient A rho k w (c,d))*coefficient A rho k w (c,d))=1 := by
    simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] using htrace
  ext ⟨a,d⟩ ⟨a',d'⟩
  by_cases ha : a=a'
  · subst a'
    by_cases hd : d=d'
    · subst d'
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coreK,Fintype.sum_prod_type]
      simp [apply_ite,ite_and,Matrix.one_apply]
      calc
        _ = (∑ d : b, ∑ c : b, ∑ w : Word σ k, star (coefficient A rho k w (c,d))*coefficient A rho k w (c,d)) := by
          apply Finset.sum_congr rfl
          intro d hd
          exact Finset.sum_comm
        _ = (∑ c : b, ∑ d : b, ∑ w : Word σ k, star (coefficient A rho k w (c,d))*coefficient A rho k w (c,d)) := Finset.sum_comm
        _ = 1 := hsum
    · simp [Matrix.mul_apply,Matrix.conjTranspose_apply,coreK,Fintype.sum_prod_type,
        apply_ite,ite_and,Matrix.one_apply,hd,Ne.symm hd]
  · simp [Matrix.mul_apply,Matrix.conjTranspose_apply,coreK,Fintype.sum_prod_type,
      apply_ite,ite_and,Matrix.one_apply,ha,Ne.symm ha]

/-- Exact concatenation with non-diagonal faithful rho; no approximate range
identification and no loss of a complex conjugate or rho factor. -/
theorem physical_concatenation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) :
    oldU A rho ell k*coreK A rho k=actualU A rho (ell+(k+ell)) := by
  have hu : IsUnit (CFC.sqrt rho) := (CFC.isUnit_sqrt_iff rho hrho.posSemidef.nonneg).mpr hrho.isUnit
  have hi : invRoot rho*CFC.sqrt rho=1 :=
    Matrix.nonsing_inv_mul (CFC.sqrt rho) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  ext u ⟨a,d⟩
  obtain ⟨⟨⟨x,w⟩,y⟩,he⟩ := (tripleSplit ell k).symm.surjective u
  subst u

  have hUK : (oldU A rho ell k*coreK A rho k) ((tripleSplit ell k).symm ((x,w),y)) (a,d)=
      ∑ bv : b, ∑ cv : b, actualU A rho ell x (a,bv)*
        coefficient A rho k w (cv,bv)*actualU A rho ell y (cv,d) := by
    simp [oldU,coreK,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.kronecker_apply,Matrix.one_apply,apply_ite,ite_and,mul_assoc,mul_comm,mul_left_comm]
  rw [hUK]
  conv_rhs => rw [actualU_entry A rho hrho]
  change (∑ bv : b, ∑ cv : b, actualU A rho ell x (a,bv)*
      coefficient A rho k w (cv,bv)*actualU A rho ell y (cv,d))=
    (wordProduct A (Fin.append x (Fin.append w y))*invRoot rho) a d
  rw [wordProduct_append,wordProduct_append]
  simp_rw [actualU_entry A rho hrho,coefficient_entry]
  calc
    _ = ((wordProduct A x*invRoot rho)*((CFC.sqrt rho*wordProduct A w)*
        (wordProduct A y*invRoot rho))) a d := by
      have hh : ∀ (B C D : Matrix b b ℂ),
          (∑ bv : b, ∑ cv : b, B a bv*C bv cv*D cv d)=(B*(C*D)) a d := by
        intro B C D
        simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]
      exact hh _ _ _
    _ = _ := by
      have hm : (wordProduct A x*invRoot rho)*((CFC.sqrt rho*wordProduct A w)*
          (wordProduct A y*invRoot rho))=
          (wordProduct A x*(wordProduct A w*wordProduct A y))*invRoot rho := by
        calc
          _ = wordProduct A x*(invRoot rho*CFC.sqrt rho)*wordProduct A w*wordProduct A y*invRoot rho := by
            simp only [Matrix.mul_assoc]
          _ = _ := by rw [hi,Matrix.mul_one]; simp only [Matrix.mul_assoc]
      exact congrArg (fun Y : Matrix b b ℂ => Y a d) hm

#print axioms coreK_isometry
#print axioms physical_concatenation
end B22Continuation.MPSPhysicalConcatenation
