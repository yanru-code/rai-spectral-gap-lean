import MPSAuxiliaryShiftPropagation
import MPSMatrixFamilyRigidity
import MPSManuscriptCoordinates
import MPSWhiteningTensorFormula

noncomputable section
open Matrix
open scoped Kronecker
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace B22Continuation.MPSAuxiliaryBlockRigidity
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSDisjointPadding
open B22Continuation.MPSLocalParent B22Continuation.MPSRightBufferBound
open B22Continuation.MPSPaddingTransport B22Continuation.MPSWhiteningTensorFormula
open B22Continuation.MPSAuxiliaryShiftPropagation B22Continuation.MPSMatrixFamilyRigidity
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def actionWord (A : σ → Matrix b b ℂ) {n : ℕ}
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (w : Word σ n) : Matrix b b ℂ :=
  ∑ v,Y w v • wordProduct A v

theorem gamma_mulVec_boundary (A : σ → Matrix b b ℂ) (n : ℕ) (B : Matrix b b ℂ) :
    gamma A n*ᵥ(fun ij : b×b => B ij.2 ij.1)=(boundaryMap A n B).ofLp := by
  funext w
  simp only [Matrix.mulVec,dotProduct,gamma,boundaryMap,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem ground_fixes_gamma (A : σ → Matrix b b ℂ) (n : ℕ) :
    groundProjection A n*gamma A n=gamma A n := by
  ext w ij
  have hc : (fun v => gamma A n v ij)=
      (boundaryMap A n (Matrix.single ij.2 ij.1 1)).ofLp := by
    funext v
    simp [boundaryMap,gamma,Matrix.trace_single_mul]
  change (groundProjection A n*ᵥ(fun v => gamma A n v ij)) w=gamma A n w ij
  rw [hc]
  exact (congrFun (groundProjection_fixes A n (show boundaryMap A n (Matrix.single ij.2 ij.1 1)∈groundSpace A n from ⟨_,rfl⟩)) w).trans (congrFun hc w).symm

theorem gamma_zero_to_projection (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ) (hB : B*gamma A n=0) :
    B*groundProjection A n=0 := by
  apply annihilation_projection_product A n
  rintro v ⟨X,rfl⟩
  rw [← gamma_mulVec_boundary,Matrix.mulVec_mulVec,hB,Matrix.zero_mulVec]

theorem block_left_gamma (A : σ → Matrix b b ℂ) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (u v : Word σ n) (ij : b×b) :
    (blockLeft Y n*gamma A (n+n)) (Fin.append u v) ij=
      (actionWord A Y u*wordProduct A v) ij.1 ij.2 := by
  have hs (x y : Word σ n) : (Fin.appendEquiv n n).symm (Fin.append x y)=(x,y) :=
    (Fin.appendEquiv n n).symm_apply_apply (x,y)
  have ha (z : Word σ n×Word σ n) : Fin.appendEquiv n n z=Fin.append z.1 z.2 := rfl
  change (∑ w : Word σ (n+n),blockLeft Y n (Fin.append u v) w*gamma A (n+n) w ij)=_
  rw [← (Fin.appendEquiv n n).sum_comp]
  simp only [Fintype.sum_prod_type,ha,hs,blockLeft,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,gamma]
  change (∑ u',∑ v',Y u u'*(if v=v' then 1 else 0)*wordProduct A (Fin.append u' v') ij.1 ij.2)=_
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]
  simp only [wordProduct_append,actionWord,Finset.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem block_right_gamma (A : σ → Matrix b b ℂ) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (u v : Word σ n) (ij : b×b) :
    (blockRight n Y*gamma A (n+n)) (Fin.append u v) ij=
      (wordProduct A u*actionWord A Y v) ij.1 ij.2 := by
  have hs (x y : Word σ n) : (Fin.appendEquiv n n).symm (Fin.append x y)=(x,y) :=
    (Fin.appendEquiv n n).symm_apply_apply (x,y)
  have ha (z : Word σ n×Word σ n) : Fin.appendEquiv n n z=Fin.append z.1 z.2 := rfl
  change (∑ w : Word σ (n+n),blockRight n Y (Fin.append u v) w*gamma A (n+n) w ij)=_
  rw [← (Fin.appendEquiv n n).sum_comp]
  simp only [Fintype.sum_prod_type,ha,hs,blockRight,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,gamma]
  change (∑ u',∑ v',(if u=u' then 1 else 0)*Y v v'*wordProduct A (Fin.append u' v') ij.1 ij.2)=_
  simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  simp only [wordProduct_append,actionWord,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

/-- Injective-block rigidity is proved by finite algebra, without invoking
clustering, uniqueness of an infinite state or a physical spectral gap. -/
theorem injective_shift_scalar (A : σ → Matrix b b ℂ) (n : ℕ)
    (hspan : wordSpan A n=⊤) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A (n+1),(MPSBoundaryTensor.embedLeft Y-MPSBoundaryTensor.embedRight Y)*ᵥv.ofLp=0) :
    ∃ c : ℂ,(Y-c • (1 : Matrix (Word σ n) (Word σ n) ℂ))*groundProjection A n=0 := by
  have hlong := end_shift_on_ground A n Y hz n
  have hP := annihilation_projection_product A (n+n) _ hlong
  have hGamma : (leftPad Y n-rightPad Y n)*gamma A (n+n)=0 := by
    rw [← ground_fixes_gamma A (n+n),← Matrix.mul_assoc,hP,Matrix.zero_mul]
  have hl : leftPad Y n=blockRight n Y := leftPad_block (n:=n) Y
  have hr : rightPad Y n=blockLeft Y n := rightPad_block Y n
  rw [hl,hr,Matrix.sub_mul] at hGamma
  have hrel (u v : Word σ n) : wordProduct A u*actionWord A Y v=actionWord A Y u*wordProduct A v := by
    ext i j
    have he := congrArg (fun M => M (Fin.append u v) (i,j)) hGamma
    simpa only [Matrix.sub_apply,Matrix.zero_apply,block_left_gamma,block_right_gamma,sub_eq_zero] using he
  obtain ⟨c,hc⟩ := full_span_intertwining_scalar (fun u : Word σ n => wordProduct A u) (actionWord A Y) hspan hrel
  have hY : Y*gamma A n=c • gamma A n := by
    ext w ij
    have he := congrArg (fun M : Matrix b b ℂ => M ij.1 ij.2) (hc w)
    simpa only [actionWord,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,gamma,smul_eq_mul] using he
  refine ⟨c,gamma_zero_to_projection A n _ ?_⟩
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hY,sub_self]

#print axioms gamma_mulVec_boundary
#print axioms ground_fixes_gamma
#print axioms gamma_zero_to_projection
#print axioms block_left_gamma
#print axioms block_right_gamma
#print axioms injective_shift_scalar
end B22Continuation.MPSAuxiliaryBlockRigidity
