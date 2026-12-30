import MPSTwoBufferWhitening

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPhysicalFilteredPullback
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent B22Continuation.MPSRightBufferBound
open B22Continuation.MPSWhiteningPullback B22Continuation.MPSTwoBufferWhitening
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def endFilter (A : σ → Matrix b b ℂ) (ell k : ℕ) :=
  rightPad (groundProjection A ell) (k+ell)*leftPad (groundProjection A ell) (k+ell)

def filtered (A : σ → Matrix b b ℂ) (ell k : ℕ)
    (sigma0 : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ) :=
  endFilter A ell k*sigma0*(endFilter A ell k)ᴴ

theorem actual_endFilter_factor (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) (hs : wordSpan A ell=⊤) :
    oldU A rho ell k*oldV A rho ell k=endFilter A ell k := by
  rw [oldUV A rho hrho ell k hs]
  exact (physical_filter_factor A ell k).symm

theorem actual_oldU_injective (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) (hs : wordSpan A ell=⊤) :
    Function.Injective (oldU A rho ell k).mulVec := by
  have hh : Function.LeftInverse (oldV A rho ell k).mulVec (oldU A rho ell k).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec,oldVU A rho hrho ell k hs,Matrix.one_mulVec]
  exact hh.injective

/-- Literal physical two-buffer support is derived from the computed factor,
not imposed on the manuscript. sigma0 can be its normalized feasible witness. -/
theorem actual_filtered_support (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) (hs : wordSpan A ell=⊤)
    (sigma0 : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ) :
    (oldU A rho ell k*leftInverse (oldU A rho ell k))*filtered A ell k sigma0=
      filtered A ell k sigma0 := by
  let U := oldU A rho ell k
  let V := oldV A rho ell k
  have hLU := leftInverse_mul U (actual_oldU_injective A rho hrho ell k hs)
  have hE : U*V=endFilter A ell k := actual_endFilter_factor A rho hrho ell k hs
  have hLE : (U*leftInverse U)*endFilter A ell k=endFilter A ell k := by
    rw [← hE]
    calc
      _ = U*(leftInverse U*U)*V := by simp only [Matrix.mul_assoc]
      _ = U*V := by rw [hLU,Matrix.mul_one]
  change (U*leftInverse U)*(endFilter A ell k*sigma0*(endFilter A ell k)ᴴ)=_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hLE]
  rfl

theorem actual_filtered_reconstruction (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) (hs : wordSpan A ell=⊤)
    (sigma0 : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ)
    (hsigma0 : sigma0.PosSemidef) :
    let U := oldU A rho ell k
    let sigma := filtered A ell k sigma0
    (pullback U sigma).PosSemidef ∧ U*pullback U sigma*Uᴴ=sigma := by
  exact pullback_reconstruct _ _ (hsigma0.mul_mul_conjTranspose_same _)
    (actual_filtered_support A rho hrho ell k hs sigma0)

#print axioms actual_endFilter_factor
#print axioms actual_oldU_injective
#print axioms actual_filtered_support
#print axioms actual_filtered_reconstruction
end B22Continuation.MPSPhysicalFilteredPullback
