import MPSAuxiliaryPaddingDescent
import MPSRawAuxiliaryGroundConstraint

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace B22Continuation.MPSPointwiseAuxiliaryFace
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSWordSpan
open B22Continuation.MPSAuxiliaryPaddingDescent B22Continuation.MPSRawAuxiliaryGroundConstraint
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSConservativeSoundness B22Continuation.QFaceBoundaryBounds
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem normalized_shift_scalar (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (n : ℕ) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A (n+1),(embedLeft Y-embedRight Y)*ᵥv.ofLp=0) :
    (Y-(Y*localDensity A n rho).trace • (1 : Matrix (Word σ n) (Word σ n) ℂ))*groundProjection A n=0 := by
  obtain ⟨c,hc⟩ := all_lengths_shift_scalar A rho hrho hu r hspan n Y hz
  have hD : (Y-c • (1 : Matrix (Word σ n) (Word σ n) ℂ))*localDensity A n rho=0 := by
    rw [← density_ground_support A rho n,← Matrix.mul_assoc,hc,Matrix.zero_mul]
  have htr := congrArg Matrix.trace hD
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    localDensity_trace_one A rho ht hf,smul_eq_mul,mul_one,Matrix.trace_zero,sub_eq_zero] at htr
  rwa [htr]

theorem centered_hermitian (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosSemidef)
    (n : ℕ) (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian) :
    (Y-(Y*localDensity A n rho).trace • (1 : Matrix (Word σ n) (Word σ n) ℂ)).IsHermitian := by
  have hstar : star (Y*localDensity A n rho).trace=(Y*localDensity A n rho).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hY.eq,
      (localDensity_psd A n rho hrho).isHermitian.eq,Matrix.trace_mul_comm]
  change (Y-(Y*localDensity A n rho).trace • (1 : Matrix (Word σ n) (Word σ n) ℂ))ᴴ=_
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hY.eq,Matrix.conjTranspose_one,hstar]

/-- Pointwise, including raw levels below the injectivity length. No
infinite-state uniqueness or physical-gap premise occurs in this result. -/
theorem pointwise_auxiliary_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian)
    (hcert : (conservativeSlack h (n+1) (by omega) delta Y).PosSemidef) :
    let Z := Y-(Y*localDensity A n rho).trace • (1 : Matrix (Word σ n) (Word σ n) ℂ)
    Z.IsHermitian ∧ Z*groundProjection A n=0 ∧ groundProjection A n*Z=0 ∧
      Z=excitedProjection A n*Z*excitedProjection A n ∧
      conservativeSlack h (n+1) (by omega) delta Z=conservativeSlack h (n+1) (by omega) delta Y := by
  let c := (Y*localDensity A n rho).trace
  let Z := Y-c • (1 : Matrix (Word σ n) (Word σ n) ℂ)
  have hz := raw_coboundary_ground_zero A rho hrho hu hf h hh hff n hn delta Y hcert
  have hv : ∀ v ∈ groundSpace A (n+1),(embedLeft Y-embedRight Y)*ᵥv.ofLp=0 := by
    intro v hv
    rw [← groundProjection_fixes A (n+1) hv,Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]
  have hright : Z*groundProjection A n=0 := normalized_shift_scalar A rho hrho ht hu hf r hspan n Y hv
  have hZ : Z.IsHermitian := centered_hermitian A rho hrho.posSemidef n Y hY
  have hleft : groundProjection A n*Z=0 := by
    simpa only [Matrix.conjTranspose_mul,hZ.eq,(groundProjection_hermitian A n).eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hright
  have hface : Z=excitedProjection A n*Z*excitedProjection A n :=
    supported_constraint_on_face hZ (excitedProjection_hermitian A n)
      (by simpa only [excitedProjection,sub_sub_cancel] using hright)
  have hL : embedLeft Z=embedLeft Y-c • (1 : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := by
    change leftHom n (Y-c • 1)=leftHom n Y-c • 1
    rw [map_sub,map_smul,map_one]
  have hR : embedRight Z=embedRight Y-c • (1 : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := by
    change rightHom n (Y-c • 1)=rightHom n Y-c • 1
    rw [map_sub,map_smul,map_one]
  have hco : embedLeft Z-embedRight Z=embedLeft Y-embedRight Y := by rw [hL,hR];abel
  refine ⟨hZ,hright,hleft,hface,?_⟩
  change conservativeSlack h (n+1) (by omega) delta Z=conservativeSlack h (n+1) (by omega) delta Y
  change _+(embedLeft Z-embedRight Z)=_+(embedLeft Y-embedRight Y)
  rw [hco]

#print axioms normalized_shift_scalar
#print axioms centered_hermitian
#print axioms pointwise_auxiliary_face
end B22Continuation.MPSPointwiseAuxiliaryFace
