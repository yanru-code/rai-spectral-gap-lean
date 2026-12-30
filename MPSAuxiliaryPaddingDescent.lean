import MPSAuxiliaryBlockRigidity
import MPSCanonicalQuasilocalState

noncomputable section
open Matrix
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace B22Continuation.MPSAuxiliaryPaddingDescent
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSPaddingTransport B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalDensity
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSAuxiliaryBlockRigidity B22Continuation.MPSAuxiliaryShiftPropagation
open B22Continuation.MPSWordSpan B22Continuation.MPSWordEndpointChoi
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem pad_complex_smul {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (c : ℂ) :
    ∀ k,rightPad (c • B) k=c • rightPad B k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change rightHom (n+k) (rightPad (c • B) k)=c • rightHom (n+k) (rightPad B k)
    rw [ih,map_smul]

theorem pad_star {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ k,rightPad Bᴴ k=(rightPad B k)ᴴ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change rightHom (n+k) (rightPad Bᴴ k)=star (rightHom (n+k) (rightPad B k))
    rw [ih]
    exact map_star (rightHom (n+k)) _

theorem density_ground_support (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (n : ℕ) :
    groundProjection A n*localDensity A n rho=localDensity A n rho := by
  rw [← manuscriptDensity_eq,manuscriptDensity]
  change groundProjection A n*(gamma A n*manuscriptWeight rho*(gamma A n)ᴴ)=_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ground_fixes_gamma]
  rfl

theorem padding_ground_zero_descends (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (hu : (∑ a,A a*(A a)ᴴ)=1) (n k : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : rightPad B k*groundProjection A (n+k)=0) : B*groundProjection A n=0 := by
  have hD : rightPad B k*localDensity A (n+k) rho=0 := by
    rw [← density_ground_support A rho (n+k),← Matrix.mul_assoc,hz,Matrix.zero_mul]
  have ht : ((Bᴴ*B)*localDensity A n rho).trace=0 := by
    rw [Matrix.trace_mul_comm,← rightPad_expectation A rho hu (Bᴴ*B) k,
      Matrix.trace_mul_comm,rightPad_mul,pad_star,Matrix.mul_assoc,hD,Matrix.mul_zero,Matrix.trace_zero]
  have ht' : ((Bᴴ*B)*(boundaryMatrix A n*virtualWeight rho*(boundaryMatrix A n)ᴴ)).trace=0 := by
    simpa only [localDensity_eq_gram,density] using ht
  have hZ := annihilates_of_weighted_trace_zero (boundaryMatrix A n) (virtualWeight rho)
    (virtualWeight_posDef rho hrho) (Bᴴ*B) (Matrix.posSemidef_conjTranspose_mul_self B) ht'
  have hgram : (B*boundaryMatrix A n)ᴴ*(B*boundaryMatrix A n)=0 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B,hZ,Matrix.mul_zero]
  have hBPhi := Matrix.conjTranspose_mul_self_eq_zero.mp hgram
  apply annihilation_projection_product A n
  rintro v ⟨X,rfl⟩
  rw [← boundaryMatrix_mulVec,Matrix.mulVec_mulVec,hBPhi,Matrix.zero_mulVec]

/-- Arbitrary local lengths, including lengths below injectivity. Padding
up to a full-span block is removed by exact marginal faithfulness. -/
theorem all_lengths_shift_scalar (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (hu : (∑ a,A a*(A a)ᴴ)=1) (r : ℕ)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A (n+1),(MPSBoundaryTensor.embedLeft Y-MPSBoundaryTensor.embedRight Y)*ᵥv.ofLp=0) :
    ∃ c : ℂ,(Y-c • (1 : Matrix (Word σ n) (Word σ n) ℂ))*groundProjection A n=0 := by
  have hs := rightPad_preserves_shift A n Y hz r
  obtain ⟨c,hc⟩ := injective_shift_scalar A (n+r) (hspan _ (by omega)) (rightPad Y r) hs
  refine ⟨c,padding_ground_zero_descends A rho hrho hu n r _ ?_⟩
  rw [rightPad_sub,pad_complex_smul,rightPad_one]
  exact hc

#print axioms pad_complex_smul
#print axioms pad_star
#print axioms density_ground_support
#print axioms padding_ground_zero_descends
#print axioms all_lengths_shift_scalar
end B22Continuation.MPSAuxiliaryPaddingDescent
