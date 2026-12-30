import MPSBufferGroundSupport
import MPSCutMomentBounds

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
open B22Continuation.MPSBufferGroundSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem embedLeft_mul {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    embedLeft (B*C)=embedLeft B*embedLeft C := by
  unfold embedLeft
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem embedRight_mul {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    embedRight (B*C)=embedRight B*embedRight C := by
  unfold embedRight
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem embedLeft_one (n : ℕ) : embedLeft (1 : Matrix (Word σ n) (Word σ n) ℂ)=1 := by
  rw [embedLeft,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem embedRight_one (n : ℕ) : embedRight (1 : Matrix (Word σ n) (Word σ n) ℂ)=1 := by
  rw [embedRight,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem castMat_mul {a c : ℕ} (h : a=c) (B C : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat h (B*C)=castMat h B*castMat h C := by cases h; rfl

theorem rightPad_idempotent {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (hB : B*B=B) :
    ∀ p, rightPad B p*rightPad B p=rightPad B p := by
  intro p
  induction p with
  | zero => exact hB
  | succ p ih => rw [rightPad,← embedRight_mul,ih]

theorem leftPad_idempotent {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (hB : B*B=B) :
    ∀ p, leftPad B p*leftPad B p=leftPad B p := by
  intro p
  induction p with
  | zero => exact hB
  | succ p ih => rw [leftPad,← embedLeft_mul,ih]

/-- Literal padded MPS defect operators are orthogonal projections at all volumes. -/
theorem bufferQ_idempotent (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    leftBufferQ A s a p*leftBufferQ A s a p=leftBufferQ A s a p ∧
    rightBufferQ A s a p*rightBufferQ A s a p=rightBufferQ A s a p := by
  constructor
  · unfold leftBufferQ
    rw [← castMat_mul,rightPad_idempotent _ (excitedProjection_idempotent A (s+a))]
  · unfold rightBufferQ
    rw [← castMat_mul,leftPad_idempotent _ (excitedProjection_idempotent A (s+a))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem commuting_product_projection (L R : Matrix ι ι ℂ)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hLL : L*L=L) (hRR : R*R=R)
    (hc : L*R=R*L) : (L*R).IsHermitian ∧ (L*R)*(L*R)=L*R := by
  constructor
  · change (L*R)ᴴ=L*R
    rw [Matrix.conjTranspose_mul,hL.eq,hR.eq,hc]
  · calc
      _ = L*(R*L)*R := by simp only [Matrix.mul_assoc]
      _ = L*(L*R)*R := by rw [← hc]
      _ = (L*L)*(R*R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLL,hRR]

theorem complementary_product_psd (L R : Matrix ι ι ℂ)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (hLL : L*L=L) (hRR : R*R=R)
    (hc : L*R=R*L) : ((1-L)*(1-R)).PosSemidef := by
  have hLc : ((1 : Matrix ι ι ℂ)-L).IsHermitian := Matrix.isHermitian_one.sub hL
  have hRc : ((1 : Matrix ι ι ℂ)-R).IsHermitian := Matrix.isHermitian_one.sub hR
  have hcomm : ((1 : Matrix ι ι ℂ)-L)*(1-R)=(1-R)*(1-L) := by
    have he : (1-L)*(1-R)-(1-R)*(1-L)=L*R-R*L := by noncomm_ring
    apply sub_eq_zero.mp
    rw [he,hc,sub_self]
  have hp := commuting_product_projection (1-L) (1-R) hLc hRc
    (complement_idempotent hLL) (complement_idempotent hRR) hcomm
  exact hermitian_idempotent_psd hp.1 hp.2

theorem two_projection_mass (rho L R : Matrix ι ι ℂ)
    (hrho : rho.PosSemidef) (hL : L.IsHermitian) (hR : R.IsHermitian)
    (hLL : L*L=L) (hRR : R*R=R) (hc : L*R=R*L) :
    rho.trace.re-(rho*((1-L)+(1-R))).trace.re ≤ (L*R*rho*(L*R)).trace.re := by
  have hp := commuting_product_projection L R hL hR hLL hRR hc
  have ht := B22Continuation.MPSCutProjectionAlgebra.projection_trace_decomposition rho (L*R) hp.2
  have hn := (Complex.nonneg_iff.mp (hrho.trace_mul_nonneg
    (complementary_product_psd L R hL hR hLL hRR hc))).1
  have he : rho*((1-L)+(1-R))-rho*(1-L*R)=rho*((1-L)*(1-R)) := by noncomm_ring
  have hh := congrArg (fun X : Matrix ι ι ℂ => X.trace.re) he
  rw [Matrix.trace_sub,Complex.sub_re] at hh
  have ht' := congrArg Complex.re ht
  rw [Complex.sub_re] at ht'
  linarith

#print axioms embedLeft_mul
#print axioms embedRight_mul
#print axioms embedLeft_one
#print axioms embedRight_one
#print axioms bufferQ_idempotent
#print axioms commuting_product_projection
#print axioms complementary_product_psd
#print axioms two_projection_mass
end B22Continuation.MPSBufferProjectionAlgebra
