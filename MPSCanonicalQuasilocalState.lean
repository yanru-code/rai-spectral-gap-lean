import MPSCenteredBlockPlacement

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
set_option maxHeartbeats 750000
set_option autoImplicit false
namespace B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSPaddingTransport B22Continuation.MPSLocalParent
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSQuasilocalState B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSZeroWitnessLocalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem cast_density (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) {p q : ℕ} (e : p=q) :
    castMat e (localDensity A p rho)=localDensity A q rho := by cases e; rfl

theorem density_traceRight (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) : traceRight (localDensity A (n+1) rho)=localDensity A n rho := by
  ext w v
  exact right_marginal A n rho hu w v

theorem density_traceLeft (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hf : dualTransfer A rho=rho) (n : ℕ) : traceLeft (localDensity A (n+1) rho)=localDensity A n rho := by
  ext w v
  exact left_marginal A n rho hf w v

theorem density_reduce (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho) (n : ℕ) :
    reduce n (localDensity A ((n+1)+(n+1)+1) rho)=localDensity A (n+n+1) rho := by
  rw [reduce,cast_density,density_traceRight A rho hu,density_traceLeft A rho hf]

def canonicalFamily (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho) : DensityFamily (σ:=σ) :=
  fun n => ofMatrix n (localDensity A (n+n+1) rho) (localDensity_psd A _ rho hr) (localDensity_trace_one A rho ht hf _)

@[simp] theorem matrix_canonicalFamily (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho) (n : ℕ) :
    matrix (canonicalFamily A rho hr ht hf n)=localDensity A (n+n+1) rho := by
  exact matrix_ofMatrix _ _ _ _

theorem canonicalFamily_compatible (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) : CenteredCompatible (canonicalFamily A rho hr ht hf) := by
  intro n B
  have hp := congrArg Complex.re (reduce_pairing n (localDensity A ((n+1)+(n+1)+1) rho) B)
  rw [density_reduce A rho hu hf] at hp
  rw [HermitianMatrix.inner_eq_re_trace_mul,HermitianMatrix.inner_eq_re_trace_mul]
  change (HermitianMatrix.toMatrix _ (centeredObservable n B)*matrix (canonicalFamily A rho hr ht hf (n+1))).trace.re=
    (HermitianMatrix.toMatrix _ B*matrix (canonicalFamily A rho hr ht hf n)).trace.re
  rw [matrix_canonicalFamily,matrix_canonicalFamily,
    Matrix.trace_mul_comm (HermitianMatrix.toMatrix _ (centeredObservable n B)),
    Matrix.trace_mul_comm (HermitianMatrix.toMatrix _ B)]
  exact hp.symm

def canonicalState (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) : QuantumState σ :=
  fromFamily (canonicalFamily A rho hr ht hf) (canonicalFamily_compatible A rho hr ht hf hu)

theorem canonicalState_local (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ)
    (B : MPSLocalAlgebraicLimit.LocalMat σ n) :
    (canonicalState A rho hr ht hf hu).functional (localToGlobal n B)=(localDensity A (n+n+1) rho*B).trace := by
  change globalState _ _ (localToGlobal n B)=_
  rw [globalState_local]
  change (matrix (canonicalFamily A rho hr ht hf n)*B).trace=_
  rw [matrix_canonicalFamily]

theorem right_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (localDensity A (n+1) rho*embedRight B).trace=(localDensity A n rho*B).trace := by
  rw [← traceRight_pairing,density_traceRight A rho hu]

theorem left_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hf : dualTransfer A rho=rho) (n : ℕ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (localDensity A (n+1) rho*embedLeft B).trace=(localDensity A n rho*B).trace := by
  rw [← traceLeft_pairing,density_traceLeft A rho hf]

theorem rightPad_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) :
    ∀ k, (localDensity A (s+k) rho*rightPad v k).trace=(localDensity A s rho*v).trace := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rightPad]
    convert (right_expectation A rho hu (s+k) (rightPad v k)).trans ih using 1 <;> congr 3 <;> omega

theorem window_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) :
    ∀ k i, (localDensity A (s+k) rho*window v k i).trace=(localDensity A s rho*v).trace := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [window_zero,rightPad_expectation A rho hu]
    · rw [window_succ]
      convert (left_expectation A rho hf (s+k) (window v k j)).trans (ih j) using 1 <;> congr 3 <;> omega

theorem block_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) (R : ℕ) (hs : s≤R) (i : Fin (R-s+1)) :
    (localDensity A R rho*blockWindow v R hs i).trace=(localDensity A s rho*v).trace := by
  let e : s+(R-s)=R := by omega
  rw [blockWindow,← castMat_pairing e,cast_density]
  exact window_expectation A rho hu hf v (R-s) i

theorem canonicalState_FF (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hff : (h*localDensity A 2 rho).trace=0) :
    IsFF (canonicalState A rho hr ht hf hu) h := by
  intro i
  unfold bondElement
  rw [canonicalState_local]
  change (localDensity A (bondRadius i+bondRadius i+1) rho*
    blockWindow h (bondRadius i+bondRadius i+1) (by have := bondRadius_contains i; omega)
      (MPSActualOBCCompactLimit.bondIndex (bondRadius i) i (bondRadius_contains i))).trace=0
  rw [block_expectation A rho hu hf,Matrix.trace_mul_comm,hff]

theorem canonicalState_eq_omega (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0) :
    canonicalState A rho hr ht hf hu=omega :=
  hunique _ (canonicalState_FF A rho hr ht hf hu h hff)

theorem excited_density_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s : ℕ) :
    excitedProjection A s*localDensity A s rho=0 := by
  have hz : ∀ z : b×b → ℂ, (excitedProjection A s*boundaryMatrix A s)*ᵥz=0 := by
    intro z
    let B : Matrix b b ℂ := fun i j => z (i,j)
    have hb : boundaryMatrix A s*ᵥz=(boundaryMap A s B).ofLp := boundaryMatrix_mulVec A s B
    have hp := groundProjection_fixes A s (show boundaryMap A s B ∈ groundSpace A s from ⟨B,rfl⟩)
    rw [← Matrix.mulVec_mulVec,hb,excitedProjection,Matrix.sub_mulVec,Matrix.one_mulVec,hp,sub_self]
  have he : excitedProjection A s*boundaryMatrix A s=0 := by
    ext w ij
    have hh := congrFun (hz (Pi.single ij 1)) w
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.zero_apply,Matrix.zero_apply] using hh
  rw [localDensity_eq_gram,density,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.zero_mul,Matrix.zero_mul]

/-- The Q_s zero expectation is DERIVED from the literal MPS tensor and true
global FF uniqueness; it is not inserted as a new hypothesis. -/
theorem omega_excited_block_zero (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s n : ℕ) (hs : s≤n+n+1) (i : Fin (n+n+1-s+1)) :
    omega.functional (localToGlobal n (blockWindow (excitedProjection A s) (n+n+1) hs i))=0 := by
  rw [← canonicalState_eq_omega omega h hunique A rho hr ht hf hu hff,
    canonicalState_local,block_expectation A rho hu hf,Matrix.trace_mul_comm,excited_density_zero,Matrix.trace_zero]

#print axioms density_reduce
#print axioms canonicalFamily_compatible
#print axioms canonicalState_local
#print axioms canonicalState_FF
#print axioms canonicalState_eq_omega
#print axioms excited_density_zero
#print axioms omega_excited_block_zero
end B22Continuation.MPSCanonicalQuasilocalState
