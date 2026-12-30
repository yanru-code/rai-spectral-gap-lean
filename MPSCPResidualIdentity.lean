import MPSWordChannelIterates

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCPResidualIdentity
open B22Continuation.MPSWordCPMinorization B22Continuation.MPSWordChannelIterates
open B22Continuation.MPSWordNesting B22Continuation.MPSFixedPointFaithfulness
variable {b : Type*} [Fintype b] [DecidableEq b]

def residual (F P : Module.End ℂ (Matrix b b ℂ)) (d : ℝ) := F-d • P

theorem projection_residual_power (F P : Module.End ℂ (Matrix b b ℂ))
    (hPF : P*F=P) (hPP : P*P=P) (d : ℝ) (m : ℕ) :
    P*(residual F P d)^m=(1-d)^m • P := by
  have hPR : P*residual F P d=(1-d) • P := by
    rw [residual,mul_sub,mul_smul_comm,hPF,hPP]
    simpa only [one_smul] using (sub_smul (1:ℝ) d P).symm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,hPR,smul_smul,pow_succ]

theorem residual_power_identity (F P : Module.End ℂ (Matrix b b ℂ))
    (hFP : F*P=P) (hPF : P*F=P) (hPP : P*P=P) (d : ℝ) (m : ℕ) :
    F^m=(1-(1-d)^m) • P+(residual F P d)^m := by
  let R := residual F P d
  have hF : F=R+d • P := by dsimp [R,residual]; abel
  have hPR := projection_residual_power F P hPF hPP d
  change F^m=(1-(1-d)^m) • P+R^m
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      F^(m+1)=F*F^m := pow_succ' F m
      _ = (1-(1-d)^m) • P+(R+d • P)*R^m := by
        rw [ih,mul_add,mul_smul_comm,hFP,hF]
      _ = ((1-(1-d)^m)+d*(1-d)^m) • P+R^(m+1) := by
        rw [add_mul,smul_mul_assoc,hPR,smul_smul,← pow_succ']
        rw [add_smul]
        abel
      _ = (1-(1-d)^(m+1)) • P+R^(m+1) := by
        congr 1
        rw [pow_succ]
        ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem word_residual_power_identity (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (r m : ℕ) (d : ℝ) :
    (wordChannel A r)^m=(1-(1-d)^m) • replacement rho+
      (residual (wordChannel A r) (replacement rho) d)^m :=
  residual_power_identity _ _ (word_comp_replacement A rho hf r)
    (replacement_comp_word A hu rho r) (replacement_idempotent rho ht) d m

theorem word_residual_trace (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1) (r : ℕ) (d : ℝ) (X : Matrix b b ℂ) :
    (residual (wordChannel A r) (replacement rho) d X).trace=(1-(d : ℂ))*X.trace := by
  change (wordChannel A r X-d • replacement rho X).trace=_
  rw [Matrix.trace_sub,Matrix.trace_smul,wordChannel_trace A hu,replacement_apply,Matrix.trace_smul,ht,smul_eq_mul,mul_one]
  simp only [Complex.real_smul]
  ring

#print axioms projection_residual_power
#print axioms residual_power_identity
#print axioms word_residual_power_identity
#print axioms word_residual_trace
end B22Continuation.MPSCPResidualIdentity
