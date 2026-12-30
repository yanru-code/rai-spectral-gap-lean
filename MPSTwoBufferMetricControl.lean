import MPSActualOuterTrace

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSTwoBufferMetricControl
open B22Continuation.MPSActualOuterTrace B22Continuation.MPSPairedChannelOrder
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSWordNesting B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSWordSpan
variable {i κ : Type*} [Fintype i] [DecidableEq i] [Fintype κ] [DecidableEq κ]

theorem kron_sub (C : Matrix κ κ ℂ) (A B : Matrix i i ℂ) :
    C ⊗ₖ (A-B)=C ⊗ₖ A-C ⊗ₖ B := by
  ext ⟨x,a⟩ ⟨y,bv⟩
  exact mul_sub _ _ _

theorem metric_order_of_norm (M : Matrix i i ℂ) (hM : M.IsHermitian) (eta : ℝ)
    (hn : ‖1-M‖≤eta) :
    (M-(1-eta) • (1 : Matrix i i ℂ)).PosSemidef ∧ ((1+eta) • (1 : Matrix i i ℂ)-M).PosSemidef := by
  let E := (1 : Matrix i i ℂ)-M
  have hE : E.IsHermitian := Matrix.isHermitian_one.sub hM
  have hscale : ((eta-‖E‖) • (1 : Matrix i i ℂ)).PosSemidef := Matrix.PosSemidef.one.smul (sub_nonneg.mpr hn)
  have hl : (‖E‖ • (1 : Matrix i i ℂ)-E).PosSemidef := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      Matrix.le_iff.mp (IsSelfAdjoint.le_algebraMap_norm_self E hE.isSelfAdjoint)
  have hu : (‖E‖ • (1 : Matrix i i ℂ)+E).PosSemidef := by
    simpa only [Algebra.algebraMap_eq_smul_one,norm_neg,sub_neg_eq_add] using
      Matrix.le_iff.mp (IsSelfAdjoint.le_algebraMap_norm_self (-E) hE.neg.isSelfAdjoint)
  constructor
  · have hp := hscale.add hl
    have he : (eta-‖E‖) • (1 : Matrix i i ℂ)+(‖E‖ • 1-E)=M-(1-eta) • 1 := by
      dsimp [E]
      rw [sub_smul,sub_smul,one_smul]
      abel
    rwa [he] at hp
  · have hp := hscale.add hu
    have he : (eta-‖E‖) • (1 : Matrix i i ℂ)+(‖E‖ • 1+E)=(1+eta) • 1-M := by
      dsimp [E]
      rw [sub_smul,add_smul,one_smul]
      abel
    rwa [he] at hp

theorem tensor_metric_order (M : Matrix i i ℂ) (hM : M.PosSemidef) (eta : ℝ)
    (hn : ‖1-M‖≤eta) (he : eta≤1) :
    (M ⊗ₖ M-(1-eta)^2 • (1 : Matrix (i×i) (i×i) ℂ)).PosSemidef ∧
    ((1+eta)^2 • (1 : Matrix (i×i) (i×i) ℂ)-M ⊗ₖ M).PosSemidef := by
  have he0 : 0≤eta := (norm_nonneg _).trans hn
  obtain ⟨hl,hu⟩ := metric_order_of_norm M hM.isHermitian eta hn
  have hlo := tensor_relative_lower M (1 : Matrix i i ℂ) M (1 : Matrix i i ℂ)
    (1-eta) (sub_nonneg.mpr he) Matrix.PosSemidef.one hM hl hl
  have hD : ((1+eta) • (1 : Matrix i i ℂ)).PosSemidef := Matrix.PosSemidef.one.smul (by linarith)
  have hup := tensor_relative_lower ((1+eta) • (1 : Matrix i i ℂ)) M
    ((1+eta) • (1 : Matrix i i ℂ)) M 1 (by norm_num) hM hD
    (by simpa only [one_smul] using hu) (by simpa only [one_smul] using hu)
  refine ⟨by simpa only [Matrix.one_kronecker_one] using hlo,?_⟩
  simpa only [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
    Matrix.one_kronecker_one,one_pow,one_smul,← pow_two] using hup

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem old_metric_gram (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (ell k : ℕ) :
    (oldU A rho ell k)ᴴ*oldU A rho ell k=
      (((actualU A rho ell)ᴴ*actualU A rho ell) ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ
        ((actualU A rho ell)ᴴ*actualU A rho ell) := by
  dsimp [oldU]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

/-- No physical-core dimension factor: this is the original old metric,
not a replacement norm or an assumed tensor-product bound. -/
theorem old_metric_norm (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (ell k : ℕ)
    (eta : ℝ) (he : eta≤1) (hn : ‖1-(actualU A rho ell)ᴴ*actualU A rho ell‖≤eta) :
    ‖1-(oldU A rho ell k)ᴴ*oldU A rho ell k‖≤2*eta+eta^2 := by
  let M := (actualU A rho ell)ᴴ*actualU A rho ell
  let N := (oldU A rho ell k)ᴴ*oldU A rho ell k
  let eps := 2*eta+eta^2
  have he0 : 0≤eta := (norm_nonneg _).trans hn
  obtain ⟨hl,hu⟩ := tensor_metric_order M (Matrix.posSemidef_conjTranspose_mul_self _) eta hn he
  have hN : (((1 : Matrix (Word σ k) (Word σ k) ℂ) ⊗ₖ (M ⊗ₖ M)).submatrix
      (coreOrder (b:=b) (κ:=Word σ k)) (coreOrder (b:=b) (κ:=Word σ k)))=N := by
    rw [show N=(((M ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ))) ⊗ₖ M) from old_metric_gram A rho ell k]
    ext x y
    simp [coreOrder,Matrix.kronecker_apply,mul_comm,mul_left_comm,mul_assoc]
  have ho : (1 : Matrix (Word σ k) (Word σ k) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hlow := (ho.kronecker hl).submatrix (coreOrder (b:=b) (κ:=Word σ k))
  have hupp := (ho.kronecker hu).submatrix (coreOrder (b:=b) (κ:=Word σ k))
  rw [kron_sub,Matrix.kronecker_smul,Matrix.one_kronecker_one] at hlow hupp
  change (((((1 : Matrix (Word σ k) (Word σ k) ℂ) ⊗ₖ (M ⊗ₖ M)).submatrix
    (coreOrder (b:=b) (κ:=Word σ k)) (coreOrder (b:=b) (κ:=Word σ k)))-
    (1-eta)^2 • (1 : Matrix (Word σ k×((b×b)×(b×b))) (Word σ k×((b×b)×(b×b))) ℂ).submatrix
      (coreOrder (b:=b) (κ:=Word σ k)) (coreOrder (b:=b) (κ:=Word σ k)))).PosSemidef at hlow
  change ((1+eta)^2 • (1 : Matrix (Word σ k×((b×b)×(b×b))) (Word σ k×((b×b)×(b×b))) ℂ).submatrix
      (coreOrder (b:=b) (κ:=Word σ k)) (coreOrder (b:=b) (κ:=Word σ k))-
    (((1 : Matrix (Word σ k) (Word σ k) ℂ) ⊗ₖ (M ⊗ₖ M)).submatrix
      (coreOrder (b:=b) (κ:=Word σ k)) (coreOrder (b:=b) (κ:=Word σ k)))).PosSemidef at hupp
  rw [Matrix.submatrix_one_equiv,hN] at hlow hupp
  have hL : (N-(1-eps) • 1).PosSemidef := by
    have hp := hlow.add (Matrix.PosSemidef.one.smul (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg eta)))
    have hc : (1-eta)^2=(1-eps)+2*eta^2 := by dsimp [eps]; ring
    have hm : (N-(1-eta)^2 • 1)+(2*eta^2) • 1=N-(1-eps) • 1 := by rw [hc,add_smul]; abel
    rwa [hm] at hp
  have hU : ((1+eps) • 1-N).PosSemidef := by
    have hc : (1+eta)^2=1+eps := by dsimp [eps]; ring
    rwa [hc] at hupp
  have hp := whitened_metric_norm (1 : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ)
    N Matrix.PosDef.one (Matrix.isHermitian_conjTranspose_mul_self _) eps (by dsimp [eps]; positivity) hL hU
  simpa only [invRoot,CFC.sqrt_one,inv_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hp

#print axioms kron_sub
#print axioms metric_order_of_norm
#print axioms tensor_metric_order
#print axioms old_metric_gram
#print axioms old_metric_norm
end B22Continuation.MPSTwoBufferMetricControl
