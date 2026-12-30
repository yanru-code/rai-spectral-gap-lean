import MPSWordChannelIterates
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCPPowerTrace
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSWordCPMinorization B22Continuation.MPSWordChannelIterates
variable {b : Type*} [Fintype b] [DecidableEq b]

theorem choi_comp (F G : Module.End ℂ (Matrix b b ℂ)) :
    choi (G.comp F)=amplify G (choi F) := rfl

theorem choi_id_psd : (choi (LinearMap.id : Module.End ℂ (Matrix b b ℂ))).PosSemidef := by
  let K : Unit → Matrix b b ℂ := fun _ => 1
  have he : (LinearMap.id : Module.End ℂ (Matrix b b ℂ))=krausMap K := by
    ext X; simp [krausMap,K]
  rw [he,choi_kraus]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem choi_pow_psd (F : Module.End ℂ (Matrix b b ℂ)) (hF : (choi F).PosSemidef) (m : ℕ) :
    (choi (F^m)).PosSemidef := by
  induction m with
  | zero => exact choi_id_psd
  | succ m ih =>
    rw [pow_succ']
    change (choi (F.comp (F^m))).PosSemidef
    rw [choi_comp]
    exact amplify_psd_of_choi F hF _ ih

theorem trace_pow_scaled (F : Module.End ℂ (Matrix b b ℂ)) (c : ℂ)
    (hF : ∀ X, (F X).trace=c*X.trace) (m : ℕ) (X : Matrix b b ℂ) :
    ((F^m) X).trace=c^m*X.trace := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change (F ((F^m) X)).trace=_
    rw [hF,ih,pow_succ]
    ring

theorem trace_choi_scaled (F : Module.End ℂ (Matrix b b ℂ)) (c : ℂ)
    (hF : ∀ X, (F X).trace=c*X.trace) : (choi F).trace=c*(Fintype.card b : ℂ) := by
  change (∑ p : b×b, F (Matrix.single p.1 p.1 1) p.2 p.2)=_
  rw [Fintype.sum_prod_type]
  change (∑ a : b, (F (Matrix.single a a 1)).trace)=_
  simp_rw [hF]
  simp [Matrix.trace,Matrix.diag,Matrix.single,Matrix.of_apply,ite_and,mul_comm]

/-- Dimension-explicit PSD bound used on the residual Choi matrix.
Its dimension is the fixed virtual D², not the growing physical core. -/
theorem psd_trace_upper (J : Matrix b b ℂ) (hJ : J.PosSemidef) :
    (J.trace.re • (1 : Matrix b b ℂ)-J).PosSemidef := by
  let c : ℝ := J.trace.re
  let vals := hJ.isHermitian.eigenvalues
  have ht : c=∑ a : b, vals a := by
    dsimp [c,vals]
    rw [hJ.isHermitian.trace_eq_sum_eigenvalues]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rfl
  have hval : ∀ a, 0≤c-vals a := by
    intro a
    have hh : vals a≤∑ t : b, vals t := Finset.single_le_sum
      (fun t _ => hJ.eigenvalues_nonneg t) (Finset.mem_univ a)
    linarith
  let D : Matrix b b ℂ := Matrix.diagonal (RCLike.ofReal ∘ vals)
  have hd : (c • (1 : Matrix b b ℂ)-D).PosSemidef := by
    have he : c • (1 : Matrix b b ℂ)-D=Matrix.diagonal (fun a => ((c-vals a : ℝ) : ℂ)) := by
      ext a d
      by_cases had : a=d
      · subst d; simp [D,Matrix.diagonal_apply,Function.comp_apply,Matrix.one_apply]
      · simp [D,Matrix.diagonal_apply,Function.comp_apply,Matrix.one_apply,had]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun a => Complex.zero_le_real.mpr (hval a))
  let U : Matrix b b ℂ := hJ.isHermitian.eigenvectorUnitary
  have hu : U*Uᴴ=1 := by
    simpa only [U,coe_star,Matrix.star_eq_conjTranspose] using coe_mul_star_self hJ.isHermitian.eigenvectorUnitary
  have hspec : J=U*D*Uᴴ := by
    simpa only [U,D,vals,conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hJ.isHermitian.spectral_theorem
  have hp := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu,← hspec] at hp
  exact hp

#print axioms choi_comp
#print axioms choi_id_psd
#print axioms choi_pow_psd
#print axioms trace_pow_scaled
#print axioms trace_choi_scaled
#print axioms psd_trace_upper
end B22Continuation.MPSCPPowerTrace
