import MPSRelativeGramResidual
import MPSCPResidualIdentity
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 800000
set_option autoImplicit false
namespace B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSWordCPMinorization B22Continuation.MPSWordChannelIterates
open B22Continuation.MPSCPPowerTrace B22Continuation.MPSCPResidualIdentity
open B22Continuation.MPSRelativeGramResidual B22Continuation.MPSCanonicalLowerBound
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def remainderMap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (r j : ℕ) (d : ℝ) :=
  (wordChannel A (j%r)).comp ((MPSCPResidualIdentity.residual (wordChannel A r) (replacement rho) d)^(j/r))

theorem choi_add (F G : Module.End ℂ (Matrix b b ℂ)) :
    choi (F+G)=choi F+choi G := rfl

theorem remainder_cp (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (r j : ℕ) (d : ℝ)
    (hR : (choi (MPSCPResidualIdentity.residual (wordChannel A r) (replacement rho) d)).PosSemidef) :
    (choi (remainderMap A rho r j d)).PosSemidef := by
  rw [remainderMap,choi_comp]
  apply amplify_psd_of_choi
  · rw [choi_wordChannel]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact choi_pow_psd _ hR _

theorem remainder_trace (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1) (r j : ℕ) (d : ℝ)
    (X : Matrix b b ℂ) :
    (remainderMap A rho r j d X).trace=(((1-d)^(j/r) : ℝ) : ℂ)*X.trace := by
  change (wordChannel A (j%r) (((MPSCPResidualIdentity.residual (wordChannel A r) (replacement rho) d)^(j/r)) X)).trace=_
  rw [wordChannel_trace A hu,trace_pow_scaled _ _ (word_residual_trace A rho ht hu r d)]
  simp only [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]

theorem word_remainder_identity (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (r j : ℕ) (d : ℝ) :
    wordChannel A j=(1-(1-d)^(j/r)) • replacement rho+remainderMap A rho r j d := by
  have hj : j=j%r+r*(j/r) := (Nat.mod_add_div j r).symm
  conv_lhs => rw [hj,wordChannel_add,wordChannel_mul,word_residual_power_identity A rho ht hu hf r (j/r) d]
  change wordChannel A (j%r)*((1-(1-d)^(j/r)) • replacement rho+
    (MPSCPResidualIdentity.residual (wordChannel A r) (replacement rho) d)^(j/r))=_
  rw [mul_add,mul_smul_comm]
  have hp : wordChannel A (j%r)*replacement rho=replacement rho := word_comp_replacement A rho hf _
  rw [hp]
  rfl

theorem gram_remainder_identity (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (r j : ℕ) (d : ℝ) :
    wordGram A j=(1-(1-d)^(j/r)) • ((1 : Matrix b b ℂ) ⊗ₖ rho)+
      choi (remainderMap A rho r j d) := by
  rw [← choi_wordChannel,word_remainder_identity A rho ht hu hf r j d,choi_add,choi_real_smul]
  rw [replacement,choi_fromChoi]

theorem floor_div_tendsto (r : ℕ) (hr : 0<r) :
    Tendsto (fun j : ℕ => j/r) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k*r)] with j hj
  exact (Nat.le_div_iff_mul_le hr).mpr hj

/-- Full two-sided relative Gram mixing for every length, derived from actual
word injectivity, canonical normalization and the stationary faithful density.
No mixing or Gram bound is assumed. All constants are fixed virtual-data constants. -/
theorem actual_word_gram_mixing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r) (hs : wordSpan A r=⊤) :
    ∃ d lambda : ℝ, 0<d ∧ d<1 ∧ 0<lambda ∧
      (rho-lambda • (1 : Matrix b b ℂ)).PosSemidef ∧
      (∀ j : ℕ, let eta := (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)
        (wordGram A j-(1-eta) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef ∧
        ((1+eta) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A j).PosSemidef) ∧
      Tendsto (fun j : ℕ => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)) atTop (𝓝 0) := by
  let S : Matrix (b×b) (b×b) ℂ := (1 : Matrix b b ℂ) ⊗ₖ rho
  have hS : S.PosSemidef := Matrix.PosSemidef.one.kronecker hrho.posSemidef
  obtain ⟨d,hd,hd1,hminor⟩ := pd_minorizes_psd (wordGram A r) S (wordGram_posDef A r hs) hS
  have hR : (choi (MPSCPResidualIdentity.residual (wordChannel A r) (replacement rho) d)).PosSemidef := by
    simpa only [MPSCPResidualIdentity.residual,choi_sub,choi_real_smul,choi_wordChannel,replacement,choi_fromChoi] using hminor
  obtain ⟨lambda,hl,hpl⟩ := pd_lower_bound rho hrho
  have hSl : (S-lambda • (1 : Matrix (b×b) (b×b) ℂ)).PosSemidef := by
    have ho : (1 : Matrix b b ℂ).PosSemidef := Matrix.PosSemidef.one
    have hh := ho.kronecker hpl
    simpa only [sub_eq_add_neg,← neg_smul,Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.one_kronecker_one] using hh
  refine ⟨d,lambda,hd,hd1,hl,hpl,?_,?_⟩
  · intro j
    let a : ℝ := (1-d)^(j/r)
    have ha : 0≤a := pow_nonneg (sub_nonneg.mpr hd1.le) _
    have hQ := remainder_cp A rho r j d hR
    have htQ : (choi (remainderMap A rho r j d)).trace.re=(Fintype.card b : ℝ)*a := by
      have hh := trace_choi_scaled (remainderMap A rho r j d) (a : ℂ) (remainder_trace A rho ht hu r j d)
      rw [hh]
      have he : (a:ℂ)*(Fintype.card b:ℂ)=(((Fintype.card b:ℝ)*a:ℝ):ℂ) := by
        push_cast
        ring
      rw [he]
      rfl
    have hb := relative_bounds_from_residual S _ hS hQ lambda (Fintype.card b : ℝ) a
      hl (Nat.cast_nonneg _) ha hSl htQ
    dsimp only
    rw [gram_remainder_identity A rho ht hu hf r j d]
    exact hb
  · have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1.le) (by linarith : 1-d<1)).comp (floor_div_tendsto r hr)
    simpa using hp.const_mul (1+(Fintype.card b : ℝ)/lambda)

#print axioms remainder_cp
#print axioms remainder_trace
#print axioms word_remainder_identity
#print axioms gram_remainder_identity
#print axioms floor_div_tendsto
#print axioms actual_word_gram_mixing
end B22Continuation.MPSActualWordGramMixing
