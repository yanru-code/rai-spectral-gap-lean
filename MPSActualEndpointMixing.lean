import MPSPairedChannelOrder

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 750000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualEndpointMixing
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSDoubleEndpointChoi
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSWordCPMinorization B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSWordSpan
variable {σ b k : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
    [Fintype k] [DecidableEq k]

/-- `true` is the first physical endpoint; `false` the last physical endpoint.
Thus the old left buffer uses `false` and the old right buffer uses `true`. -/
def endpointMap (A : σ → Matrix b b ℂ) (first : Bool) (j : ℕ)
    (W : Matrix (b×b) (b×b) ℂ) :=
  postCongruence (krausMap (if first then leftKraus A j else rightKraus A j)) W

def endpointB (A : σ → Matrix b b ℂ) (first : Bool) (W : Matrix (b×b) (b×b) ℂ) :=
  whiteB (if first then leftB A else rightB A) W

theorem endpoint_choi (A : σ → Matrix b b ℂ) (first : Bool) (j : ℕ)
    (W : Matrix (b×b) (b×b) ℂ) :
    choi (endpointMap A first j W)=endpointB A first W*wordGram A j*(endpointB A first W)ᴴ := by
  cases first
  · exact whitened_right_congruence A j W
  · exact whitened_left_congruence A j W

theorem endpoint_choi_psd (A : σ → Matrix b b ℂ) (first : Bool) (j : ℕ)
    (W : Matrix (b×b) (b×b) ℂ) : (choi (endpointMap A first j W)).PosSemidef := by
  rw [endpoint_choi]
  exact (Matrix.posSemidef_conjTranspose_mul_self (gamma A j)).mul_mul_conjTranspose_same _

theorem endpoint_limit_psd (A : σ → Matrix b b ℂ) (first : Bool)
    (W S : Matrix (b×b) (b×b) ℂ) (hS : S.PosSemidef) :
    (choi (limitMap (endpointB A first W) S)).PosSemidef := by
  rw [limitMap,choi_fromChoi]
  exact hS.mul_mul_conjTranspose_same _

theorem endpoint_lower_choi (A : σ → Matrix b b ℂ) (first : Bool) (j : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (e : ℝ)
    (hl : (wordGram A j-(1-e) • S).PosSemidef) :
    (choi (endpointMap A first j W)-(1-e) • choi (limitMap (endpointB A first W) S)).PosSemidef := by
  have hh := hl.mul_mul_conjTranspose_same (endpointB A first W)
  simpa only [endpoint_choi,limitMap,choi_fromChoi,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul] using hh

/-- The manuscript's old left/right directions, paired with the literal Choi
permutation. This is a common arbitrary-core amplification, not scalar positivity. -/
theorem old_pair_core_lower (A : σ → Matrix b b ℂ) (jL jR : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (hS : S.PosSemidef) (e : ℝ) (he : e≤1)
    (hL : (wordGram A jL-(1-e) • S).PosSemidef)
    (hR : (wordGram A jR-(1-e) • S).PosSemidef)
    (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ) (hX : X.PosSemidef) :
    (amplify (tensorChannel (endpointMap A false jL W) (endpointMap A true jR W)) X-
      (1-e)^2 • amplify (tensorChannel (limitMap (endpointB A false W) S)
        (limitMap (endpointB A true W) S)) X).PosSemidef :=
  paired_core_lower _ _ _ _ (1-e) (sub_nonneg.mpr he)
    (endpoint_limit_psd A false W S hS) (endpoint_choi_psd A true jR W)
    (endpoint_lower_choi A false jL W S e hL) (endpoint_lower_choi A true jR W S e hR) X hX

/-- Model-derived common error sequence for the actual old pair and new
outside-double endpoint maps. W is arbitrary and fixed; no unitality is asserted. -/
theorem actual_old_new_cp_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r) (hs : wordSpan A r=⊤) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ (∀ j, 0≤eta j) ∧
      ∀ (j : ℕ) (W : Matrix (b×b) (b×b) ℂ)
        (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ), X.PosSemidef →
        ((eta j≤1 →
          (amplify (tensorChannel (endpointMap A false j W) (endpointMap A true j W)) X-
            (1-eta j)^2 • amplify (tensorChannel
              (limitMap (endpointB A false W) ((1 : Matrix b b ℂ) ⊗ₖ rho))
              (limitMap (endpointB A true W) ((1 : Matrix b b ℂ) ⊗ₖ rho))) X).PosSemidef) ∧
        (amplify (postCongruence (krausMap (doubleKraus A j)) W) X-
          (1-eta j) • amplify (limitMap (doubleWhiteB A W) ((1 : Matrix b b ℂ) ⊗ₖ rho)) X).PosSemidef ∧
        ((1+eta j) • amplify (limitMap (doubleWhiteB A W) ((1 : Matrix b b ℂ) ⊗ₖ rho)) X-
          amplify (postCongruence (krausMap (doubleKraus A j)) W) X).PosSemidef) := by
  obtain ⟨d,lambda,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr hs
  let eta : ℕ → ℝ := fun j => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)
  have heta : ∀ j, 0≤eta j := by
    intro j
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hd1.le) _)
  refine ⟨eta,htend,heta,?_⟩
  intro j W X hX
  obtain ⟨hjL,hjU⟩ := hbounds j
  refine ⟨?_,double_core_relative_bounds A j W _ (eta j) hjL hjU X hX⟩
  intro he
  exact old_pair_core_lower A j j W _ (Matrix.PosSemidef.one.kronecker hrho.posSemidef)
    (eta j) he hjL hjL X hX

#print axioms endpoint_choi
#print axioms endpoint_choi_psd
#print axioms endpoint_limit_psd
#print axioms endpoint_lower_choi
#print axioms old_pair_core_lower
#print axioms actual_old_new_cp_bounds
end B22Continuation.MPSActualEndpointMixing
