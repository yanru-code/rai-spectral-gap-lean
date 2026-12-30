import MPSPairedUpperOrder
import MPSTruePeriodicMoments
import MPSOldCompleteMoments

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOldNewMomentRatio
open B22Continuation.MPSWordNesting B22Continuation.MPSFiniteTauCoordinates
open B22Continuation.MPSFinitePlacedEndpoint B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSPairedUpperOrder B22Continuation.MPSActualEndpointMixing
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWhitenedLimitForms B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSActualOuterTrace B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSRelativeChoiOrder B22Continuation.PSDTraceSupport
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_relative_bounds (X U V : Matrix ι ι ℂ) (hX : X.PosSemidef) (c d : ℝ)
    (hl : (U-c • V).PosSemidef) (hu : (d • V-U).PosSemidef) :
    c*(X*V).trace.re≤(X*U).trace.re ∧ (X*U).trace.re≤d*(X*V).trace.re := by
  have h1 := trace_pairing_re_nonneg hX hl
  have h2 := trace_pairing_re_nonneg hX hu
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h1 h2
  constructor <;> linarith

variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
  [Fintype κ] [DecidableEq κ]

def oldMoment (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) : ℝ :=
  (X*(amplify (tensorChannel (endpointMap A false j (actualW rho))
    (endpointMap A true j (actualW rho))) O).submatrix coreOrder coreOrder).trace.re

def commonMoment (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) : ℝ :=
  (placedTau X*amplify (placedDouble A rho) O).trace.re

def newMoment (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (p : ℕ)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) : ℝ :=
  (placedTau X*amplify (placedFinite A rho p) O).trace.re

theorem old_scalar_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (j : ℕ) (e : ℝ) (he : 0≤e) (he1 : e≤1)
    (hgl : (wordGram A j-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hgu : ((1+e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A j).PosSemidef)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) (hX : X.PosSemidef)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) (hO : O.PosSemidef) :
    (1-e)^2*commonMoment A rho X O≤oldMoment A rho j X O ∧
      oldMoment A rho j X O≤(1+e)^2*commonMoment A rho X O := by
  have hl := (old_pair_core_lower A j j (actualW rho) _
    (Matrix.PosSemidef.one.kronecker hrho.posSemidef) e he1 hgl hgl O hO).submatrix
    (coreOrder (b:=b) (κ:=κ))
  have hu := (old_pair_core_upper A j j (actualW rho) _
    (Matrix.PosSemidef.one.kronecker hrho.posSemidef) e (by linarith) hgu hgu O hO).submatrix
    (coreOrder (b:=b) (κ:=κ))
  have hb := scalar_relative_bounds X _ _ hX ((1-e)^2) ((1+e)^2) hl hu
  change (1-e)^2*(X*(amplify (tensorChannel (endpointLimit A rho false)
    (endpointLimit A rho true)) O).submatrix coreOrder coreOrder).trace.re≤oldMoment A rho j X O ∧
    oldMoment A rho j X O≤(1+e)^2*(X*(amplify (tensorChannel (endpointLimit A rho false)
      (endpointLimit A rho true)) O).submatrix coreOrder coreOrder).trace.re at hb
  rw [common_limit_placed_tau_pairing A rho hrho X O] at hb
  exact hb

theorem new_scalar_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (p : ℕ) (f : ℝ)
    (hgl : (wordGram A p-(1-f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hgu : ((1+f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A p).PosSemidef)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) (hX : X.PosSemidef)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) (hO : O.PosSemidef) :
    (1-f)*commonMoment A rho X O≤newMoment A rho p X O ∧
      newMoment A rho p X O≤(1+f)*commonMoment A rho X O := by
  have hb := finite_placed_core_bounds A rho p f hgl hgu O hO
  exact scalar_relative_bounds (placedTau X) _ _ (placed_tau_psd X hX) (1-f) (1+f) hb.1 hb.2

theorem new_scalar_nonneg (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (p : ℕ)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) (hX : X.PosSemidef)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) (hO : O.PosSemidef) :
    0≤newMoment A rho p X O := by
  have hj : (choi (placedFinite A rho p)).PosSemidef := by
    rw [finite_placed_choi]
    exact (Matrix.posSemidef_conjTranspose_mul_self (gamma A p)).mul_mul_conjTranspose_same _
  exact trace_pairing_re_nonneg (placed_tau_psd X hX) (amplify_psd_of_choi _ hj O hO)

/-- Same X, same effective operator and its full square; no trace normalization.
The Gram premises are supplied by the existing model mixing theorem. -/
theorem same_state_ratio (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (j p : ℕ) (e f : ℝ) (he : 0≤e) (he1 : e<1) (hf : 0≤f) (hf1 : f<1)
    (hjl : (wordGram A j-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hju : ((1+e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A j).PosSemidef)
    (hpl : (wordGram A p-(1-f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hpu : ((1+f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A p).PosSemidef)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) (hX : X.PosSemidef)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) (hO : O.PosSemidef)
    (hE : 0<oldMoment A rho j X O) :
    0<newMoment A rho p X O ∧
      newMoment A rho p X (O*O)/newMoment A rho p X O≤
        ((1+f)/(1-f))*((1+e)/(1-e))^2*(oldMoment A rho j X (O*O)/oldMoment A rho j X O) := by
  have hO2 : (O*O).PosSemidef := by
    simpa only [hO.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self O
  have hoE := old_scalar_bounds A rho hrho j e he he1.le hjl hju X hX O hO
  have hoM := old_scalar_bounds A rho hrho j e he he1.le hjl hju X hX (O*O) hO2
  have hnE := new_scalar_bounds A rho p f hpl hpu X hX O hO
  have hnM := new_scalar_bounds A rho p f hpl hpu X hX (O*O) hO2
  have hmn := new_scalar_nonneg A rho p X hX (O*O) hO2
  have hem : 0<1-e := by linarith
  have hfp : 0<1-f := by linarith
  have hep : 0<1+e := by linarith
  have hfm : 0≤1+f := by linarith
  have hcl : oldMoment A rho j X O/(1+e)^2≤commonMoment A rho X O :=
    (div_le_iff₀ (sq_pos_of_pos hep)).mpr (by simpa only [mul_comm] using hoE.2)
  have hmup : commonMoment A rho X (O*O)≤oldMoment A rho j X (O*O)/(1-e)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hem)).mpr (by simpa only [mul_comm] using hoM.1)
  have hel : (1-f)*(oldMoment A rho j X O/(1+e)^2)≤newMoment A rho p X O :=
    (mul_le_mul_of_nonneg_left hcl hfp.le).trans hnE.1
  have hmu : newMoment A rho p X (O*O)≤(1+f)*(oldMoment A rho j X (O*O)/(1-e)^2) :=
    hnM.2.trans (mul_le_mul_of_nonneg_left hmup hfm)
  have hpos : 0<(1-f)*(oldMoment A rho j X O/(1+e)^2) :=
    mul_pos hfp (div_pos hE (sq_pos_of_pos hep))
  refine ⟨lt_of_lt_of_le hpos hel,?_⟩
  calc
    _ ≤ ((1+f)*(oldMoment A rho j X (O*O)/(1-e)^2))/
        ((1-f)*(oldMoment A rho j X O/(1+e)^2)) := div_le_div₀ (hmn.trans hmu) hmu hpos hel
    _ = _ := by
      field_simp [ne_of_gt hem,ne_of_gt hfp,ne_of_gt hep,ne_of_gt hE]
      <;> ring

#print axioms scalar_relative_bounds
#print axioms old_scalar_bounds
#print axioms new_scalar_bounds
#print axioms new_scalar_nonneg
#print axioms same_state_ratio
end B22Continuation.MPSOldNewMomentRatio
