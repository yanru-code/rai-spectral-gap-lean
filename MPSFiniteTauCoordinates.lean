import MPSFiniteCorePhysical

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 160000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteTauCoordinates
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSFiniteCorePhysical B22Continuation.MPSFinitePlacedEndpoint
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSWhitenedLimitForms B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSNormalizedBuffer
variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
  [Fintype κ] [DecidableEq κ]

def coreSwap : (κ×(b×b)) ≃ (κ×(b×b)) :=
  Equiv.prodCongr (Equiv.refl κ) (Equiv.prodComm b b)

/-- The raw outer-partial-trace coordinates are (c,b); placedDouble and
placedFinite require this explicit virtual permutation. -/
def placedTau (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) :=
  (tau X).submatrix (coreSwap (κ:=κ) (b:=b)).symm (coreSwap (κ:=κ) (b:=b)).symm

theorem placed_tau_psd (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (hX : X.PosSemidef) : (placedTau X).PosSemidef := (tau_psd X hX).submatrix _

theorem placed_tau_trace (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ) :
    (placedTau X).trace=X.trace := by rw [placedTau,trace_submatrix_equiv,tau_trace]

theorem common_limit_placed_tau_pairing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (X : Matrix (((b×b)×κ)×(b×b)) (((b×b)×κ)×(b×b)) ℂ)
    (O : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) :
    (X*(amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true)) O).submatrix
      coreOrder coreOrder).trace=(placedTau X*amplify (placedDouble A rho) O).trace := by
  have he : (amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true)) O).submatrix
      coreOrder coreOrder=stateOuterEmbed ((amplify (placedDouble A rho) O).submatrix
        (coreSwap (κ:=κ) (b:=b)) (coreSwap (κ:=κ) (b:=b))) := by
    rw [common_limit A rho hrho]
    ext ⟨⟨⟨a,bv⟩,w⟩,⟨c,d⟩⟩ ⟨⟨⟨aa,bb⟩,v⟩,⟨cc,dd⟩⟩
    rfl
  rw [he,← tau_pairing]
  exact (unshuffle_pairing coreSwap (tau X) (amplify (placedDouble A rho) O)).symm

theorem finite_state_same_raw_pairing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j k : ℕ)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ)
    (O : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    (physicalU A rho j k*placedTau X*(physicalU A rho j k)ᴴ*physicalObservable j k O).trace=
      (placedTau X*amplify (placedFinite A rho j) O).trace := finite_physical_state_pairing A rho j k _ O

theorem finite_word_state_normalization (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j k : ℕ)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ) (hX : X.PosSemidef)
    (O : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ)
    (hE : 0<(placedTau X*amplify (placedFinite A rho j) O).trace.re) :
    let C := physicalU A rho j k*placedTau X*(physicalU A rho j k)ᴴ
    C.PosSemidef ∧ 0<C.trace.re ∧ (normalizedDensity C).PosSemidef ∧ (normalizedDensity C).trace=1 := by
  let C := physicalU A rho j k*placedTau X*(physicalU A rho j k)ᴴ
  have hC : C.PosSemidef := (placed_tau_psd X hX).mul_mul_conjTranspose_same _
  have hne : C≠0 := by
    intro hz
    have he := congrArg Complex.re (finite_state_same_raw_pairing A rho j k X O)
    change (C*physicalObservable j k O).trace.re=_ at he
    rw [hz,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at he
    linarith
  exact ⟨hC,psd_trace_re_pos C hC hne,normalized_psd_trace C hC hne⟩

#print axioms placed_tau_psd
#print axioms placed_tau_trace
#print axioms common_limit_placed_tau_pairing
#print axioms finite_state_same_raw_pairing
#print axioms finite_word_state_normalization
end B22Continuation.MPSFiniteTauCoordinates
