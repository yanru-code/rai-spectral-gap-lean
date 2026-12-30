import MPSFullHamiltonianCPCompression
import MPSActualWordGramMixing

noncomputable section
open Matrix Filter
open scoped Kronecker ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCommonLimitEnergyOrder
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSFullHamiltonianCPCompression
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSActualOuterTrace B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSOpenAtLength
open B22Continuation.MPSCommonLimitIdentification B22Continuation.MPSWhitenedLimitForms
open B22Continuation.MPSActualWordGramMixing B22Continuation.MPSTwoBufferWhitening
open B22Continuation.PSDTraceSupport
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def stateEnergyMatrix (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (k : ℕ) :=
  (amplify (placedDouble A rho) (effectiveInput h k)).submatrix
    (Equiv.prodCongr (Equiv.refl (Word σ k)) (Equiv.prodComm b b))
    (Equiv.prodCongr (Equiv.refl (Word σ k)) (Equiv.prodComm b b))

/-- Exact common-limit matrix including the (b,c)/(c,b) output swap and
both exterior virtual identities. No infinite-dimensional trace is used. -/
theorem common_limit_state_energy (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (k : ℕ) :
    (amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true))
      (effectiveInput h k)).submatrix coreOrder coreOrder=
        stateOuterEmbed (stateEnergyMatrix A rho h k) := by
  rw [common_limit A rho hrho]
  ext ⟨⟨⟨a,bv⟩,w⟩,⟨c,d⟩⟩ ⟨⟨⟨aa,bb⟩,v⟩,⟨cc,dd⟩⟩
  rfl

theorem common_limit_H_order (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : wordSpan A (j+1)=⊤) (e : ℝ) (he : e≤1)
    (hgram : (wordGram A j-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef) :
    ((oldU A rho (j+1) k)ᴴ*openAt h ((j+1)+(k+(j+1))) (by omega)*oldU A rho (j+1) k-
      (1-e)^2 • stateOuterEmbed (stateEnergyMatrix A rho h k)).PosSemidef := by
  have hX : (effectiveInput h k).PosSemidef :=
    (openAt_psd h hh (k+2) (by omega)).submatrix _
  have hp := old_pair_core_lower A j j (actualW rho) ((1 : Matrix b b ℂ) ⊗ₖ rho)
    (Matrix.PosSemidef.one.kronecker hrho.posSemidef) e he hgram hgram (effectiveInput h k) hX
  change (amplify (tensorChannel (endpointMap A false j (actualW rho))
    (endpointMap A true j (actualW rho))) (effectiveInput h k)-
    (1-e)^2 • amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true))
      (effectiveInput h k)).PosSemidef at hp
  have hp' := hp.submatrix (coreOrder (b:=b) (κ:=Word σ k))
  change ((amplify (tensorChannel (endpointMap A false j (actualW rho))
    (endpointMap A true j (actualW rho))) (effectiveInput h k)).submatrix coreOrder coreOrder-
    (1-e)^2 • (amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true))
      (effectiveInput h k)).submatrix coreOrder coreOrder).PosSemidef at hp'
  rw [← full_Hamiltonian_CP_compression A rho hrho h hh hff j k hj hs,
    common_limit_state_energy A rho hrho h k] at hp'
  exact hp'

theorem finite_tau_energy_order (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : wordSpan A (j+1)=⊤) (e : ℝ) (he : e≤1)
    (hgram : (wordGram A j-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ) (hX : X.PosSemidef) :
    (1-e)^2*(tau X*stateEnergyMatrix A rho h k).trace.re≤
      (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
        openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re := by
  let U := oldU A rho (j+1) k
  let H := openAt h ((j+1)+(k+(j+1))) (by omega)
  have hp := trace_pairing_re_nonneg hX (common_limit_H_order A rho hrho h hh hff j k hj hs e he hgram)
  have hcyc : (X*(Uᴴ*H*U)).trace=(U*X*Uᴴ*H).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (X*Uᴴ*H) U
  have ht := tau_pairing X (stateEnergyMatrix A rho h k)
  change 0≤(X*(Uᴴ*H*U-(1-e)^2 • stateOuterEmbed (stateEnergyMatrix A rho h k))).trace.re at hp
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  rw [hcyc,← ht] at hp
  linarith

/-- All-core uniform CP energy order obtained from model-derived Gram
mixing. The error sequence is chosen BEFORE j,k and all positive X. -/
theorem model_uniform_tau_energy_order (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ N, r≤N → wordSpan A N=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ (∀ j,0≤eta j) ∧
      ∀ j k : ℕ, 2≤j+1 → r≤j+1 → eta j≤1 →
      ∀ X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ,
        X.PosSemidef →
        (1-eta j)^2*(tau X*stateEnergyMatrix A rho h k).trace.re≤
          (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
            openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re := by
  obtain ⟨d,lambda,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr (hspan r le_rfl)
  let eta : ℕ → ℝ := fun j => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)
  refine ⟨eta,htend,fun j => mul_nonneg (by positivity) (pow_nonneg (by linarith) _),?_⟩
  intro j k hj hsp he X hX
  exact finite_tau_energy_order A rho hrho h hh hff j k hj (hspan _ hsp) (eta j) he (hbounds j).1 X hX

#print axioms common_limit_state_energy
#print axioms common_limit_H_order
#print axioms finite_tau_energy_order
#print axioms model_uniform_tau_energy_order
end B22Continuation.MPSCommonLimitEnergyOrder
