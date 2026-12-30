import MPSOriginalOrdinaryLimits
import MPSMixedPreparedEnergy
import MPSTwoBufferMetricControl

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 320000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSBufferedCoercivity
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSMixedPreparedEnergy B22Continuation.MPSCommonLimitEnergyOrder
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSActualPeriodicGluing B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSPhysicalFilteredPullback B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSWhitenedGroundProjection
open B22Continuation.MPSWhiteningPullback B22Continuation.MPSWeightedOrthogonality
open B22Continuation.MPSPhysicalConcatenation B22Continuation.MPSTwoBufferMetricControl
open B22Continuation.MPSGroundProjection B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSOpenAtLength
open B22Continuation.PSDTraceSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Uniform PHYSICAL coercivity on the actual two-buffer support sector
orthogonal to the full MPS range. This is not a physical OBC gap theorem:
the buffer support is essential and will be derived after projection. -/
theorem model_buffered_coercivity (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (r : ℕ) (hr : 0<r) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ c : ℝ,0<c ∧ ∃ J : ℕ,∀ (j : ℕ),J≤j → ∀ (k : ℕ),r≤k →
      ∀ C : Matrix (Word σ ((j+1)+(k+(j+1)))) (Word σ ((j+1)+(k+(j+1)))) ℂ,
      C.PosSemidef →
      filtered A (j+1) k C*groundProjection A ((j+1)+(k+(j+1)))=0 →
      c*(filtered A (j+1) k C).trace.re≤
        (filtered A (j+1) k C*openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re := by
  obtain ⟨gamma,hgamma,hgap⟩ := model_mixed_energy_gap hc A rho hrho ht hu hf h hh hff r hspan hunique hl
  obtain ⟨J0,hJ0⟩ := model_uniform_gram_tail A rho hrho ht hu hf r hr (hspan r le_rfl) (1/8) (by norm_num)
  let c := gamma*(1-(1/8 : ℝ))^2*(1-(17/64 : ℝ))
  refine ⟨c,by dsimp [c];positivity,max J0 (r+1),?_⟩
  intro j hj k hk C hC hz
  let U := oldU A rho (j+1) k
  let sigma := filtered A (j+1) k C
  let X := pullback U sigma
  have hj0 : J0≤j := le_trans (le_max_left _ _) hj
  have hjr : r≤j+1 := by have := le_trans (le_max_right _ _) hj;omega
  have hrec : X.PosSemidef ∧ U*X*Uᴴ=sigma := actual_filtered_reconstruction A rho hrho (j+1) k (hspan _ hjr) C hC
  have hM0 : ‖1-(actualU A rho (j+1))ᴴ*actualU A rho (j+1)‖≤(1/8 : ℝ) := by
    rw [actualU_gram]
    exact whitened_metric_norm _ _ (Matrix.PosDef.one.kronecker hrho)
      (Matrix.posSemidef_conjTranspose_mul_self (B22Continuation.MPSWordEndpointChoi.gamma A (j+1))).isHermitian (1/8) (by norm_num)
      (hJ0 (j+1) (by omega)).1 (hJ0 (j+1) (by omega)).2
  have hM : ‖1-Uᴴ*U‖≤(17/64 : ℝ) := by
    have he := old_metric_norm A rho (j+1) k (1/8) (by norm_num) hM0
    norm_num at he
    exact he
  have hPU : groundProjection A ((j+1)+(k+(j+1)))*actualU A rho ((j+1)+(k+(j+1)))=
      actualU A rho ((j+1)+(k+(j+1))) := by
    rw [← actualU_projector A rho hrho _ (hspan _ (by omega)),Matrix.mul_assoc,
      leftInverse_mul _ (actualU_injective A rho hrho _ (hspan _ (by omega))),Matrix.mul_one]
  have hzero : sigma*U*coreK A rho k=0 := by
    rw [Matrix.mul_assoc,physical_concatenation A rho hrho]
    calc
      _ = sigma*(groundProjection A ((j+1)+(k+(j+1)))*actualU A rho ((j+1)+(k+(j+1)))) := by rw [hPU]
      _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]
  have horth := pullback_metric_orthogonality U sigma
    (actual_oldU_injective A rho hrho (j+1) k (hspan _ hjr)) hrec.2 _ hzero
  have ho := overlap_bound X (Uᴴ*U) (coreK A rho k) hrec.1
    (Matrix.isHermitian_conjTranspose_mul_self U) (coreK_isometry A rho hrho.posSemidef ht hf k)
    horth (17/64) hM
  have htau : (tau X).PosSemidef := tau_psd X hrec.1
  have he := hgap k hk (tau X) htau
  have hot : (tau X*chiProjector A rho k).trace.re≤(17/64 : ℝ)^2*(tau X).trace.re := by
    rw [tau_ground_overlap,tau_trace]
    exact ho
  have heLower : gamma*(1-(17/64 : ℝ)^2)*X.trace.re≤(tau X*stateEnergyMatrix A rho h k).trace.re := by
    rw [tau_trace] at he hot
    have hm := mul_le_mul_of_nonneg_left hot hgamma.le
    nlinarith only [he,hm]
  have hePhysical := finite_tau_energy_order A rho hrho h hh hff j k (by omega) (hspan _ hjr)
    (1/8) (by norm_num) (hJ0 j hj0).1 X hrec.1
  change (1-(1/8 : ℝ))^2*(tau X*stateEnergyMatrix A rho h k).trace.re≤
    (U*X*Uᴴ*openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re at hePhysical
  rw [hrec.2] at hePhysical
  have hupper := (metric_order_of_norm (Uᴴ*U) (Matrix.isHermitian_conjTranspose_mul_self U) (17/64) hM).2
  have htr := trace_pairing_re_nonneg hrec.1 hupper
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at htr
  have hcyc : (X*(Uᴴ*U)).trace=sigma.trace := by
    rw [← hrec.2]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (X*Uᴴ) U
  rw [hcyc] at htr
  have hmass : sigma.trace.re≤(1+(17/64 : ℝ))*X.trace.re := by linarith
  calc
    c*sigma.trace.re≤c*((1+(17/64 : ℝ))*X.trace.re) := mul_le_mul_of_nonneg_left hmass (by dsimp [c];positivity)
    _ = (1-(1/8 : ℝ))^2*(gamma*(1-(17/64 : ℝ)^2)*X.trace.re) := by dsimp [c];ring
    _ ≤ (1-(1/8 : ℝ))^2*(tau X*stateEnergyMatrix A rho h k).trace.re :=
      mul_le_mul_of_nonneg_left heLower (sq_nonneg _)
    _ ≤ _ := hePhysical

#print axioms model_buffered_coercivity
end B22Continuation.MPSBufferedCoercivity
