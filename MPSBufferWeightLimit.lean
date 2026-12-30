import MPSRawScaleLimits

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSBufferWeightLimit
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSRawZeroStateALimit
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSRawScaleLimits
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- The actual two-buffer bad weight tends to zero. The finite canonical
gamma controls only the fixed buffer; it is NOT substituted for the physical
periodic-volume uniform spectral gap required in CP/GAP-01. -/
theorem actual_two_buffer_weight_tendsto_zero (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m, s-1≤m → wordSpan A m=⊤)
    (a : ℕ) (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (C : ∀ j, Matrix (Word σ (s+(a+p j)+1)) (Word σ (s+(a+p j)+1)) ℂ)
    (hC : ∀ j, C j ∈ rawFeasible A (s+(a+p j)) (actualG A s (s+(a+p j)) (by omega)))
    (hz : ∀ j, openAt h (s+(a+p j)+1) (by omega)*C j=0) :
    Tendsto (fun j => (normalizedDensity (C j)*(leftBufferQ A s a (p j)+rightBufferQ A s a (p j))).trace.re)
      atTop (nhds 0) := by
  let B := fun j => ((a+p j+2 : ℕ) : ℝ)*(C j).trace.re
  let w := fun j => (normalizedDensity (C j)*(leftBufferQ A s a (p j)+rightBufferQ A s a (p j))).trace.re
  have hk : Tendsto (fun j => a+p j) atTop atTop := tendsto_atTop_mono (fun j => by omega) hp
  have hB : Tendsto B atTop atTop := raw_scale_tendsto_atTop hc omega h hh hunique A rho hr ht hf hu hff
    s hs hspan (fun j => a+p j) hk C hC hz
  have hBpos : ∀ j, 0<B j := fun j => mul_pos (by positivity) (raw_trace_positive A (s+(a+p j)) _ (C j) (hC j))
  obtain ⟨gamma,hgamma,hbound⟩ := two_buffer_weight_bound A s hs hspan a
  have hw : ∀ j, 0≤w j := by
    intro j
    have hn := raw_normalized_properties A s (s+(a+p j)) (by omega) (C j) (hC j)
    have hq := bufferQ_psd A s a (p j)
    exact (Complex.nonneg_iff.mp (hn.1.trace_mul_nonneg (hq.1.add hq.2))).1
  change Tendsto w atTop (nhds 0)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Filter.Eventually.of_forall (fun j => hx.trans_le (hw j))
  · intro eps heps
    let K : ℝ := 2*((a+1 : ℕ) : ℝ)
    have hgeps : 0<gamma*eps := mul_pos hgamma heps
    filter_upwards [(tendsto_atTop.mp hB) (K/(gamma*eps)+1)] with j hj
    have hb : gamma*B j*w j≤K := hbound (p j) (C j) (hC j)
    have hcanc : (K/(gamma*eps)+1)*(gamma*eps)=K+gamma*eps := by
      rw [add_mul,div_mul_cancel₀ _ hgeps.ne',one_mul]
    have hlarge := mul_le_mul_of_nonneg_right hj hgeps.le
    rw [hcanc] at hlarge
    by_contra hbad
    have hbad' : eps≤w j := le_of_not_gt hbad
    have hm := mul_le_mul_of_nonneg_left hbad' (mul_pos hgamma (hBpos j)).le
    nlinarith

#print axioms actual_two_buffer_weight_tendsto_zero
end B22Continuation.MPSBufferWeightLimit
