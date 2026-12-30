import MPSCentralDefectConvergence

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSRawScaleLimits
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredMarginalChannels
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSCentralDefectConvergence
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSRawZeroStateALimit B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength
open B22Continuation.MPSLocalParent B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSRightBufferBound
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem central_raw_window (A : σ → Matrix b b ℂ) (s k : ℕ) :
    centralBlock (excitedProjection A s) (s+k+1) (by omega)=
      window (excitedProjection A s) (k+1) ⟨(k+1)/2,by omega⟩ := by
  let e : s+(k+1)=s+k+1 := by omega
  have hw := block_cast_window (excitedProjection A s) e (⟨(k+1)/2,by omega⟩ : Fin (k+1+1))
  have hid : castMat e (window (excitedProjection A s) (k+1) ⟨(k+1)/2,by omega⟩)=
      window (excitedProjection A s) (k+1) ⟨(k+1)/2,by omega⟩ := by rfl
  rw [hid] at hw
  simp only [Fin.val_mk] at hw
  have hi : (⟨(s+k+1-s)/2,by omega⟩ : Fin (s+k+1-s+1))=
      ⟨(k+1)/2,by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  unfold centralBlock
  rw [hi]
  exact hw.symm

theorem raw_central_normalization (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) (k : ℕ)
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+k) (actualG A s (s+k) (by omega))) :
    ((k+2 : ℕ) : ℝ)*C.trace.re*
      (normalizedDensity C*centralBlock (excitedProjection A s) (s+k+1) (by omega)).trace.re=1 := by
  rw [central_raw_window]
  exact normalized_window_equation A s hs hspan k C hC _

theorem raw_central_defect_tendsto (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (C : ∀ j, Matrix (Word σ (s+k j+1)) (Word σ (s+k j+1)) ℂ)
    (hC : ∀ j, C j ∈ rawFeasible A (s+k j) (actualG A s (s+k j) (by omega)))
    (hz : ∀ j, openAt h (s+k j+1) (by omega)*C j=0) :
    Tendsto (fun j => (normalizedDensity (C j)*centralBlock (excitedProjection A s) (s+k j+1) (by omega)).trace.re)
      atTop (nhds 0) := by
  have hn := fun j => raw_normalized_properties A s (s+k j) (by omega) (C j) (hC j)
  have hdiv : Tendsto (fun j => s+k j+1) atTop atTop := tendsto_atTop_mono (fun j => by omega) hk
  apply central_Qs_defect_tendsto_zero hc omega h hh hunique A rho hr ht hf hu hff s hs
    (fun j => s+k j+1) (fun j => by omega) hdiv (fun j => normalizedDensity (C j))
    (fun j => (hn j).1) (fun j => (hn j).2)
  intro j
  rw [energy,dif_pos (show 2≤s+k j+1 by omega)]
  simp only [normalizedDensity,Matrix.mul_smul,hz j,smul_zero]

/-- The diverging scale retains the full raw trace m_R Tr(C_R). -/
theorem raw_scale_tendsto_atTop (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m, s-1≤m → wordSpan A m=⊤)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (C : ∀ j, Matrix (Word σ (s+k j+1)) (Word σ (s+k j+1)) ℂ)
    (hC : ∀ j, C j ∈ rawFeasible A (s+k j) (actualG A s (s+k j) (by omega)))
    (hz : ∀ j, openAt h (s+k j+1) (by omega)*C j=0) :
    Tendsto (fun j => ((k j+2 : ℕ) : ℝ)*(C j).trace.re) atTop atTop := by
  let B := fun j => ((k j+2 : ℕ) : ℝ)*(C j).trace.re
  let delta := fun j => (normalizedDensity (C j)*centralBlock (excitedProjection A s) (s+k j+1) (by omega)).trace.re
  have hd : Tendsto delta atTop (nhds 0) := raw_central_defect_tendsto hc omega h hh hunique A rho hr ht hf hu hff s hs k hk C hC hz
  have hp : ∀ j, 0<B j := fun j => mul_pos (by positivity) (raw_trace_positive A (s+k j) _ (C j) (hC j))
  have heq : ∀ j, B j*delta j=1 := fun j => raw_central_normalization A s hs hspan (k j) (C j) (hC j)
  change Tendsto B atTop atTop
  apply tendsto_atTop.mpr
  intro t
  by_cases ht0 : t≤0
  · exact Filter.Eventually.of_forall (fun j => ht0.trans (hp j).le)
  have heps : 0<(t+1)⁻¹ := inv_pos.mpr (by linarith)
  filter_upwards [(tendsto_order.mp hd).2 ((t+1)⁻¹) heps] with j hj
  have hm := mul_lt_mul_of_pos_left hj (hp j)
  rw [heq j] at hm
  have htinv : (t+1)*(t+1)⁻¹=1 := mul_inv_cancel₀ (by linarith)
  by_contra hbad
  have hb : B j<t+1 := by linarith
  have hh' := mul_lt_mul_of_pos_right hb heps
  linarith

#print axioms central_raw_window
#print axioms raw_central_normalization
#print axioms raw_central_defect_tendsto
#print axioms raw_scale_tendsto_atTop
end B22Continuation.MPSRawScaleLimits
