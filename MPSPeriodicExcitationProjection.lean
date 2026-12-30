import MPSPeriodicGroundStateLimits

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicExcitationProjection
open B22Continuation.MPSWordNesting B22Continuation.MPSFullKernelSpectralGap
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSActualOBCLocalConvergence
variable {i : Type*} [Fintype i] [DecidableEq i]

theorem projection_excitation_bound (P O : Matrix i i ℂ) (c : ℂ)
    (v : EuclideanSpace ℂ i) (hPv : P*ᵥv.ofLp=v.ofLp) :
    ‖WithLp.toLp 2 (P*ᵥ(O*ᵥv.ofLp))-c • v‖≤‖P*O*P-c • P‖*‖v‖ := by
  have he : WithLp.toLp 2 ((P*O*P-c • P)*ᵥv.ofLp)=
      WithLp.toLp 2 (P*ᵥ(O*ᵥv.ofLp))-c • v := by
    apply PiLp.ext
    intro j
    change ((P*O*P-c • P)*ᵥv.ofLp) j=(P*ᵥ(O*ᵥv.ofLp)) j-(c • v.ofLp) j
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hPv]
    rfl
  rw [← he]
  exact Matrix.l2_opNorm_mulVec _ v

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The projected excited vector approaches omega(O) v uniformly over
ALL normalized periodic ground vectors. No one-dimensional kernel is assumed. -/
theorem full_ground_excitation_projection_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega) (n : ℕ) (O : LocalMat σ n) :
    ∀ eps : ℝ, 0<eps → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ∀ v : EuclideanSpace ℂ (Word σ N), ‖v‖=1 → periodicHamiltonian h N hN*ᵥv.ofLp=0 →
      ‖WithLp.toLp 2 (periodicZeroProjection h N hN*ᵥ(observedInOBC N (by omega) n O*ᵥv.ofLp))
        -omega.functional (localToGlobal n O) • v‖<eps := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := complex_full_kernel_compression_uniform hc omega h hh hunique n O eps heps
  refine ⟨N0,fun N hlarge hN v hv hz => ?_⟩
  have hb := projection_excitation_bound (periodicZeroProjection h N hN)
    (observedInOBC N (by omega) n O) (omega.functional (localToGlobal n O)) v
    (periodicZeroProjection_fixes h N hN _ hz)
  rw [hv,mul_one] at hb
  have hn := hN0 N hlarge hN
  change ‖periodicZeroProjection h N hN*observedLinear N (by omega) n O*periodicZeroProjection h N hN
    -omega.functional (localToGlobal n O) • periodicZeroProjection h N hN‖<eps at hn
  rw [observedLinear_apply] at hn
  exact hb.trans_lt hn

#print axioms projection_excitation_bound
#print axioms full_ground_excitation_projection_uniform
end B22Continuation.MPSPeriodicExcitationProjection
