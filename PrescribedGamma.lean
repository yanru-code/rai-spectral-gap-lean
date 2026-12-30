import MPSGNSQuadraticGap
noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology InnerProductSpace
set_option maxHeartbeats 360000
set_option autoImplicit false
set_option pp.fullNames true

namespace RebuiltM
open B22Continuation.MPSOriginalPeriodicGap
open B22Continuation.MPSPositiveSpectralGap B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSWordNesting
open B22Continuation.MPSLocalParent B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPaddingTransport B22Continuation.MPSPhysicalGNSPreparation
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem original_liminf_eventual_gap_at (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef)
    (gamma : ℝ) (hgamma : 0<gamma) (hl : (gamma : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      (periodicHamiltonian h N hN-gamma • (1-periodicZeroProjection h N hN)).PosSemidef := by
  have hgl := hl
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hgl)
  refine ⟨N0,fun N hlarge hN => ?_⟩
  apply B22Continuation.MPSFullKernelSpectralGap.actual_periodic_gap_order h hh N hN gamma
  intro mu v hmu hv he
  have hn : gamma<positiveGap (periodicHamiltonian h N hN) := by
    have hn' : gamma<periodicGap h N := by exact_mod_cast hN0 N hlarge
    simpa only [periodicGap,dif_pos hN] using hn'
  exact hn.le.trans (positiveGap_le_eigenvalue _ (periodicHamiltonian_psd h hh N hN) mu v hmu hv he)
#print axioms original_liminf_eventual_gap_at
end RebuiltM

namespace RebuiltM
open B22Continuation.MPSFiniteLocalVariance
open B22Continuation.MPSPeriodicExcitationEnergyGap B22Continuation.MPSOriginalPeriodicGap
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicGroundStateLimits B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSLocalStateOperatorBound B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSPeriodicLiminfGap
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem actual_local_variance_uniform_at (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (gamma : ℝ) (hgamma : 0<gamma) (hl : (gamma : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∀ (n : ℕ) (O : LocalMat σ n),
      ∀ delta : ℝ, 0<delta → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ∀ C : Matrix (Word σ N) (Word σ N) ℂ, C.PosSemidef → C.trace=1 →
      periodicHamiltonian h N hN*C=0 →
      let V := observedInOBC N (by omega) n O
      gamma*((V*C*Vᴴ).trace.re-(delta+‖omega.functional (localToGlobal n O)‖)^2)≤
        (V*C*Vᴴ*periodicHamiltonian h N hN).trace.re := by
  obtain ⟨Ng,hNg⟩ := original_liminf_eventual_gap_at h hh gamma hgamma hl
  intro n O delta hdelta
  obtain ⟨Ne,hNe⟩ := complex_full_kernel_compression_uniform hc omega h hh hunique n O delta hdelta
  refine ⟨max Ng Ne,fun N hlarge hN C hC ht hz => ?_⟩
  obtain ⟨hPC,hCP⟩ := full_kernel_density_fixed h N hN C hC.isHermitian hz
  have he := (hNe N (le_trans (le_max_right _ _) hlarge) hN).le
  change ‖periodicZeroProjection h N hN*observedLinear N (by omega) n O*periodicZeroProjection h N hN
    -omega.functional (localToGlobal n O) • periodicZeroProjection h N hN‖≤delta at he
  rw [observedLinear_apply] at he
  exact finite_variance_bound _ _ C _ (periodicZeroProjection_hermitian h N hN)
    (periodicZeroProjection_idempotent h N hN) hC ht hPC hCP gamma delta hgamma.le hdelta.le
    (hNg N (le_trans (le_max_left _ _) hlarge) hN) _ he
#print axioms actual_local_variance_uniform_at
end RebuiltM

namespace RebuiltM
open B22Continuation.MPSGNSQuadraticGap
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSFiniteLocalVariance B22Continuation.MPSPhysicalLocalEnergy
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicGroundStateLimits
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSOddPeriodicPlacement B22Continuation.MPSActualGNSRepresentation
open B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem physical_local_variance_gap_at (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (gamma : ℝ) (hgamma : 0<gamma) (hl : (gamma : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ)
    (hspan : ∀ N, s≤N → wordSpan A N=⊤) :
    ∀ (n : ℕ) (O : LocalMat σ n),
      gamma*((omega.functional (localToGlobal n (Oᴴ*O))).re-
        ‖omega.functional (localToGlobal n O)‖^2)≤
      (omega.functional (localToGlobal (n+1) (localEnergyMatrix h n O))).re := by
  obtain hvar := actual_local_variance_uniform_at hc omega h hh hunique gamma hgamma hl
  intro n O
  apply close_scalar_variance
  intro eps heps
  obtain ⟨Nv,hNv⟩ := hvar n O eps heps
  obtain ⟨Nn,hNn⟩ := periodic_ground_expectations_uniform hc omega h hh hunique n (Oᴴ*O) eps heps
  obtain ⟨Re,hRe⟩ := physical_energy_local_limit hc omega h hh hunique n O eps heps
  let r := max Nv (max Nn (max Re (max s (n+1))))
  have hrv : Nv≤r := by dsimp [r]; omega
  have hrn : Nn≤r := by dsimp [r]; omega
  have hre : Re≤r := by dsimp [r]; omega
  have hrs : s≤r := by dsimp [r]; omega
  have hr : n+1≤r := by dsimp [r]; omega
  let C := periodicDensity A (r+r+1)
  obtain ⟨hC,hCt,hCz⟩ := periodicDensity_properties A rho hrho ht h hh hff (r+r+1)
    (by omega) (hspan _ (by omega))
  have hv := hNv (r+r+1) (by omega) (by omega) C hC hCt hCz
  have he := hRe r hre hr C hC hCt hCz
  have hn := hNn (r+r+1) (by omega) (by omega) C hC hCt hCz
  have hV : observedInOBC (r+r+1) (by omega) n O=transition n r (by omega) O := by
    rw [← observedLinear_apply,observed_odd n r (by omega)]
  dsimp only at hv he
  rw [hV] at hv
  have hnorm := excitation_trace_identity n r (by omega) O C
  dsimp only at hnorm
  rw [← hnorm] at hn
  have hnl : (omega.functional (localToGlobal n (Oᴴ*O))).re-eps≤
      (transition n r (by omega) O*C*(transition n r (by omega) O)ᴴ).trace.re := by
    have hp := (Complex.abs_re_le_norm _).trans_lt hn
    rw [Complex.sub_re] at hp
    have hp' := (abs_lt.mp hp).1
    linarith
  have hel : (transition n r (by omega) O*C*(transition n r (by omega) O)ᴴ*
      periodicHamiltonian h (r+r+1) (by omega)).trace.re≤
      (omega.functional (localToGlobal (n+1) (localEnergyMatrix h n O))).re+eps := by
    have hp := (Complex.abs_re_le_norm _).trans_lt he
    rw [Complex.sub_re] at hp
    have hp' := (abs_lt.mp hp).2
    linarith
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hnl _) hgamma.le).trans (hv.trans hel)
#print axioms physical_local_variance_gap_at
end RebuiltM

namespace RebuiltM
open B22Continuation.MPSGNSQuadraticGap
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSFiniteLocalVariance B22Continuation.MPSPhysicalLocalEnergy
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicGroundStateLimits
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSOddPeriodicPlacement B22Continuation.MPSActualGNSRepresentation
open B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem gns_quadratic_form_gap_at (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (gamma : ℝ) (hgamma : 0<gamma) (hl : (gamma : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ)
    (hspan : ∀ N, s≤N → wordSpan A N=⊤) :
    ∀ (n : ℕ) (O : LocalMat σ n),
      gamma*(‖stateVector omega (localToGlobal n O)‖^2-
        ‖⟪stateVector omega 1,stateVector omega (localToGlobal n O)⟫_ℂ‖^2)≤
      gnsLocalEnergy omega h n O := by
  obtain hg := physical_local_variance_gap_at hc omega h hh hunique gamma hgamma hl A rho hrho ht hff s hspan
  intro n O
  rw [gns_local_energy_identity,stateVector_norm_sq,omega_overlap]
  have hn : star (localToGlobal n O)*localToGlobal n O=localToGlobal n (Oᴴ*O) := by
    rw [map_mul]
    rw [show localToGlobal n (Oᴴ)=star (localToGlobal n O) from map_star (localToGlobal n) O]
  rw [hn]
  exact hg n O
#print axioms gns_quadratic_form_gap_at
end RebuiltM
