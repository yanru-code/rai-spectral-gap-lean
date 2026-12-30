import MPSFiniteLocalVariance
import MPSPhysicalLocalEnergy
import MPSActualGNSRepresentation

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology InnerProductSpace
set_option maxHeartbeats 180000
set_option autoImplicit false
namespace B22Continuation.MPSGNSQuadraticGap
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

theorem excitation_trace_identity (n r : ℕ) (hn : n≤r) (O : LocalMat σ n)
    (C : Matrix (Word σ (r+r+1)) (Word σ (r+r+1)) ℂ) :
    let V := transition n r hn O
    (V*C*Vᴴ).trace=(C*observedInOBC (r+r+1) (by omega) n (Oᴴ*O)).trace := by
  dsimp only
  rw [← observedLinear_apply,observed_odd n r hn]
  rw [map_mul]
  rw [show transition n r hn (Oᴴ)=(transition n r hn O)ᴴ from map_star (transition n r hn) O]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (transition n r hn O) (C*(transition n r hn O)ᴴ)

theorem close_scalar_variance (gamma normv c E : ℝ)
    (hbound : ∀ eps : ℝ, 0<eps → gamma*(normv-eps-(eps+c)^2)≤E+eps) :
    gamma*(normv-c^2)≤E := by
  have hs : Set.Ioi (0 : ℝ)⊆{eps : ℝ | gamma*(normv-eps-(eps+c)^2)≤E+eps} :=
    fun eps heps => hbound eps heps
  have hz : (0 : ℝ)∈closure (Set.Ioi (0 : ℝ)) := by
    simpa only [closure_Ioi,Set.mem_Ici] using (show (0 : ℝ)≤0 from le_rfl)
  have hclosed : IsClosed {eps : ℝ | gamma*(normv-eps-(eps+c)^2)≤E+eps} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hzero := closure_minimal hs hclosed hz
  change gamma*(normv-0-(0+c)^2)≤E+0 at hzero
  simpa only [sub_zero,zero_add,add_zero] using hzero

/-- The physical local quadratic-form gap, derived by actual periodic
zero densities and the proved finite-energy identity. No energy-limit,
mixing, orthogonality or GNS-gap premise is added. -/
theorem physical_local_variance_gap (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ)
    (hspan : ∀ N, s≤N → wordSpan A N=⊤) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ (n : ℕ) (O : LocalMat σ n),
      gamma*((omega.functional (localToGlobal n (Oᴴ*O))).re-
        ‖omega.functional (localToGlobal n O)‖^2)≤
      (omega.functional (localToGlobal (n+1) (localEnergyMatrix h n O))).re := by
  obtain ⟨gamma,hgamma,hvar⟩ := actual_local_variance_uniform hc omega h hh hunique hl
  refine ⟨gamma,hgamma,fun n O => ?_⟩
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

theorem localToGlobal_next (n : ℕ) (O : LocalMat σ n) :
    localToGlobal (n+1) (centeredHom n O)=localToGlobal n O := by
  have ht : transition n (n+1) (Nat.le_succ n) O=centeredHom n O := by
    rw [transition_step n n le_rfl,transition_self]
    rfl
  have hi := localInclusion_compatible n (n+1) (Nat.le_succ n) O
  rw [ht] at hi
  exact congrArg completionInclusion hi

def gnsLocalEnergy (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (O : LocalMat σ n) : ℝ :=
  (⟪stateVector omega (localToGlobal n O),
    representation omega (localToGlobal (n+1) (energy h ((n+1)+(n+1)+1)))
      (stateVector omega (localToGlobal n O))⟫_ℂ).re

theorem gns_local_energy_identity (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (O : LocalMat σ n) :
    gnsLocalEnergy omega h n O=
      (omega.functional (localToGlobal (n+1) (localEnergyMatrix h n O))).re := by
  rw [gnsLocalEnergy,representation_action,stateVector_inner]
  have he : star (localToGlobal n O)*(localToGlobal (n+1) (energy h ((n+1)+(n+1)+1))*localToGlobal n O)=
      localToGlobal (n+1) (localEnergyMatrix h n O) := by
    rw [← localToGlobal_next n O]
    simp only [localEnergyMatrix,map_mul]
    rw [show localToGlobal (n+1) ((centeredHom n O)ᴴ)=star (localToGlobal (n+1) (centeredHom n O))
      from map_star (localToGlobal (n+1)) (centeredHom n O)]
    simp only [mul_assoc]
  rw [he]

/-- Genuine GNS quadratic-form gap on the physical local domain. -/
theorem gns_quadratic_form_gap (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ)
    (hspan : ∀ N, s≤N → wordSpan A N=⊤) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ (n : ℕ) (O : LocalMat σ n),
      gamma*(‖stateVector omega (localToGlobal n O)‖^2-
        ‖⟪stateVector omega 1,stateVector omega (localToGlobal n O)⟫_ℂ‖^2)≤
      gnsLocalEnergy omega h n O := by
  obtain ⟨gamma,hgamma,hg⟩ := physical_local_variance_gap hc omega h hh hunique hl A rho hrho ht hff s hspan
  refine ⟨gamma,hgamma,fun n O => ?_⟩
  rw [gns_local_energy_identity,stateVector_norm_sq,omega_overlap]
  have hn : star (localToGlobal n O)*localToGlobal n O=localToGlobal n (Oᴴ*O) := by
    rw [map_mul]
    rw [show localToGlobal n (Oᴴ)=star (localToGlobal n O) from map_star (localToGlobal n) O]
  rw [hn]
  exact hg n O

#print axioms excitation_trace_identity
#print axioms close_scalar_variance
#print axioms physical_local_variance_gap
#print axioms localToGlobal_next
#print axioms gns_local_energy_identity
#print axioms gns_quadratic_form_gap
end B22Continuation.MPSGNSQuadraticGap
