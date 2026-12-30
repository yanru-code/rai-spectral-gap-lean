import MPSPeriodicExcitationEnergyGap
import MPSPeriodicExcitationProjection

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteLocalVariance
open B22Continuation.MPSPeriodicExcitationEnergyGap B22Continuation.MPSOriginalPeriodicGap
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicGroundStateLimits B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSLocalStateOperatorBound B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSPeriodicLiminfGap
variable {i : Type*} [Fintype i] [DecidableEq i]

theorem projection_norm_le_one (P : Matrix i i ℂ) (hP : P.IsHermitian) (hPP : P*P=P) : ‖P‖≤1 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP.eq,hPP] at hn
  nlinarith [norm_nonneg P]

theorem supported_trace (C P B : Matrix i i ℂ) (hPC : P*C=C) (hCP : C*P=C) :
    (C*(P*B*P)).trace=(C*B).trace := by
  calc
    _ = (C*P*B*P).trace := by simp only [Matrix.mul_assoc]
    _ = (P*(C*P)*B).trace := Matrix.trace_mul_cycle (C*P) B P
    _ = (C*B).trace := by rw [hCP,hPC]

/-- Finite-volume variance bound with its explicit compression penalty.
The energy is the actual physical trace; no GNS gap is assumed here. -/
theorem finite_variance_bound (H P C O : Matrix i i ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) (hC : C.PosSemidef) (ht : C.trace=1)
    (hPC : P*C=C) (hCP : C*P=C) (gamma delta : ℝ) (hg : 0≤gamma) (hd : 0≤delta)
    (hgap : (H-gamma • (1-P)).PosSemidef) (c : ℂ)
    (herror : ‖P*O*P-c • P‖≤delta) :
    gamma*((O*C*Oᴴ).trace.re-(delta+‖c‖)^2)≤(O*C*Oᴴ*H).trace.re := by
  let D := P*O*P
  have hDn : ‖D‖≤delta+‖c‖ := by
    have hb : ‖c • P‖≤‖c‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (projection_norm_le_one P hP hPP)
    calc
      _ = ‖(D-c • P)+c • P‖ := by rw [sub_add_cancel]
      _ ≤ ‖D-c • P‖+‖c • P‖ := norm_add_le _ _
      _ ≤ delta+‖c‖ := add_le_add herror hb
  have hDD : Dᴴ*D=P*(Oᴴ*P*O)*P := by
    dsimp [D]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hP.eq]
    calc
      _ = P*Oᴴ*(P*P)*O*P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP]; simp only [Matrix.mul_assoc]
  have hs : (O*C*Oᴴ*P).trace=(C*(Dᴴ*D)).trace := by
    rw [hDD,supported_trace C P _ hPC hCP]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm O (C*(Oᴴ*P))
  have hb : (O*C*Oᴴ*P).trace.re≤(delta+‖c‖)^2 := by
    rw [hs]
    have hn := density_trace_operator_bound C (Dᴴ*D) hC ht
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
    have hr := (Complex.re_le_norm ((C*(Dᴴ*D)).trace)).trans hn
    nlinarith [norm_nonneg D,norm_nonneg c]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hg).trans
    (density_excitation_gap H P gamma hgap C hC O)

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Actual original hypotheses imply the finite variance inequality with
one fixed gamma; the only remaining limit is the physical local-energy identification. -/
theorem actual_local_variance_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ (n : ℕ) (O : LocalMat σ n),
      ∀ delta : ℝ, 0<delta → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ∀ C : Matrix (Word σ N) (Word σ N) ℂ, C.PosSemidef → C.trace=1 →
      periodicHamiltonian h N hN*C=0 →
      let V := observedInOBC N (by omega) n O
      gamma*((V*C*Vᴴ).trace.re-(delta+‖omega.functional (localToGlobal n O)‖)^2)≤
        (V*C*Vᴴ*periodicHamiltonian h N hN).trace.re := by
  obtain ⟨gamma,hgamma,Ng,hNg⟩ := original_liminf_eventual_gap h hh hl
  refine ⟨gamma,hgamma,fun n O delta hdelta => ?_⟩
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

#print axioms projection_norm_le_one
#print axioms supported_trace
#print axioms finite_variance_bound
#print axioms actual_local_variance_uniform
end B22Continuation.MPSFiniteLocalVariance
