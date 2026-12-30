import MPSOriginalPeriodicGap
import MPSPeriodicGroundStateLimits

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 100000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicExcitationEnergyGap
open B22Continuation.PSDTraceSupport B22Continuation.MPSOriginalPeriodicGap
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicLiminfGap
variable {i : Type*} [Fintype i] [DecidableEq i]

/-- Exact density-matrix version of the finite full-kernel variational gap.
The excitation density need not be normalized. -/
theorem density_excitation_gap (H P : Matrix i i ℂ) (gamma : ℝ)
    (hgap : (H-gamma • (1-P)).PosSemidef)
    (C : Matrix i i ℂ) (hC : C.PosSemidef) (O : Matrix i i ℂ) :
    gamma*((O*C*Oᴴ).trace.re-(O*C*Oᴴ*P).trace.re)≤(O*C*Oᴴ*H).trace.re := by
  have hs := hC.mul_mul_conjTranspose_same O
  have hp := trace_pairing_re_nonneg hs hgap
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,
    Matrix.trace_smul,Complex.sub_re,Complex.real_smul] at hp
  change 0≤(O*C*Oᴴ*H).trace.re-
    ((gamma : ℂ)*((O*C*Oᴴ).trace-(O*C*Oᴴ*P).trace)).re at hp
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re] at hp
  linarith

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Derived from the ORIGINAL extended-real positive periodic liminf,
with one gamma and threshold for every density and excitation in every
sufficiently large physical volume. -/
theorem actual_periodic_excitation_gap (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ, 0<gamma ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ∀ C : Matrix (Word σ N) (Word σ N) ℂ, C.PosSemidef →
      ∀ O : Matrix (Word σ N) (Word σ N) ℂ,
      gamma*((O*C*Oᴴ).trace.re-(O*C*Oᴴ*periodicZeroProjection h N hN).trace.re)≤
        (O*C*Oᴴ*periodicHamiltonian h N hN).trace.re := by
  obtain ⟨gamma,hgamma,N0,hN0⟩ := original_liminf_eventual_gap h hh hl
  exact ⟨gamma,hgamma,N0,fun N hlarge hN C hC O =>
    density_excitation_gap _ _ gamma (hN0 N hlarge hN) C hC O⟩

#print axioms density_excitation_gap
#print axioms actual_periodic_excitation_gap
end B22Continuation.MPSPeriodicExcitationEnergyGap
