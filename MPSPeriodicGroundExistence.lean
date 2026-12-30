import MPSPeriodicMPSZeroState
import MPSPhysicalBufferAnnihilation
import MPSWordSpan
import Mathlib.Data.List.Rotate

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicGroundExistence
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSGroundProjection
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCanonicalState
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

open B22Continuation.MPSPeriodicMPSZeroState
theorem periodicMPS_base_zero (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N) :
    castMat (show 2+(N-2)=N by omega) (rightPad h (N-2))*ᵥ(periodicMPS A N).ofLp=0 := by
  have hp : periodicMPS A N ∈ groundSpace A N := ⟨1,rfl⟩
  have hz := physical_local_ground_zero A rho hrho h hh hff N hN 0
  have hb : physicalWindow h N hN 0=castMat (show 2+(N-2)=N by omega) (rightPad h (N-2)) := by
    simp only [physicalWindow,window_zero]
  rw [← hb,← groundProjection_fixes A N hp,Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]

theorem periodicMPS_bond_zero (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N) (i : Fin N) :
    periodicBond h N hN i*ᵥ(periodicMPS A N).ofLp=0 := by
  funext w
  have hz := congrFun (periodicMPS_base_zero A rho hrho h hh hff N hN) (rotateWord N hN i w)
  change (∑ v, _ * periodicMPS A N v)=0
  change (∑ v, _ * periodicMPS A N v)=0 at hz
  rw [← Equiv.sum_comp (rotateWord N hN i)] at hz
  simpa only [periodicBond,Matrix.submatrix_apply,periodicMPS_rotation] using hz

theorem periodicMPS_zero_energy (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N) :
    periodicHamiltonian h N hN*ᵥ(periodicMPS A N).ofLp=0 := by
  rw [periodicHamiltonian,Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun i _ => periodicMPS_bond_zero A rho hrho h hh hff N hN i

theorem periodicMPS_in_full_kernel (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N) :
    periodicMPS A N ∈ periodicZeroSpace h N hN := by
  apply PiLp.ext
  intro w
  exact congrFun (periodicMPS_zero_energy A rho hrho h hh hff N hN) w


theorem exists_nonzero_periodic_ground (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N)
    (hs : wordSpan A N=⊤) :
    ∃ v : EuclideanSpace ℂ (Word σ N), v≠0 ∧ v∈periodicZeroSpace h N hN :=
  ⟨periodicMPS A N,periodicMPS_nonzero A rho ht N hs,
    periodicMPS_in_full_kernel A rho hrho h hh hff N hN⟩

#print axioms periodicMPS_base_zero
#print axioms periodicMPS_bond_zero
#print axioms periodicMPS_zero_energy
#print axioms periodicMPS_in_full_kernel
#print axioms exists_nonzero_periodic_ground
end B22Continuation.MPSPeriodicGroundExistence
