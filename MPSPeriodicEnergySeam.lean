import MPSPeriodicSeamLocality
import MPSCenteredBlockPlacement

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicEnergySeam
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicSeamLocality B22Continuation.MPSPeriodicOBCRestriction
open B22Continuation.MPSPaddingTransport B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSOpenAtLength B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSCenteredBlockPlacement
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem periodic_open_plus_seam (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) :
    periodicHamiltonian h (n+2) (by omega)=openAt h (n+2) (by omega)+
      periodicBond h (n+2) (by omega) (Fin.last (n+1)) := by
  rw [periodicHamiltonian,Fin.sum_univ_castSucc,openAt_window_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact periodicBond_eq_window h (n+2) (by omega) j

theorem seam_annihilates_ground_matrix (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n : ℕ) (C : Matrix (Word σ (n+2)) (Word σ (n+2)) ℂ)
    (hz : periodicHamiltonian h (n+2) (by omega)*C=0) :
    periodicBond h (n+2) (by omega) (Fin.last (n+1))*C=0 := by
  exact psd_sum_zero_product _ (periodicBond_psd h hh (n+2) (by omega)) C hz _

/-- The ACTUAL seam contribution vanishes after a strictly interior
excitation, because of FF and exact commutation, not because it is omitted. -/
theorem seam_annihilates_excited_density (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n : ℕ) (C : Matrix (Word σ (n+2)) (Word σ (n+2)) ℂ)
    (hz : periodicHamiltonian h (n+2) (by omega)*C=0)
    (D : Matrix (Word σ n) (Word σ n) ℂ) :
    let O := embedLeft (embedRight D)
    periodicBond h (n+2) (by omega) (Fin.last (n+1))*(O*C*Oᴴ)=0 := by
  dsimp only
  have hc := seam_commutes_middle h n D
  have hz' := seam_annihilates_ground_matrix h hh n C hz
  calc
    _ = ((periodicBond h (n+2) (by omega) (Fin.last (n+1))*embedLeft (embedRight D))*C)*
        (embedLeft (embedRight D))ᴴ := by simp only [Matrix.mul_assoc]
    _ = embedLeft (embedRight D)*(periodicBond h (n+2) (by omega) (Fin.last (n+1))*C)*
        (embedLeft (embedRight D))ᴴ := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hz']; simp

theorem periodic_excitation_energy_equals_open (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n : ℕ) (C : Matrix (Word σ (n+2)) (Word σ (n+2)) ℂ)
    (hz : periodicHamiltonian h (n+2) (by omega)*C=0)
    (D : Matrix (Word σ n) (Word σ n) ℂ) :
    let O := embedLeft (embedRight D)
    (O*C*Oᴴ*periodicHamiltonian h (n+2) (by omega)).trace=
      (O*C*Oᴴ*openAt h (n+2) (by omega)).trace := by
  dsimp only
  rw [periodic_open_plus_seam,Matrix.mul_add,Matrix.trace_add,
    Matrix.trace_mul_comm (_*C*_ ) (periodicBond h (n+2) (by omega) (Fin.last (n+1))),
    seam_annihilates_excited_density h hh n C hz D,Matrix.trace_zero,add_zero]

#print axioms periodic_open_plus_seam
#print axioms seam_annihilates_ground_matrix
#print axioms seam_annihilates_excited_density
#print axioms periodic_excitation_energy_equals_open
end B22Continuation.MPSPeriodicEnergySeam
