import MPSLocalEnergyCommutator
import MPSPeriodicGroundStateLimits

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 150000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalLocalEnergy
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicEnergySeam B22Continuation.MPSPeriodicOBCRestriction
open B22Continuation.MPSOddPeriodicPlacement B22Continuation.MPSLocalEnergyCommutator
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPeriodicGroundStateLimits B22Continuation.MPSComplexKernelCompression
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

def localEnergyMatrix (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (O : LocalMat σ n) :=
  (centeredHom n O)ᴴ*energy h ((n+1)+(n+1)+1)*centeredHom n O

theorem periodic_open_energy (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    periodicHamiltonian h N hN=energy h N+periodicBond h N hN ⟨N-1,by omega⟩ := by
  obtain ⟨q,hq⟩ : ∃ q, N=q+2 := ⟨N-2,by omega⟩
  subst N
  change periodicHamiltonian h (q+2) hN=energy h (q+2)+
    periodicBond h (q+2) hN (Fin.last (q+1))
  rw [energy,dif_pos hN]
  exact periodic_open_plus_seam h q

theorem transition_via_next (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n) :
    transition n r (by omega) O=transition (n+1) r hn (centeredHom n O) := by
  have ht : transition n (n+1) (Nat.le_succ n) O=centeredHom n O := by
    rw [transition_step n n le_rfl,transition_self]
    rfl
  have hc := congrArg (fun f : LocalMat σ n →⋆ₐ[ℂ] LocalMat σ r => f O)
    (transition_trans n (n+1) r (Nat.le_succ n) hn)
  change transition (n+1) r hn (transition n (n+1) (Nat.le_succ n) O)=_ at hc
  rw [ht] at hc
  exact hc.symm

theorem periodic_commutator_localization (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n) :
    let A := transition n r (by omega) O
    let L := transition (n+1) r hn (energy h ((n+1)+(n+1)+1))
    periodicHamiltonian h (r+r+1) (by omega)*A-A*periodicHamiltonian h (r+r+1) (by omega)=L*A-A*L := by
  dsimp only
  have hc := open_commutator_localization h n r hn O
  have hs := seam_commutes_transition h n r hn O
  rw [periodic_open_energy]
  have hi : (⟨r+r+1-1,by omega⟩ : Fin (r+r+1))=Fin.last (r+r) := by apply Fin.ext; simp
  rw [hi]
  simp only [Matrix.add_mul,Matrix.mul_add]
  dsimp only at hc
  rw [hs]
  convert hc using 1 <;> abel

theorem local_energy_annihilates_ground (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n r : ℕ) (hn : n+1≤r)
    (C : Matrix (Word σ (r+r+1)) (Word σ (r+r+1)) ℂ)
    (hz : periodicHamiltonian h (r+r+1) (by omega)*C=0) :
    transition (n+1) r hn (energy h ((n+1)+(n+1)+1))*C=0 := by
  have hall := psd_sum_zero_product _ (periodicBond_psd h hh (r+r+1) (by omega)) C hz
  rw [transition_local_energy h (n+1) r hn (by omega),Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← periodicBond_eq_window]
  exact hall _

/-- Exact physical periodic energy equals ONE fixed local matrix energy,
including BOTH interfaces. No infinite-dimensional ordinary trace is introduced. -/
theorem actual_finite_energy_identity (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n)
    (C : Matrix (Word σ (r+r+1)) (Word σ (r+r+1)) ℂ)
    (hz : periodicHamiltonian h (r+r+1) (by omega)*C=0) :
    let A := transition n r (by omega) O
    (A*C*Aᴴ*periodicHamiltonian h (r+r+1) (by omega)).trace=
      (C*transition (n+1) r hn (localEnergyMatrix h n O)).trace := by
  dsimp only
  let A := transition n r (by omega) O
  let H := periodicHamiltonian h (r+r+1) (by omega)
  let L := transition (n+1) r hn (energy h ((n+1)+(n+1)+1))
  have hLC : L*C=0 := local_energy_annihilates_ground h hh n r hn C hz
  have hDC : (H-L)*C=0 := by rw [Matrix.sub_mul,hz,hLC,sub_self]
  have hcom : (H-L)*A=A*(H-L) := by
    have hc := periodic_commutator_localization h n r hn O
    dsimp only at hc
    change H*A-A*H=L*A-A*L at hc
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    apply sub_eq_zero.mp
    calc
      _ = (H*A-A*H)-(L*A-A*L) := by abel
      _ = 0 := by rw [hc,sub_self]
  have hDS : (H-L)*(A*C*Aᴴ)=0 := by
    calc
      _ = ((H-L)*A)*C*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A*((H-L)*C)*Aᴴ := by rw [hcom]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDC]; simp
  have hEL : (A*C*Aᴴ*H).trace=(A*C*Aᴴ*L).trace := by
    apply sub_eq_zero.mp
    rw [← Matrix.trace_sub,← Matrix.mul_sub,Matrix.trace_mul_comm,hDS,Matrix.trace_zero]
  have hform : Aᴴ*L*A=transition (n+1) r hn (localEnergyMatrix h n O) := by
    dsimp [A,L,localEnergyMatrix]
    rw [transition_via_next n r hn O]
    simp only [map_mul]
    rw [show transition (n+1) r hn ((centeredHom n O)ᴴ)=
      (transition (n+1) r hn (centeredHom n O))ᴴ from map_star (transition (n+1) r hn) (centeredHom n O)]
  change (A*C*Aᴴ*H).trace=_
  rw [hEL]
  calc
    _ = (C*(Aᴴ*L*A)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm A (C*(Aᴴ*L))
    _ = _ := by rw [hform]

/-- The actual periodic physical energy converges uniformly over ALL
normalized ground densities to the fixed local quadratic-form value. -/
theorem physical_energy_local_limit (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega) (n : ℕ) (O : LocalMat σ n) :
    ∀ eps : ℝ, 0<eps → ∃ r0 : ℕ, ∀ r : ℕ, r0≤r → ∀ hn : n+1≤r,
      ∀ C : Matrix (Word σ (r+r+1)) (Word σ (r+r+1)) ℂ,
      C.PosSemidef → C.trace=1 → periodicHamiltonian h (r+r+1) (by omega)*C=0 →
      let A := transition n r (by omega) O
      ‖(A*C*Aᴴ*periodicHamiltonian h (r+r+1) (by omega)).trace-
        omega.functional (localToGlobal (n+1) (localEnergyMatrix h n O))‖<eps := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := periodic_ground_expectations_uniform hc omega h hh hunique (n+1)
    (localEnergyMatrix h n O) eps heps
  refine ⟨N0,fun r hlarge hn C hC ht hz => ?_⟩
  have hb := hN0 (r+r+1) (by omega) (by omega) C hC ht hz
  rw [← observedLinear_apply,observed_odd (n+1) r hn] at hb
  dsimp only
  rw [actual_finite_energy_identity h hh n r hn O C hz]
  exact hb

#print axioms periodic_open_energy
#print axioms transition_via_next
#print axioms periodic_commutator_localization
#print axioms local_energy_annihilates_ground
#print axioms actual_finite_energy_identity
#print axioms physical_energy_local_limit
end B22Continuation.MPSPhysicalLocalEnergy
