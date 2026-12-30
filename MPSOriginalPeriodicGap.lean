import MPSPeriodicLiminfGap
import Mathlib.Data.EReal.Basic

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 100000
set_option autoImplicit false
namespace B22Continuation.MPSOriginalPeriodicGap
open B22Continuation.MPSPositiveSpectralGap B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSWordNesting
open B22Continuation.MPSLocalParent B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPaddingTransport B22Continuation.MPSPhysicalGNSPreparation
variable {i : Type*} [Fintype i] [DecidableEq i]

theorem positive_eigenvalues_nonempty (H : Matrix i i ℂ) (hH : H.PosSemidef) (hne : H≠0) :
    (positiveEigenvalues H).Nonempty := by
  obtain ⟨v,mu,hmu,hv,he⟩ := hH.isHermitian.exists_eigenvector_of_ne_zero hne
  exact ⟨mu,lt_of_le_of_ne (eigenvalue_nonneg H hH mu v hv he) hmu.symm,v,hv,he⟩

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem rightPad_injective (s : ℕ) : ∀ p, Function.Injective
    (rightPad (σ:=σ) (s:=s) · p) := by
  intro p
  induction p with
  | zero => exact Function.injective_id
  | succ p ih =>
    intro B C he
    apply ih
    exact rightHom_injective (s+p) he

theorem nonzero_periodic_H (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (N : ℕ) (hN : 2≤N) : periodicHamiltonian h N hN≠0 := by
  intro hz
  have hz' : (∑ j : Fin N,periodicBond h N hN j)*(1 : Matrix (Word σ N) (Word σ N) ℂ)=0 := by
    change periodicHamiltonian h N hN*1=0
    rw [hz,Matrix.zero_mul]
  have hall := psd_sum_zero_product _ (periodicBond_psd h hh N hN) _ hz'
  let j : Fin N := ⟨0,by omega⟩
  have hzero : periodicBond h N hN j=0 := by simpa only [Matrix.mul_one] using hall j
  have he : periodicBond h N hN j=MPSPaddingTransport.castMat (show 2+(N-2)=N by omega) (rightPad h (N-2)) := by
    letI : NeZero N := ⟨by omega⟩
    have hrot : rotateWord N hN j=Equiv.refl (Word σ N) := by
      ext w t
      change w (j+t)=w t
      have hj : j=0 := by apply Fin.ext; rfl
      rw [hj,zero_add]
    ext u v
    change castMat (show 2+(N-2)=N by omega) (rightPad h (N-2))
      (rotateWord N hN j u) (rotateWord N hN j v)=_
    rw [hrot]
    rfl
  rw [he] at hzero
  have hp : rightPad h (N-2)=0 := by
    apply castHom_injective (show 2+(N-2)=N by omega)
    simpa only [castHom_apply,map_zero] using hzero
  apply hne
  apply rightPad_injective 2 (N-2)
  simpa only [rightPad_zero] using hp

/-- The formal finite Delta is exactly the smallest POSITIVE eigenvalue,
not a canonical buffer gap and not a rank-one excitation gap. -/
theorem actual_gap_is_smallest_positive (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (N : ℕ) (hN : 2≤N) :
    IsLeast (positiveEigenvalues (periodicHamiltonian h N hN)) (periodicGap h N) := by
  rw [periodicGap,dif_pos hN]
  exact positiveGap_is_smallest _ (positive_eigenvalues_nonempty _
    (periodicHamiltonian_psd h hh N hN) (nonzero_periodic_H h hh hne N hN))

/-- Extended-real liminf also permits +infinity. No boundedness or finite
liminf is silently appended to the original positive-liminf hypothesis. -/
theorem original_liminf_eventual_gap (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ, 0<gamma ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      (periodicHamiltonian h N hN-gamma • (1-periodicZeroProjection h N hN)).PosSemidef := by
  obtain ⟨gamma,hgamma,hgl⟩ := EReal.exists_between_coe_real hl
  have hg : (0 : ℝ)<gamma := by exact_mod_cast hgamma
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hgl)
  refine ⟨gamma,hg,N0,fun N hlarge hN => ?_⟩
  apply B22Continuation.MPSFullKernelSpectralGap.actual_periodic_gap_order h hh N hN gamma
  intro mu v hmu hv he
  have hn : gamma<positiveGap (periodicHamiltonian h N hN) := by
    have hn' : gamma<periodicGap h N := by exact_mod_cast hN0 N hlarge
    simpa only [periodicGap,dif_pos hN] using hn'
  exact hn.le.trans (positiveGap_le_eigenvalue _ (periodicHamiltonian_psd h hh N hN) mu v hmu hv he)

#print axioms positive_eigenvalues_nonempty
#print axioms rightPad_injective
#print axioms nonzero_periodic_H
#print axioms actual_gap_is_smallest_positive
#print axioms original_liminf_eventual_gap
end B22Continuation.MPSOriginalPeriodicGap
