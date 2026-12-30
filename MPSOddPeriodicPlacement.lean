import MPSPeriodicEnergySeam
import MPSComplexKernelCompression

noncomputable section
open Matrix
set_option maxHeartbeats 100000
set_option autoImplicit false
namespace B22Continuation.MPSOddPeriodicPlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicSeamLocality B22Continuation.MPSPaddingTransport
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSComplexKernelCompression B22Continuation.MPSParityCenteredOBC
open B22Continuation.MPSLocalStateFunctionals B22Continuation.MPSCenteredMarginalChannels
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem radius_odd (r : ℕ) : radius (r+r+1)=r := by unfold radius; omega

theorem cast_transition_target (n r t : ℕ) (hn : n≤r) (he : r=t) (O : LocalMat σ n) :
    castMat (congrArg (fun v => v+v+1) he) (transition n r hn O)=
      transition n t (by omega) O := by
  cases he
  rfl

theorem observed_odd (n r : ℕ) (hn : n≤r) (O : LocalMat σ n) :
    observedLinear (r+r+1) (by omega) n O=transition n r hn O := by
  have hnr : n≤radius (r+r+1) := by rw [radius_odd]; exact hn
  have ho : r+r+1=radius (r+r+1)+radius (r+r+1)+1 := by rw [radius_odd]
  unfold observedLinear
  rw [dif_pos hnr,dif_pos ho]
  change castHom ho.symm (transition n (radius (r+r+1)) hnr O)=_
  rw [castHom_apply]
  exact cast_transition_target n (radius (r+r+1)) r hnr (radius_odd r) O

theorem periodicBond_transport (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {N M : ℕ} (he : N=M) (hN : 2≤N) (j : Fin N) :
    castMat he (periodicBond h N hN j)=periodicBond h M (by omega) ⟨j.val,by omega⟩ := by
  cases he
  rfl

/-- Exact seam commutation for the ACTUAL centered physical excitation.
Odd volumes form a cofinal sequence; the gap itself is already uniform in all volumes. -/
theorem seam_commutes_transition (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n) :
    periodicBond h (r+r+1) (by omega) (Fin.last (r+r))*transition n r (by omega) O=
      transition n r (by omega) O*periodicBond h (r+r+1) (by omega) (Fin.last (r+r)) := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  have ht : n≤t := by omega
  let D := transition n t ht O
  have hc := congrArg (castMat (centerLength t)) (seam_commutes_middle h (t+t+1) D)
  simp only [MPSBufferProjectionAlgebra.castMat_mul,periodicBond_transport] at hc
  have hi : (⟨(Fin.last (t+t+1+1)).val,by omega⟩ : Fin ((t+1)+(t+1)+1))=
      Fin.last ((t+1)+(t+1)) := by apply Fin.ext; simp only [Fin.val_mk,Fin.val_last]; omega
  rw [hi] at hc
  have he : castMat (centerLength t) (MPSBoundaryTensor.embedLeft (MPSBoundaryTensor.embedRight D))=
      centeredHom t D := by rw [centeredHom_apply]; rfl
  rw [he] at hc
  rw [transition_step n t ht]
  exact hc

#print axioms radius_odd
#print axioms observed_odd
#print axioms periodicBond_transport
#print axioms seam_commutes_transition
end B22Continuation.MPSOddPeriodicPlacement
