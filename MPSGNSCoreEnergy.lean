import MPSCoreInterfaceEnergyLocalization

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 140000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSGNSCoreEnergy
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSPreparedGNSGap B22Continuation.MPSGNSQuadraticGap
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSPhysicalLocalEnergy
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSLocalParent B22Continuation.MPSOpenAtLength
open B22Continuation.MPSLocalExcitationPreparation
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem centered_core_placement (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    centeredHom k (placementHom k (k+1) ⟨k-k/2,by omega⟩ O)=
      blockWindow O ((k+1)+(k+1)+1) (by omega) ⟨(k-k/2)+1,by omega⟩ := by
  have he : placementHom k (k+1) ⟨k-k/2,by omega⟩ O=
      blockWindow O (k+k+1) (by omega) ⟨k-k/2,by omega⟩ := by
    rw [placementHom_apply]
    exact block_cast_window O (show k+(k+1)=k+k+1 by omega) ⟨k-k/2,by omega⟩
  rw [centeredHom_apply]
  rw [he]
  exact block_center_step O k (by omega) ⟨k-k/2,by omega⟩

/-- Genuine GNS form equals EXACTLY the core plus its two interfaces,
including the even/odd physical offset. No infinite ordinary trace. -/
theorem gns_core_energy (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    gnsLocalEnergy (canonicalState A rho hrho.posSemidef ht hf hu) h k
      (placementHom k (k+1) ⟨k-k/2,by omega⟩ O)=
      (localDensity A (k+2) rho*((window O 2 (1 : Fin 3))ᴴ*
        openAt h (k+2) (by omega)*window O 2 (1 : Fin 3))).trace.re := by
  rw [gns_local_energy_identity,canonicalState_local]
  simp only [localEnergyMatrix,centered_core_placement]
  change (localDensity A ((k+1)+(k+1)+1) rho*
    ((blockWindow O ((k+1)+(k+1)+1) (by omega) ⟨(k-k/2)+1,by omega⟩)ᴴ*
      MPSOBCMarginalFF.energy h ((k+1)+(k+1)+1)*
      blockWindow O ((k+1)+(k+1)+1) (by omega) ⟨(k-k/2)+1,by omega⟩)).trace.re=_
  rw [MPSOBCMarginalFF.energy,dif_pos (by omega)]
  exact congrArg Complex.re (physical_core_energy A rho hrho hu hf h hh hff
    k ((k+1)+(k+1)+1) (k-k/2) (by omega) O)

#print axioms centered_core_placement
#print axioms gns_core_energy
end B22Continuation.MPSGNSCoreEnergy
