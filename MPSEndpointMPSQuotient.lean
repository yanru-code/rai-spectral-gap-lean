import MPSEndpointInterlacing

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSEndpointMPSQuotient
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSLocalParent
open B22Continuation.MPSPointwiseAuxiliaryFace B22Continuation.MPSAuxiliaryPaddingDescent
open B22Continuation.MPSRawMPSLevelEquivalence B22Continuation.MPSEndpointHierarchy
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSInjectivityEquivalence
open B22Continuation.QFaceBoundaryBounds
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem endpoint_pointwise_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian)
    (hcert : (endpointSlack h (n+1) (by omega) delta Y).PosSemidef) :
    let Z := Y-(Y*localDensity A n rho).trace • (1 : Matrix (Word σ n) (Word σ n) ℂ)
    Z.IsHermitian ∧ Z=excitedProjection A n*Z*excitedProjection A n ∧
      endpointSlack h (n+1) (by omega) delta Z=endpointSlack h (n+1) (by omega) delta Y := by
  have hcp : (conservativeSlack h (n+2) (by omega) delta (embedRight Y)).PosSemidef := by
    rw [endpoint_certificate_padding h n hn delta Y]
    exact embedRight_psd hcert
  obtain ⟨hZp,hzp,hlp,hfacep,heqp⟩ := pointwise_auxiliary_face A rho hrho ht hu hf r hspan h hh hff
    (n+1) (by omega) delta (embedRight Y) (embedRight_hermitian hY) hcp
  have homega : (embedRight Y*localDensity A (n+1) rho).trace=(Y*localDensity A n rho).trace := by
    rw [Matrix.trace_mul_comm,right_expectation A rho hu,Matrix.trace_mul_comm]
  let c := (Y*localDensity A n rho).trace
  let Z := Y-c • (1 : Matrix (Word σ n) (Word σ n) ℂ)
  have hp : rightPad Z 1*groundProjection A (n+1)=0 := by
    rw [show Z=Y-c • 1 from rfl,MPSPaddingTransport.rightPad_sub,pad_complex_smul,rightPad_one]
    change (embedRight Y-c • 1)*groundProjection A (n+1)=0
    simpa only [homega] using hzp
  have hz : Z*groundProjection A n=0 := padding_ground_zero_descends A rho hrho hu n 1 Z hp
  have hZ : Z.IsHermitian := centered_hermitian A rho hrho.posSemidef n Y hY
  have hface : Z=excitedProjection A n*Z*excitedProjection A n :=
    supported_constraint_on_face hZ (excitedProjection_hermitian A n)
      (by simpa only [excitedProjection,sub_sub_cancel] using hz)
  have hL : embedLeft Z=embedLeft Y-c • (1 : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := by
    change leftHom n (Y-c • 1)=leftHom n Y-c • 1
    rw [map_sub,map_smul,map_one]
  have hR : embedRight Z=embedRight Y-c • (1 : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := by
    change rightHom n (Y-c • 1)=rightHom n Y-c • 1
    rw [map_sub,map_smul,map_one]
  have hco : embedLeft Z-embedRight Z=embedLeft Y-embedRight Y := by rw [hL,hR];abel
  refine ⟨hZ,hface,?_⟩
  change endpointSlack h (n+1) (by omega) delta Z=endpointSlack h (n+1) (by omega) delta Y
  change _+(embedLeft Z-embedRight Z)=_+(embedLeft Y-embedRight Y)
  rw [hco]

theorem endpoint_supported_slack (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n) (delta : ℝ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian)
    (hface : Y=excitedProjection A n*Y*excitedProjection A n) :
    endpointSlack h (n+1) (by omega) delta Y=
      excitedProjection A (n+1)*endpointSlack h (n+1) (by omega) delta Y*excitedProjection A (n+1) := by
  let E := endpointJ h (n+1) (by omega)-cutoffJ h (n+1) (by omega)
  have hE : E.PosSemidef := endpoint_extra_psd h hh (n+1) (by omega)
  have hz : E*groundProjection A (n+1)=0 := by
    dsimp only [E,endpointJ]
    rw [add_sub_cancel_left,Matrix.add_mul,Matrix.mul_assoc,
      physical_local_ground_zero A rho hrho h hh hff,Matrix.mul_zero,
      Matrix.mul_assoc,physical_local_ground_zero A rho hrho h hh hff,Matrix.mul_zero,add_zero]
  have hEs : E=excitedProjection A (n+1)*E*excitedProjection A (n+1) :=
    supported_constraint_on_face hE.isHermitian (excitedProjection_hermitian A (n+1))
      (by simpa only [excitedProjection,sub_sub_cancel] using hz)
  have hr := supported_slack A rho hrho h hh hup hff n hn delta Y hY hface
  have he : endpointSlack h (n+1) (by omega) delta Y=conservativeSlack h (n+1) (by omega) delta Y+E := by
    dsimp only [endpointSlack,conservativeSlack,E]
    abel
  simp only [he,Matrix.mul_add,Matrix.add_mul,← hr,← hEs]

def mpsEndpointValues (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (m : ℕ) (hm : 4≤m) : Set ℝ :=
  {delta | ∃ Y : Matrix (Word σ (m-1)) (Word σ (m-1)) ℂ,Y.IsHermitian ∧
    Y=excitedProjection A (m-1)*Y*excitedProjection A (m-1) ∧
    (excitedProjection A m*endpointSlack h m hm delta Y*excitedProjection A m).PosSemidef}

theorem original_endpoint_values_equivalence (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m)) :
    ∀ (m : ℕ) (hm : 4≤m),endpointValues h m hm=mpsEndpointValues A h m hm ∧
      endpointOptimum h m hm=sSup (mpsEndpointValues A h m hm) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  intro m hm
  have he : endpointValues h m hm=mpsEndpointValues A h m hm := by
    cases m with
    | zero => omega
    | succ n =>
      ext delta
      simp only [endpointValues,mpsEndpointValues,Set.mem_setOf_eq]
      constructor
      · rintro ⟨Y,hY,hcert⟩
        obtain ⟨hZ,hface,heq⟩ := endpoint_pointwise_face A rho hpd ht hu hf (s-1) hspan h hh hff' n (by omega) delta Y hY hcert
        refine ⟨_,hZ,hface,?_⟩
        have hnew := hcert
        rw [← heq] at hnew
        simpa only [(excitedProjection_hermitian A (n+1)).eq] using hnew.conjTranspose_mul_mul_same (excitedProjection A (n+1))
      · rintro ⟨Y,hY,hface,hcert⟩
        refine ⟨Y,hY,?_⟩
        rw [endpoint_supported_slack A rho hpd h hh hup hff' n (by omega) delta Y hY hface]
        exact hcert
  exact ⟨he,congrArg sSup he⟩

#print axioms endpoint_pointwise_face
#print axioms endpoint_supported_slack
#print axioms original_endpoint_values_equivalence
end B22Continuation.MPSEndpointMPSQuotient
