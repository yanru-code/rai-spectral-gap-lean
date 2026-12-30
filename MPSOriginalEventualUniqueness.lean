import MPSPeriodicBoundaryRigidity

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOriginalEventualUniqueness
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSInjectivityEquivalence
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSPeriodicGroundExistence B22Continuation.MPSPeriodicKernelComparison
open B22Continuation.MPSPhysicalCanonicalComparison B22Continuation.MPSPeriodicBoundaryRigidity
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem original_eventual_uniqueness
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ (N0 : ℕ) (hN0 : 2*s≤N0),∀ (N : ℕ) (hN : N0≤N),
      periodicMPS A N≠0 ∧ ∀ v : EuclideanSpace ℂ (Word σ N),
        periodicHamiltonian h N (by omega)*ᵥv.ofLp=0 ↔ ∃ c : ℂ,v=c • periodicMPS A N := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨R,hR,hmatch⟩ := manuscript_eventual_kernel_match hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  refine ⟨max R (2*s),le_max_right _ _,?_⟩
  intro N hN
  have hNR : R≤N := le_trans (le_max_left _ _) hN
  have hNs : 2*s≤N := le_trans (le_max_right _ _) hN
  refine ⟨periodicMPS_nonzero A rho ht N (hspan N (by omega)),?_⟩
  intro v
  constructor
  · intro hv
    have hcanon := (hmatch N (by omega) hNR v.ofLp).mp hv
    exact canonical_periodic_kernel_scalar A s hs hspan N hNs v hcanon
  · rintro ⟨c,rfl⟩
    change periodicHamiltonian h N (by omega)*ᵥ(c • (periodicMPS A N).ofLp)=0
    rw [Matrix.mulVec_smul,periodicMPS_zero_energy A rho hpd h hh hff' N (by omega),smul_zero]

#print axioms original_eventual_uniqueness
end B22Continuation.MPSOriginalEventualUniqueness
