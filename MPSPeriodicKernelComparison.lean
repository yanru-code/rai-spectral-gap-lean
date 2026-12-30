import MPSConservativeSoundness

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicKernelComparison
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSPeriodicTranslationCounts B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSPeriodicCoboundary B22Continuation.MPSPhysicalCanonicalComparison
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSCanonicalState
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Reverse local domination is derived from the original contraction
bound and local FF support; no kernel-matching premise is used. -/
theorem local_canonical_dominates (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ) (hs : 2≤s) :
    (excitedProjection A s-physicalWindow h s hs 0).PosSemidef := by
  let Q := excitedProjection A s
  let B := physicalWindow h s hs 0
  have hz : B*groundProjection A s=0 := physical_local_ground_zero A rho hrho h hh hff s hs 0
  have hBQ : B*Q=B := by
    dsimp [Q]
    rw [excitedProjection,Matrix.mul_sub,Matrix.mul_one,hz,sub_zero]
  have hQB : Q*B=B := by
    simpa only [Matrix.conjTranspose_mul,(excitedProjection_hermitian A s).eq,
      (physicalWindow_psd h hh s hs 0).isHermitian.eq,Q,B] using congrArg Matrix.conjTranspose hBQ
  have hp := (physicalWindow_upper h hup s hs 0).conjTranspose_mul_mul_same Q
  rw [(excitedProjection_hermitian A s).eq] at hp
  have he : Q*(1-B)*Q=Q-B := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,excitedProjection_idempotent,
      hQB,hBQ]
  change (Q*(1-B)*Q).PosSemidef at hp
  rwa [he] at hp

theorem canonical_dominates_physical (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ) (hs : 2≤s)
    (N : ℕ) (hN : 2≤N) (hfit : s≤N) :
    (canonicalPeriodicParent A s N hN hfit-periodicHamiltonian h N hN).PosSemidef := by
  letI : NeZero N := ⟨by omega⟩
  have hp := periodicSum_psd _ (local_canonical_dominates A rho hrho h hh hup hff s hs) N hN hfit
  rw [periodicSum_sub] at hp
  have he : periodicSum (physicalWindow h s hs 0) N hN hfit=periodicHamiltonian h N hN := by
    unfold periodicSum periodicHamiltonian
    apply Finset.sum_congr rfl
    intro i hi
    rw [periodic_physicalWindow]
    simp only [Fin.val_zero,show (⟨0,by omega⟩ : Fin N)=0 from rfl,add_zero]
  rwa [he] at hp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem kernel_of_domination (B H : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (hcomp : (H-B).PosSemidef) (v : ι → ℂ) (hv : H*ᵥv=0) : B*ᵥv=0 := by
  have hp := hcomp.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec,hv,dotProduct_sub,dotProduct_zero,zero_sub] at hp
  exact hB.dotProduct_mulVec_zero_iff.mp
    (le_antisymm (neg_nonneg.mp hp) (hB.dotProduct_mulVec_nonneg v))

variable (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (s : ℕ) (hs : 2≤s) (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)
include hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl

/-- Equality of the COMPLETE physical and canonical periodic kernels.
This does not assert that either kernel is one dimensional. -/
theorem manuscript_eventual_kernel_match :
    ∃ (R : ℕ) (hR : s≤R),∀ (N : ℕ) (hN : 2≤N) (hfit : R≤N)
      (v : Word σ N → ℂ),periodicHamiltonian h N hN*ᵥv=0 ↔
        canonicalPeriodicParent A s N hN (by omega)*ᵥv=0 := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨R,hR,c,hcpos,hcomp⟩ :=
    manuscript_fixed_comparison hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  refine ⟨R,hR,fun N hN hfit v => ?_⟩
  have hG := periodicSum_psd (excitedProjection A s)
    (B22Continuation.PSDTraceSupport.hermitian_idempotent_psd
      (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)) N hN (by omega)
  constructor
  · intro hv
    have hz := kernel_of_domination _ _ (hG.smul hcpos.le) (hcomp N hN hfit) v hv
    rw [Matrix.smul_mulVec] at hz
    exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt hcpos)
  · intro hv
    exact kernel_of_domination _ _ (periodicHamiltonian_psd h hh N hN)
      (canonical_dominates_physical A rho hpd h hh hup hff' s hs N hN (by omega)) v hv

#print axioms local_canonical_dominates
#print axioms canonical_dominates_physical
#print axioms kernel_of_domination
#print axioms manuscript_eventual_kernel_match
end B22Continuation.MPSPeriodicKernelComparison
