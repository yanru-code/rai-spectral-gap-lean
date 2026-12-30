import MPSHierarchyConvergenceTransfer
import MPSEndpointMPSQuotient
import MPSOriginalEventualUniqueness

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 30000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOriginalMainTheorem
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSRawAdditiveReverse
open B22Continuation.MPSRawMPSLevelEquivalence B22Continuation.MPSEndpointHierarchy
open B22Continuation.MPSEndpointInterlacing B22Continuation.MPSHierarchyConvergenceTransfer
open B22Continuation.MPSEndpointMPSQuotient B22Continuation.MPSOriginalOrdinaryLimits
open B22Continuation.MPSOriginalEventualUniqueness B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPhysicalCanonicalComparison
open B22Continuation.MPSPeriodicTranslationCounts
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def mpsEndpointSequence (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (m : ℕ) : ℝ :=
  if hm : 4≤m then sSup (mpsEndpointValues A h m hm) else 0

/-- Actual original-model conclusions. Eventual injectivity is an
existential input; every working length and all constants are outputs.
No Slater, mixing, comparison, beta, kernel rank or error bound is assumed. -/
theorem original_main
    (hdim : 2≤Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (hinj : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ (s : ℕ) (hs : 2≤s) (Delta C_h : ℝ),0<Delta ∧ 0<C_h ∧
      Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      Tendsto (endpointSequence h) atTop (𝓝 Delta) ∧
      Tendsto (mpsSequence A h) atTop (𝓝 Delta) ∧
      Tendsto (mpsEndpointSequence A h) atTop (𝓝 Delta) ∧
      Tendsto (periodicGap h) atTop (𝓝 Delta) ∧
      Filter.liminf (fun N => (periodicGap h N : EReal)) atTop=(Delta : EReal) ∧
      (∀ (m : ℕ) (hm : 4≤m),
        conservativeValues h m hm=mpsConservativeValues A h m hm ∧
        endpointValues h m hm=mpsEndpointValues A h m hm ∧
        conservativeOptimum h m hm=mpsConservativeOptimum A h m hm ∧
        endpointOptimum h m hm=sSup (mpsEndpointValues A h m hm) ∧
        conservativeOptimum h m hm≤endpointOptimum h m hm ∧
        endpointOptimum h m hm≤conservativeOptimum h (m+1) (by omega) ∧
        ∀ N : ℕ,2*m≤N → conservativeOptimum h m hm≤periodicGap h N) ∧
      (∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∃ hm : 4≤m,
        (0≤Delta-conservativeOptimum h m hm ∧ Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-endpointOptimum h m hm ∧ Delta-endpointOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-mpsConservativeOptimum A h m hm ∧ Delta-mpsConservativeOptimum A h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-sSup (mpsEndpointValues A h m hm) ∧ Delta-sSup (mpsEndpointValues A h m hm)≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)))) ∧
      (∀ target : ℝ,target<Delta → ∃ m0 : ℕ,∀ m : ℕ,m0≤m →
        ∃ hm : 4≤m,∃ Y : Matrix (Word σ (m-1)) (Word σ (m-1)) ℂ,Y.IsHermitian ∧
          (conservativeSlack h m hm (conservativeOptimum h m hm) Y).PosSemidef ∧ target<conservativeOptimum h m hm) ∧
      (∃ (R : ℕ) (hR : s≤R) (c : ℝ),0<c ∧
        ∀ (N : ℕ) (hN : 2≤N) (hfit : R≤N),
          (periodicHamiltonian h N hN-c • canonicalPeriodicParent A s N hN (by omega)).PosSemidef) ∧
      (∃ (N0 : ℕ) (hN0 : 2*s≤N0),∀ (N : ℕ) (hN : N0≤N),
        periodicMPS A N≠0 ∧ ∀ v : EuclideanSpace ℂ (Word σ N),
          periodicHamiltonian h N (by omega)*ᵥv.ofLp=0 ↔ ∃ c : ℂ,v=c • periodicMPS A N) := by
  obtain ⟨r,hr⟩ := hinj
  let s := max (r+1) 2
  have hs : 2≤s := le_max_right _ _
  have hspan : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m) := by
    intro m hm
    apply hr m
    have hh : r+1≤s := le_max_left _ _
    omega
  have hc : 0<Fintype.card σ := by omega
  obtain ⟨Delta,C_h,hD,hC,hd,hend,hmps,hg,he,m0,hm0,hrate⟩ := original_hierarchy_transfer
    hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl
  have hlevels := original_all_levels_equivalence A rho hrho ht hu hf h hh hup hff s hs hspan
  have helevels := original_endpoint_values_equivalence A rho hrho ht hu hf h hh hup hff s hs hspan
  have hemp : Tendsto (mpsEndpointSequence A h) atTop (𝓝 Delta) := by
    apply hend.congr'
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
    simp only [endpointSequence,mpsEndpointSequence,dif_pos hm]
    exact (helevels m hm).2
  obtain ⟨Dcert,hDp,hdcert,hgcert,hcert⟩ := original_algorithm_completeness hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl
  have hDc : Dcert=Delta := tendsto_nhds_unique hdcert hd
  subst Dcert
  have hcomp := manuscript_fixed_comparison hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl
  have huniq := original_eventual_uniqueness hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl
  refine ⟨s,hs,Delta,C_h,hD,hC,hd,hend,hmps,hemp,hg,he,?_,?_,hcert,hcomp,huniq⟩
  · intro m hm
    obtain ⟨hle,hle'⟩ := original_endpoint_interlacing h hh hne hup m hm
    exact ⟨(hlevels m hm).1,(helevels m hm).1,(hlevels m hm).2,(helevels m hm).2,hle,hle',
      fun N hN => conservative_optimum_gap_bound h hh hne m hm N hN⟩
  · refine ⟨m0,hm0,?_⟩
    intro m hm
    obtain ⟨hm4,heq,hle,hle',helo,hehi,hmlo,hmhi⟩ := hrate m hm
    have her := (helevels m hm4).2
    refine ⟨hm4,?_,⟨helo,hehi⟩,⟨hmlo,hmhi⟩,?_⟩
    · simpa only [heq] using And.intro hmlo hmhi
    · simpa only [← her] using And.intro helo hehi

set_option pp.proofs false in
#print original_main
#print axioms original_main
end B22Continuation.MPSOriginalMainTheorem
