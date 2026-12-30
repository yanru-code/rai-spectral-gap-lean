import MPSMainBaselineClosure
import MPSOriginalMainTheorem
import MPSOriginalUniformConvergence
import MPSHierarchyConvergenceTransfer
import MPSEndpointMPSQuotient
import MPSOriginalEventualUniqueness

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 30000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSMainCommonThreshold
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

open B22Continuation.MPSOriginalMainTheorem B22Continuation.MPSOriginalUniformConvergence

open B22Continuation.MPSMainBaselineClosure
theorem original_main_common_threshold
    (hdim : 2≤Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (hinj : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ (s : ℕ) (hs : 2≤s) (Delta C_h : ℝ),MainProperties A h s hs Delta C_h ∧
      ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∃ hm : 4≤m,
        (0≤Delta-conservativeOptimum h m hm ∧ Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-endpointOptimum h m hm ∧ Delta-endpointOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-mpsConservativeOptimum A h m hm ∧ Delta-mpsConservativeOptimum A h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-sSup (mpsEndpointValues A h m hm) ∧ Delta-sSup (mpsEndpointValues A h m hm)≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        ∀ (N : ℕ) (hN : m≤N),periodicGap h N-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨s,hs,Delta,C_h,hM,mu,hmu,huRate⟩ := original_main_baseline hdim A rho hrho ht hu hf h hh hne hup hff hinj hunique hl
  have hquant : ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∃ hm : 4≤m,
      (0≤Delta-conservativeOptimum h m hm ∧ Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
      (0≤Delta-endpointOptimum h m hm ∧ Delta-endpointOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
      (0≤Delta-mpsConservativeOptimum A h m hm ∧ Delta-mpsConservativeOptimum A h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
      (0≤Delta-sSup (mpsEndpointValues A h m hm) ∧ Delta-sSup (mpsEndpointValues A h m hm)≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) := by
    rcases hM with ⟨hD,hC,hd,hend,hmp,hem,hg,he,hlevels,hq,hcert,hcomp,huniq⟩
    exact hq
  obtain ⟨mr,hmr,hrate⟩ := hquant
  refine ⟨s,hs,Delta,C_h,hM,max mr mu,le_trans hmr (le_max_left _ _),?_⟩
  intro m hm
  obtain ⟨hm4,h1,h2,h3,h4⟩ := hrate m (le_trans (le_max_left _ _) hm)
  obtain ⟨hmU,hfinite⟩ := huRate m (le_trans (le_max_right _ _) hm)
  exact ⟨hm4,h1,h2,h3,h4,hfinite⟩

set_option pp.proofs false in
#print original_main_common_threshold
#print axioms original_main_common_threshold
end B22Continuation.MPSMainCommonThreshold
