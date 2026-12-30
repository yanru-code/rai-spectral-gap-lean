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
namespace B22Continuation.MPSMainBaselineClosure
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

/-- Literal complete conclusion of the compiled original_main, factored
only as an output proposition. This is not an additional hypothesis. -/
def MainProperties (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (s : ℕ) (hs : 2≤s) (Delta C_h : ℝ) : Prop :=
  0<Delta ∧ 0<C_h ∧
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
          periodicHamiltonian h N (by omega)*ᵥv.ofLp=0 ↔ ∃ c : ℂ,v=c • periodicMPS A N)

theorem mainProperties_mono (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (s : ℕ) (hs : 2≤s) (Delta C1 C2 : ℝ) (h12 : C1≤C2)
    (hm : MainProperties A h s hs Delta C1) : MainProperties A h s hs Delta C2 := by
  rcases hm with ⟨hD,hC,hd,hend,hmp,hem,hg,he,hlevels,hquant,hcert,hcomp,huniq⟩
  have hC2 : 0<C2 := hC.trans_le h12
  refine ⟨hD,hC2,hd,hend,hmp,hem,hg,he,hlevels,?_,hcert,hcomp,huniq⟩
  rcases hquant with ⟨m0,hm0,hq⟩
  refine ⟨m0,hm0,?_⟩
  intro m hml
  obtain ⟨hm4,⟨hl1,hu1⟩,⟨hl2,hu2⟩,⟨hl3,hu3⟩,⟨hl4,hu4⟩⟩ := hq m hml
  have hb := mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg (Real.log (m : ℝ)/(m : ℝ)))
  exact ⟨hm4,⟨hl1,hu1.trans hb⟩,⟨hl2,hu2.trans hb⟩,⟨hl3,hu3.trans hb⟩,⟨hl4,hu4.trans hb⟩⟩

theorem original_main_baseline
    (hdim : 2≤Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (hinj : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ (s : ℕ) (hs : 2≤s) (Delta C_h : ℝ),
      MainProperties A h s hs Delta C_h ∧
      ∃ m0 : ℕ,4≤m0 ∧ ∀ (m : ℕ),m0≤m → ∃ hm : 4≤m,
        ∀ (N : ℕ) (hN : m≤N),
          periodicGap h N-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨s,hs,Delta,Cmain,hmain⟩ := B22Continuation.MPSOriginalMainTheorem.original_main hdim A rho hrho ht hu hf h hh hne hup hff hinj hunique hl
  have hM : MainProperties A h s hs Delta Cmain := hmain
  obtain ⟨r,hr⟩ := hinj
  let su := max (r+1) 2
  have hsu : 2≤su := le_max_right _ _
  have hspan : ∀ m,su-1≤m → Function.Injective (manuscriptMap A m) := by
    intro m hm
    apply hr m
    have hh : r+1≤su := le_max_left _ _
    omega
  obtain ⟨Du,Cu,hDu,hCu,hdu,hgu,heu,m0,hm0,huniform⟩ := original_uniform_quantitative_convergence
    (by omega) A rho hrho ht hu hf h hh hne hup hff su hsu hspan hunique hl
  let C := max Cmain Cu
  refine ⟨s,hs,Delta,C,mainProperties_mono A h s hs Delta Cmain C (le_max_left _ _) hM,m0,hm0,?_⟩
  intro m hm
  obtain ⟨hm4,hbound⟩ := huniform m hm
  refine ⟨hm4,?_⟩
  intro N hN
  exact (hbound N hN).trans (mul_le_mul_of_nonneg_right (le_max_right Cmain Cu) (Real.sqrt_nonneg _))

set_option pp.proofs false in
#print original_main_baseline
#print axioms mainProperties_mono
#print axioms original_main_baseline
end B22Continuation.MPSMainBaselineClosure
