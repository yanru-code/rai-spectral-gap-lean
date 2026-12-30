import MPSRawAdditiveReverse
import MPSUniformBracketLimits
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOriginalOrdinaryLimits
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSRawAdditiveReverse B22Continuation.MPSUniformBracketLimits
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSRawStrongDuality
open B22Continuation.MPSConservativePeriodicSDP
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem original_ordinary_limits
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ Delta : ℝ,0<Delta ∧ Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      Tendsto (periodicGap h) atTop (𝓝 Delta) ∧
      Filter.liminf (fun N => (periodicGap h N : EReal)) atTop=(Delta : EReal) ∧
      ∀ (m : ℕ) (hm : 4≤m),conservativeOptimum h m hm≤Delta := by
  have hsound : ∀ m : ℕ,4≤m → ∀ N : ℕ,2*m≤N → conservativeSequence h m≤periodicGap h N := by
    intro m hm N hN
    rw [conservative_sequence_eq h m hm]
    exact conservative_optimum_gap_bound h hh hne m hm N hN
  have hreverse : ∀ eps : ℝ,0<eps → ∃ m0 : ℕ,∀ m : ℕ,m0≤m → ∀ N : ℕ,m≤N →
      periodicGap h N≤conservativeSequence h m+eps := by
    intro eps heps
    obtain ⟨m0,hm0,he⟩ := original_additive_reverse hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl eps heps
    exact ⟨m0,he⟩
  obtain ⟨Delta,hd,hg⟩ := bracket_common_limit (periodicGap h) (conservativeSequence h) hsound hreverse
  have he : Filter.liminf (fun N => (periodicGap h N : EReal)) atTop=(Delta : EReal) :=
    (EReal.tendsto_coe.mpr hg).liminf_eq
  have hpos : 0<Delta := by
    have hepos : (0 : EReal)<(Delta : EReal) := by rwa [he] at hl
    exact_mod_cast hepos
  refine ⟨Delta,hpos,hd,hg,he,?_⟩
  intro m hm
  apply ge_of_tendsto hg
  exact eventually_atTop.mpr ⟨2*m,fun N hN => conservative_optimum_gap_bound h hh hne m hm N hN⟩

/-- Completeness includes actual original Hermitian SDP certificates at
every sufficiently large level, not only a numerical supremum sequence. -/
theorem original_algorithm_completeness
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ Delta : ℝ,0<Delta ∧ Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      Tendsto (periodicGap h) atTop (𝓝 Delta) ∧
      ∀ target : ℝ,target<Delta → ∃ m0 : ℕ,∀ m : ℕ,m0≤m →
      ∃ hm : 4≤m,∃ Y : Matrix (Word σ (m-1)) (Word σ (m-1)) ℂ,Y.IsHermitian ∧
        (conservativeSlack h m hm (conservativeOptimum h m hm) Y).PosSemidef ∧
        target<conservativeOptimum h m hm := by
  obtain ⟨Delta,hpos,hd,hg,he,hbound⟩ := original_ordinary_limits hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  refine ⟨Delta,hpos,hd,hg,?_⟩
  intro target htarget
  obtain ⟨m0,hm0⟩ := eventually_atTop.mp (hd.eventually (lt_mem_nhds htarget))
  refine ⟨max m0 4,?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    have hm4 : 4≤n+1 := le_trans (le_max_right _ _) hm
    have htargetm := hm0 (n+1) (le_trans (le_max_left _ _) hm)
    rw [conservative_sequence_eq h (n+1) hm4] at htargetm
    obtain ⟨Y,hY,hcert,hglb,hnear⟩ := original_raw_strong_duality h hh hne hup n (by omega)
    exact ⟨hm4,Y,hY,hcert,htargetm⟩

#print axioms original_ordinary_limits
#print axioms original_algorithm_completeness
end B22Continuation.MPSOriginalOrdinaryLimits
