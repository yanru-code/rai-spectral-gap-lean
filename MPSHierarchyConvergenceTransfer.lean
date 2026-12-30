import MPSEndpointInterlacing
import MPSOriginalQuantitativeConvergence

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSHierarchyConvergenceTransfer
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSRawAdditiveReverse
open B22Continuation.MPSRawMPSLevelEquivalence B22Continuation.MPSEndpointHierarchy
open B22Continuation.MPSEndpointInterlacing B22Continuation.MPSOriginalQuantitativeConvergence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def endpointSequence (h : Matrix (Word σ 2) (Word σ 2) ℂ) (m : ℕ) : ℝ :=
  if hm : 4≤m then endpointOptimum h m hm else 0

def mpsSequence (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (m : ℕ) : ℝ :=
  if hm : 4≤m then mpsConservativeOptimum A h m hm else 0

theorem original_hierarchy_transfer
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ Delta C_h : ℝ,0<Delta ∧ 0<C_h ∧
      Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      Tendsto (endpointSequence h) atTop (𝓝 Delta) ∧
      Tendsto (mpsSequence A h) atTop (𝓝 Delta) ∧
      Tendsto (periodicGap h) atTop (𝓝 Delta) ∧
      Filter.liminf (fun N => (periodicGap h N : EReal)) atTop=(Delta : EReal) ∧
      ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∃ hm : 4≤m,
        conservativeOptimum h m hm=mpsConservativeOptimum A h m hm ∧
        conservativeOptimum h m hm≤endpointOptimum h m hm ∧
        endpointOptimum h m hm≤conservativeOptimum h (m+1) (by omega) ∧
        0≤Delta-endpointOptimum h m hm ∧
        Delta-endpointOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) ∧
        0≤Delta-mpsConservativeOptimum A h m hm ∧
        Delta-mpsConservativeOptimum A h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨Delta,C_h,hD,hC,hd,hg,he,m0,hm0,hrate⟩ := original_quantitative_convergence hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  have hlevel := original_all_levels_equivalence A rho hrho ht hu hf h hh hup hff s hs hinj
  have hbound (m : ℕ) (hm : 4≤m) : conservativeOptimum h m hm≤Delta := by
    apply ge_of_tendsto hg
    exact eventually_atTop.mpr ⟨2*m,fun N hN => conservative_optimum_gap_bound h hh hne m hm N hN⟩
  have hmps : Tendsto (mpsSequence A h) atTop (𝓝 Delta) := by
    apply hd.congr'
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
    rw [conservative_sequence_eq h m hm]
    simp only [mpsSequence,dif_pos hm]
    exact (hlevel m hm).2
  have hend : Tendsto (endpointSequence h) atTop (𝓝 Delta) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
      rw [conservative_sequence_eq h m hm]
      simp only [endpointSequence,dif_pos hm]
      exact (original_endpoint_interlacing h hh hne hup m hm).1
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
      simp only [endpointSequence,dif_pos hm]
      exact ((original_endpoint_interlacing h hh hne hup m hm).2).trans (hbound (m+1) (by omega))
  refine ⟨Delta,C_h,hD,hC,hd,hend,hmps,hg,he,m0,hm0,?_⟩
  intro m hm
  obtain ⟨hm4,hlo,hhi⟩ := hrate m hm
  obtain ⟨hle,hle'⟩ := original_endpoint_interlacing h hh hne hup m hm4
  have hmeq := (hlevel m hm4).2
  refine ⟨hm4,hmeq,hle,hle',sub_nonneg.mpr (hle'.trans (hbound (m+1) (by omega))),
    le_trans (by linarith only [hle]) hhi,?_,?_⟩
  · rwa [← hmeq]
  · rwa [← hmeq]

#print axioms original_hierarchy_transfer
end B22Continuation.MPSHierarchyConvergenceTransfer
