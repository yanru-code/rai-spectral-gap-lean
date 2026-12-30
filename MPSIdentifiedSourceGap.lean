import MPSRepresentationMain

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 40000
namespace B22Continuation.MPSIdentifiedSourceGap
open B22Continuation.MPSWordNesting B22Continuation.MPSRepresentationMain
open B22Continuation.MPSMainBaselineClosure B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSRawAdditiveReverse B22Continuation.MPSPeriodicLiminfGap
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

/-- Identifies the output gap with the ORIGINAL ordinary periodic limit;
all constants remain independent of the hierarchy level. -/
theorem identified_periodic_limit_and_rate (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hm : FullConclusion A h)
    (Delta : ℝ) (hlim : Tendsto (periodicGap h) atTop (𝓝 Delta)) :
    Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      ∃ C_h : ℝ,0<C_h ∧ ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∀ hm : 4≤m,
        0≤Delta-conservativeOptimum h m hm ∧
          Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨s,hs,D,C,hM,m0,hm0,hq⟩ := hm
  rcases hM with ⟨hD,hC,hraw,hep,hmp,hmpe,hper,hrest⟩
  have he : D=Delta := tendsto_nhds_unique hper hlim
  subst D
  refine ⟨hraw,C,hC,m0,hm0,?_⟩
  intro m hml hm
  obtain ⟨hm',hrawrate,hremaining⟩ := hq m hml
  exact hrawrate

set_option pp.fullNames true in
#print axioms identified_periodic_limit_and_rate
end B22Continuation.MPSIdentifiedSourceGap
