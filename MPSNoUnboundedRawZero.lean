import MPSFixedBufferPositiveWeight
import MPSBufferWeightLimit

noncomputable section
open Matrix Filter SemidefiniteProgram
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSNoUnboundedRawZero
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSFixedBufferPositiveWeight B22Continuation.MPSBufferWeightLimit
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSRawWitnessWhitening B22Continuation.MPSRawWitnessTauBounds
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Excludes every unbounded zero-obstruction sequence. The conclusion is
eventual absence, not merely absence along one chosen subsequence. -/
theorem model_eventual_no_raw_zero (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ a P : ℕ,∀ p : ℕ,P≤p →
      ¬ RawZero A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
        (actualH h hh (s+(a+p)) (by omega)) := by
  classical
  obtain ⟨a,gamma,e,eps,hgamma,he0,he1,hep0,hep1,hcs,hbound⟩ :=
    model_fixed_buffer_positive_weight hc A rho hrho ht hu hf h hh hup hff s hs hspan hunique hl
  refine ⟨a,?_⟩
  by_contra hbad
  have hbad' : ∀ P : ℕ,∃ p : ℕ,P≤p ∧
      RawZero A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
        (actualH h hh (s+(a+p)) (by omega)) := by
    intro P
    by_contra hnone
    apply hbad
    refine ⟨P,?_⟩
    intro p hp hz
    exact hnone ⟨p,hp,hz⟩
  let K := 2*(s+a)+s+2
  have hb : ∀ j : ℕ,∃ p : ℕ,j+K≤p ∧
      RawZero A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
        (actualH h hh (s+(a+p)) (by omega)) := fun j => hbad' (j+K)
  choose p hp hz using hb
  have hsep : ∀ j,2*(s+a)+2≤s+(a+p j)+1 := by intro j; have:=hp j; dsimp [K] at this; omega
  have hcore : ∀ j,s-1≤p j+1-(s+a) := by intro j; have:=hp j; dsimp [K] at this; omega
  have hdis : ∀ j,2*(s+a)≤s+(a+p j)+1 := by intro j; have:=hsep j; omega
  have hwit : ∀ j,∃ C : Matrix (Word σ (s+(a+p j)+1)) (Word σ (s+(a+p j)+1)) ℂ,
      C ∈ rawFeasible A (s+(a+p j)) (actualG A s (s+(a+p j)) (by omega)) ∧
      openAt h (s+(a+p j)+1) (by omega)*C=0 := by
    intro j
    obtain ⟨C,hC,hHC⟩ := hz j
    exact ⟨C,hC,hHC⟩
  choose C hC hHC using hwit
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono
    (fun j => by change j≤p j; have:=hp j; omega)
    (tendsto_id : Tendsto (fun j : ℕ => j) atTop atTop)
  have hwt := actual_two_buffer_weight_tendsto_zero hc
    (canonicalState A rho hrho.posSemidef ht hf hu) h hh hunique A rho hrho.posSemidef ht hf hu hff
    s hs hspan a p hpt C hC hHC
  let c := cStar gamma e eps/(1+cStar gamma e eps)
  have hcp : 0<c := div_pos hcs (by linarith)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_order.mp hwt).2 c hcp)
  have hlow := hbound (p J) (hsep J) (hcore J) (C J) (hC J) (hHC J)
  have hhigh := hJ J le_rfl
  change rawW A s a (p J) (C J)<c at hhigh
  exact (not_lt_of_ge hlow) hhigh

#print axioms model_eventual_no_raw_zero
end B22Continuation.MPSNoUnboundedRawZero
