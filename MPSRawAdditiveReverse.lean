import MPSReverseErrorScales

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 220000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawAdditiveReverse
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSModelUniformRcalCap B22Continuation.MPSRawUniformReverseBound
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSReverseErrorScales
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- A harmless total extension at the three unused levels. For every
original level m>=4 this is exactly the original conservative supremum. -/
def conservativeSequence (h : Matrix (Word σ 2) (Word σ 2) ℂ) (m : ℕ) : ℝ :=
  if hm : 4≤m then conservativeOptimum h m hm else 0

theorem conservative_sequence_eq (h : Matrix (Word σ 2) (Word σ 2) ℂ) (m : ℕ) (hm : 4≤m) :
    conservativeSequence h m=conservativeOptimum h m hm := by
  simp only [conservativeSequence,dif_pos hm]

theorem original_additive_reverse
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)
    (eps : ℝ) (heps : 0<eps) :
    ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∀ N : ℕ,m≤N →
      periodicGap h N≤conservativeSequence h m+eps := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨B0,hB0,hcap⟩ := model_conservative_uniform_cap A rho hrpd ht hu hf (s-1) (by omega) hspan h hh hne hff'
  obtain ⟨t,ht0,ht1,hF1,hsmall⟩ := choose_small_factor B0 eps hB0 heps
  obtain ⟨B,hB,a0,hrev⟩ := original_uniform_reverse_bound hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl t ht0 ht1
  obtain ⟨T,hT,hpen⟩ := hrev a0 le_rfl
  have hFp : 0<reverseFactor t := by linarith
  obtain ⟨pen,hp16,hp72,zeta,hz,hz1,merr,herr⟩ := choose_penalty_tail B T (reverseFactor t) eps hB hT hFp heps
  obtain ⟨mraw,hraw⟩ := hpen pen hp16 hp72
  let m0 := max 4 (max (s+a0+1) (max (mraw+1) (merr+1)))
  refine ⟨m0,le_max_left _ _,?_⟩
  intro m hm N hN
  have hm4 : 4≤m := le_trans (le_max_left _ _) hm
  let p := m-1-s-a0
  have hnm : s+(a0+p)+1=m := by dsimp [m0,p] at *;omega
  have hn3 : 3≤s+(a0+p) := by omega
  have hrawfit : mraw≤s+(a0+p) := by dsimp [m0] at hm;omega
  have herrfit : merr≤s+(a0+p) := by dsimp [m0] at hm;omega
  have hg := hraw p hn3 hrawfit N (by omega) zeta hz hz1
  have hseq : conservativeOptimum h (s+(a0+p)+1) (by omega)=conservativeSequence h m := by
    simp only [hnm,conservativeSequence,dif_pos hm4]
  rw [hseq] at hg
  change periodicGap h N≤reverseFactor t*(conservativeSequence h m+zeta+
    4/((s+(a0+p) : ℕ) : ℝ)+pen*T/((s+(a0+p) : ℕ) : ℝ)+4*B*(6+B)^2/pen) at hg
  have hdcap : conservativeSequence h m≤B0 := by rw [conservative_sequence_eq h m hm4];exact hcap m hm4
  have hdelta := mul_le_mul_of_nonneg_left hdcap (sub_nonneg.mpr hF1)
  have he := herr (s+(a0+p)) herrfit
  nlinarith only [hg,hdelta,hsmall,he]

#print axioms conservative_sequence_eq
#print axioms original_additive_reverse
end B22Continuation.MPSRawAdditiveReverse
