import MPSOriginalBondRate

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOriginalQuantitativeConvergence
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSOriginalBondRate B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSRawAdditiveReverse
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem successor_log_rate (n : ℕ) (hn : 1≤n) :
    Real.sqrt (Real.log (n : ℝ)/(n : ℝ))≤
      Real.sqrt 2*Real.sqrt (Real.log ((n+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) := by
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1 : ℝ)≤n := by exact_mod_cast hn
  have hs0 : (0 : ℝ)<((n+1 : ℕ) : ℝ) := by positivity
  have hle : (n : ℝ)≤((n+1 : ℕ) : ℝ) := by push_cast;linarith
  have hlog := Real.log_le_log hn0 hle
  have hlog0 : 0≤Real.log ((n+1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast;linarith)
  have hx := mul_le_mul_of_nonneg_right hlog hs0.le
  have hy := mul_le_mul_of_nonneg_left
    (show ((n+1 : ℕ) : ℝ)≤2*(n : ℝ) by push_cast;linarith) hlog0
  have hratio : Real.log (n : ℝ)/(n : ℝ)≤
      2*(Real.log ((n+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn0 hs0).mpr
    nlinarith only [hx,hy]
  have hsqrt := Real.sqrt_le_sqrt hratio
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ)≤2)] at hsqrt

/-- The literal original conservative optimum, ordinary periodic limit
and finite EReal liminf, with an all-large-block explicit inequality. -/
theorem original_quantitative_convergence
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
      Tendsto (periodicGap h) atTop (𝓝 Delta) ∧
      Filter.liminf (fun N => (periodicGap h N : EReal)) atTop=(Delta : EReal) ∧
      ∃ m0 : ℕ,4≤m0 ∧ ∀ (m : ℕ),m0≤m → ∃ hm : 4≤m,
        0≤Delta-conservativeOptimum h m hm ∧
        Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨Delta,C,hD,hC,hd,hg,he,hrate⟩ := original_bond_rate hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hrate
  refine ⟨Delta,C*Real.sqrt 2,hD,mul_pos hC (Real.sqrt_pos.mpr (by norm_num)),hd,hg,he,
    max (n0+1) 4,le_max_right _ _,?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨hn,hlo,hhi⟩ := hn0 n (by omega)
    refine ⟨by omega,hlo,?_⟩
    have hsqrt := mul_le_mul_of_nonneg_left (successor_log_rate n (by omega)) hC.le
    have hb := hhi.trans hsqrt
    simpa only [mul_assoc] using hb

#print axioms successor_log_rate
#print axioms original_quantitative_convergence
end B22Continuation.MPSOriginalQuantitativeConvergence
