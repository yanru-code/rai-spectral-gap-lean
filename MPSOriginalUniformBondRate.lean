import MPSUniformRateScalar
import MPSGeometricReverseBudget
import MPSPenaltyScaleAdmissibility
import MPSOriginalOrdinaryLimits

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOriginalUniformBondRate
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSGeometricReverseBudget B22Continuation.MPSLogarithmicBufferScales
open B22Continuation.MPSPenaltyScaleAdmissibility B22Continuation.MPSReverseErrorScales
open B22Continuation.MPSUniformRateScalar
open B22Continuation.MPSOriginalOrdinaryLimits B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSRawAdditiveReverse
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Uniform finite-periodic quantitative upper bound in bond index n,
with the literal original SDP block length n+1. All constants precede n. -/
theorem original_uniform_bond_rate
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
      ∀ᶠ n : ℕ in atTop,∃ hn : 3≤n,∀ (N : ℕ) (hN : n+1≤N),
        periodicGap h N-conservativeOptimum h (n+1) (by omega)≤C_h*Real.sqrt (Real.log (n : ℝ)/(n : ℝ)) := by
  obtain ⟨Delta,hD,hd,hg,he,hbound⟩ := original_ordinary_limits hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨B,hB,T,hT,n0,q,Cmix,hq,hq1,hCm,a0,hrev⟩ := original_geometric_reverse_budget hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  let Cm := max Cmix 1
  have hCm1 : 1≤Cm := le_max_right _ _
  obtain ⟨K,hK,hsc⟩ := integer_log_scales q Cm hq hq1 hCm1 (s-1) s a0 (by omega)
  let aa : ℕ → ℕ := bufferA q Cm (s-1) a0
  let ell : ℕ → ℕ := fun n => s+aa n
  have hdensity : Tendsto (fun n : ℕ => ((ell n : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    logarithmic_buffer_density_zero q Cm hq hq1 hCm1 (s-1) s a0 (by omega)
  let x : ℕ → ℝ := fun n => T*((ell n : ℕ) : ℝ)/(n : ℝ)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    simpa only [x,mul_div_assoc,mul_zero] using hdensity.const_mul T
  have hx : ∀ᶠ n : ℕ in atTop,0<x n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hell : 0<ell n := by dsimp [ell];omega
    dsimp [x]
    positivity
  let Ap : ℝ := 4*B*(6+B)^2
  have hAp : 0<Ap := by dsimp [Ap];positivity
  let L : ℝ := max (16*B^2) 72
  have hL : 0<L := lt_of_lt_of_le (by norm_num : (0 : ℝ)<72) (le_max_right _ _)
  have hpen := penalty_eventually_admissible Ap L hAp hL x hx hx0
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let Crate : ℝ := 52*Delta+135+54*Real.sqrt (Ap*T*K)
  have hCrate : 0<Crate := by dsimp [Crate];positivity
  refine ⟨Delta,Crate,hD,hCrate,hd,hg,he,?_⟩
  filter_upwards [hsc,hpen,hdensity.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1/4)),
    eventually_ge_atTop (max n0 4),hloglim.eventually_ge_atTop 1] with n hscale hp hsmall hn hlog
  have hn4 : 4≤n := le_trans (le_max_right _ _) hn
  have hnn0 : n0≤n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hellpos : 0<ell n := by dsimp [ell];omega
  have hsep : 2*ell n+2≤n+1 := by
    have hb := (div_lt_iff₀ hnpos).mp hsmall
    have hnr : (4 : ℝ)≤n := by exact_mod_cast hn4
    exact_mod_cast (show (2 : ℝ)*(ell n : ℝ)+2≤(n : ℝ)+1 by nlinarith)
  let a := aa n
  let p := n-(s+a)
  have hsepA : 2*(s+a)+2≤n+1 := hsep
  have hnEq : s+(a+p)=n := by dsimp only [p];omega
  have ha : a0≤a := hscale.1
  let t : ℝ := 1/(n : ℝ)
  have htpos : 0<t := by dsimp [t];positivity
  have htlt : t<1 := by
    dsimp [t]
    apply (div_lt_one hnpos).mpr
    exact_mod_cast (show 1<n by omega)
  have hgram : Cmix*q^((s+a-1)/(s-1))≤t :=
    (mul_le_mul_of_nonneg_right (le_max_left Cmix 1) (pow_nonneg hq.le _)).trans hscale.2.1
  let pen : ℝ := Real.sqrt (Ap/x n)
  have hp16 : 16*B^2≤pen := (le_max_left _ _).trans hp.1
  have hp72 : 72≤pen := (le_max_right _ _).trans hp.1
  have hbudget : pen*T*((s+a : ℕ) : ℝ)/((s+(a+p) : ℕ) : ℝ)≤1 := by
    rw [hnEq]
    simpa only [pen,x,ell,a,mul_div_assoc,mul_assoc] using hp.2.1
  have hsep' : 2*(s+a)+2≤s+(a+p)+1 := by rw [hnEq];exact hsep
  have hperiodic : ∀ (N : ℕ),n+1≤N →
      periodicGap h N≤reverseFactor t*(conservativeOptimum h (n+1) (by omega)+t+
        4/(n : ℝ)+pen*T*((ell n : ℕ) : ℝ)/(n : ℝ)+Ap/pen) := by
    intro N hN
    have hb := hrev t htpos htlt a ha hgram pen hp16 hp72 p (by omega) (by omega)
      hsep' hbudget N (by omega) t htpos htlt.le
    simpa only [hnEq,reverseFactor,Ap,ell,a] using hb
  have hbalance : Ap/pen+pen*T*((ell n : ℕ) : ℝ)/(n : ℝ)=
      2*Real.sqrt (Ap*T*((ell n : ℕ) : ℝ)/(n : ℝ)) := by
    simpa only [pen,x,mul_div_assoc,mul_assoc] using hp.2.2
  refine ⟨by omega,?_⟩
  intro N hN
  have hrevfinal : periodicGap h N≤reverseFactor (1/(n : ℝ))*(conservativeOptimum h (n+1) (by omega)+
      5/(n : ℝ)+2*Real.sqrt (Ap*T*((ell n : ℕ) : ℝ)/(n : ℝ))) := by
    convert hperiodic N hN using 1
    dsimp only [t]
    congr 1
    have hfive : (1 : ℝ)/(n : ℝ)+4/(n : ℝ)=5/(n : ℝ) := by ring
    linarith only [hbalance,hfive]
  exact scalar_uniform_reverse_rate Delta (periodicGap h N) (conservativeOptimum h (n+1) (by omega)) Ap T K
    (ell n : ℝ) (n : ℝ) hD hAp.le hT.le hK.le (Nat.cast_nonneg _) (by exact_mod_cast (show 2≤n by omega))
    hlog hscale.2.2 (hbound (n+1) (by omega)) hrevfinal

#print axioms original_uniform_bond_rate
end B22Continuation.MPSOriginalUniformBondRate
