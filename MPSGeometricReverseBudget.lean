import MPSQuantifiedGramGluing
import MPSModelLinearBuffer
import MPSRawUniformReverseBound

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSGeometricReverseBudget
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSQuantifiedGramGluing
open B22Continuation.MPSModelLinearBuffer B22Continuation.MPSModelUniformRcalCap
open B22Continuation.MPSBufferFilterPhysicalGluing B22Continuation.MPSGeneralBufferEffectiveMoments
open B22Continuation.MPSActualProjectionCapDerived B22Continuation.MPSProjectionHilbertSchmidt
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- All constants precede t and the varying buffer. The explicit geometric
tail condition is derived from actual word injectivity and replaces an
uncontrolled t-dependent buffer threshold. -/
theorem original_geometric_reverse_budget
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ Bcap : ℝ,0<Bcap ∧ ∃ T_h : ℝ,0<T_h ∧ ∃ n0 : ℕ,
      ∃ q Cmix : ℝ,0<q ∧ q<1 ∧ 0<Cmix ∧ ∃ a0 : ℕ,
      ∀ t : ℝ,0<t → t<1 → ∀ a : ℕ,a0≤a →
      Cmix*q^((s+a-1)/(s-1))≤t →
      ∀ pen : ℝ,16*Bcap^2≤pen → 72≤pen →
      ∀ (p : ℕ) (hn3 : 3≤s+(a+p)),n0≤s+(a+p) →
      2*(s+a)+2≤s+(a+p)+1 → pen*T_h*((s+a : ℕ) : ℝ)/((s+(a+p) : ℕ) : ℝ)≤1 →
      ∀ N : ℕ,s+(a+p)+1≤N → ∀ zeta : ℝ,0<zeta → zeta≤1 →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        (conservativeOptimum h (s+(a+p)+1) (by omega)+zeta+
          4/((s+(a+p) : ℕ) : ℝ)+pen*T_h*((s+a : ℕ) : ℝ)/((s+(a+p) : ℕ) : ℝ)+
          4*Bcap*(6+Bcap)^2/pen) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨B0,hB0,hcap⟩ := model_conservative_uniform_cap A rho hrpd ht hu hf (s-1) (by omega) hspan h hh hne hff'
  obtain ⟨T_h,hT,L0,m0,hnear⟩ := original_nearoptimal_linear_buffer_moments hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨q,Cmix,hq,hq1,hmix,hglue⟩ := model_geometric_buffer_gluing A rho hrpd ht hu hf
    (s-1) (by omega) hspan h hh hff'
  let B := B0+6
  refine ⟨B,by dsimp [B];linarith,T_h,hT,max 3 m0,q,Cmix,hq,hq1,hmix,L0,?_⟩
  intro t ht0 ht1 a ha hgram pen hp16 hp72 p hn3 hn0 hsep hsmall N hN zeta hz hz1
  let n := s+(a+p)
  let T := T_h*((s+a : ℕ) : ℝ)
  have hn : 3≤n := hn3
  have hnearfit : m0≤n := le_trans (le_max_right _ _) hn0
  have hell : L0≤s+a := by omega
  obtain ⟨C,hC,hobj,hE,hM,hW⟩ := hnear a hell n hn hnearfit hsep zeta hz
  let b0 := (C*cutoffJ h (n+1) (by omega)).trace.re
  let Rcal := b0+4/(n : ℝ)+pen*T/(n : ℝ)
  have hnpos : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hfour : 4/(n : ℝ)≤4 := by
    apply (div_le_iff₀ hnpos).mpr
    have hn1 : (1 : ℝ)≤(n : ℝ) := by exact_mod_cast (show 1≤n by omega)
    linarith
  have hsmall' : pen*T/(n : ℝ)≤1 := by simpa only [T,n,mul_assoc] using hsmall
  have hRcap : Rcal≤B := by
    have hd := hcap (n+1) (by omega)
    dsimp only [Rcal,B,b0]
    linarith
  have hpen : 0≤pen := by linarith
  obtain ⟨U,hU,hpos,hbudget⟩ := actual_positive_energy_component A h hh s a n hn (by omega)
    hsep C hC hE hM T pen hpen hW
  have hret := actual_retained_projection_original_thresholds A rho hrpd h hh hup hff'
    s a p (by omega) hsep U pen Rcal B hRcap hp16 hp72 hpos hbudget
  let F := bufferFilter A s a p
  have heq (O : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
      (F*(U*Uᴴ)*Fᴴ*O).trace.re=energy O (F*U) := by
    simp only [energy,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hg := hglue t ht0 ht1 s a p (by omega) (by omega) hgram hsep N hN (U*Uᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose U) (by rw [heq];exact hret.2.1)
  rw [heq,heq] at hg
  change periodicGap h N≤_*(energy (openAt h (n+1) (by omega)*openAt h (n+1) (by omega)) (F*U)/
    energy (openAt h (n+1) (by omega)) (F*U)) at hg
  have hq : 0≤((1+t)/(1-t))*((1+t)/(1-t))^2 := by
    have hd : 0<1-t := by linarith
    positivity
  have hrle : Rcal+4*B*(6+B)^2/pen≤conservativeOptimum h (n+1) (by omega)+zeta+
      4/(n : ℝ)+pen*T/(n : ℝ)+4*B*(6+B)^2/pen := by
    dsimp only [Rcal,b0]
    linarith
  have hb := hg.trans ((mul_le_mul_of_nonneg_left hret.2.2 hq).trans (mul_le_mul_of_nonneg_left hrle hq))
  simpa only [T,n,mul_assoc] using hb

#print axioms original_geometric_reverse_budget
end B22Continuation.MPSGeometricReverseBudget
