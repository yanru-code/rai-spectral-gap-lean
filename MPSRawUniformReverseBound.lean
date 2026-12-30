import MPSBufferFilterPhysicalGluing
import MPSModelBufferMoments

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 220000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawUniformReverseBound
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSModelUniformRcalCap B22Continuation.MPSBufferFilterPhysicalGluing
open B22Continuation.MPSModelBufferMoments B22Continuation.MPSGeneralBufferEffectiveMoments
open B22Continuation.MPSActualProjectionCapDerived B22Continuation.MPSProjectionHilbertSchmidt
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSBetaOptimization B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSOpenAtLength
open B22Continuation.MPSBufferGroundSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Actual raw-SDP reverse approximation from the ORIGINAL manuscript
hypotheses. Fixed buffer/penalty constants are selected before p,N,zeta.
No reverse bound, uniform physical OBC gap, or Rcal cap is an assumption. -/
theorem original_uniform_reverse_bound
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)
    (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    ∃ Bcap : ℝ,0<Bcap ∧ ∃ a0 : ℕ,∀ a : ℕ,a0≤a →
      ∃ T : ℝ,0<T ∧ ∀ pen : ℝ,16*Bcap^2≤pen → 72≤pen →
      ∃ n0 : ℕ,∀ (p : ℕ) (hn3 : 3≤s+(a+p)),n0≤s+(a+p) → ∀ N : ℕ,s+(a+p)+1≤N →
      ∀ zeta : ℝ,0<zeta → zeta≤1 →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        (conservativeOptimum h (s+(a+p)+1) (by omega)+zeta+
          4/((s+(a+p) : ℕ) : ℝ)+pen*T/((s+(a+p) : ℕ) : ℝ)+4*Bcap*(6+Bcap)^2/pen) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨B,hB,hcap⟩ := model_Rcal_fixed_cap A rho hrpd ht hu hf (s-1) (by omega) hspan h hh hne hff'
  obtain ⟨J,hglue⟩ := model_actual_buffer_gluing A rho hrpd ht hu hf (s-1) (by omega) hspan h hh hff' t ht0 ht1
  refine ⟨B,hB,J,?_⟩
  intro a ha
  obtain ⟨r0,T,hT,hnear⟩ := model_near_optimal_buffer_moments hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl a
  refine ⟨T,hT,?_⟩
  intro pen hpen16 hpen72
  have hpen : 0≤pen := by linarith
  obtain ⟨m,hm⟩ := hcap pen T
  refine ⟨max (max 3 r0) (max m (2*(s+a)+1)),?_⟩
  intro p hn3 hp N hN zeta hzeta hzeta1
  let n := s+(a+p)
  have hn : 3≤n := by dsimp [n];omega
  have hfit : r0≤n := by dsimp [n];omega
  have hncap : m≤n := by dsimp [n];omega
  have hsep : 2*(s+a)+2≤n+1 := by dsimp [n];omega
  obtain ⟨C,hC,hobj,hE,hM,hW⟩ := hnear n hn hfit hsep zeta hzeta
  let b0 := (C*cutoffJ h (n+1) (by omega)).trace.re
  let Rcal := b0+4/(n : ℝ)+pen*T/(n : ℝ)
  have hRcap : Rcal≤B := hm n hn hncap b0 zeta hzeta1 hobj.le
  obtain ⟨U,hU,hpos,hbudget⟩ := actual_positive_energy_component A h hh s a n hn (by omega)
    hsep C hC hE hM T pen hpen hW
  have hret := actual_retained_projection_original_thresholds A rho hrpd h hh hup hff'
    s a p (by omega) hsep U pen Rcal B hRcap hpen16 hpen72 hpos hbudget
  let F := bufferFilter A s a p
  have heq (O : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
      (F*(U*Uᴴ)*Fᴴ*O).trace.re=energy O (F*U) := by
    simp only [energy,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hg := hglue s a p (by omega) hsep N hN (U*Uᴴ)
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
  exact hg.trans ((mul_le_mul_of_nonneg_left hret.2.2 hq).trans (mul_le_mul_of_nonneg_left hrle hq))

#print axioms original_uniform_reverse_bound
end B22Continuation.MPSRawUniformReverseBound
