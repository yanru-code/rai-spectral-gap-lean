import MPSActualGNSEnergyBounds

noncomputable section
open Matrix Filter SemidefiniteProgram
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSFixedBufferPositiveWeight
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSActualGNSEnergyBounds B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSRawWitnessTauBounds
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength

def cStar (gamma e eps : ℝ) := gamma*(1-e)^2*(1-eps)/2

theorem scalar_positive_weight (gamma e eps E mass w : ℝ)
    (hg : 0<gamma) (he : e<1) (h0 : 0≤eps) (h1 : eps<1)
    (hL : gamma*(1-eps^2)*mass≤E) (hU : E≤2*w/(1-e)^2)
    (hT : (1-w)/(1+eps)≤mass) :
    0<cStar gamma e eps ∧ cStar gamma e eps/(1+cStar gamma e eps)≤w := by
  have hd : 0<(1-e)^2 := sq_pos_of_pos (by linarith)
  have hc : 0<cStar gamma e eps := by
    unfold cStar
    exact div_pos (mul_pos (mul_pos hg hd) (sub_pos.mpr h1)) (by norm_num)
  refine ⟨hc,?_⟩
  have hsq : eps^2≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (add_nonneg h0 (by norm_num : (0:ℝ)≤1))]
  have hcoef : 0≤gamma*(1-eps^2) := mul_nonneg hg.le (sub_nonneg.mpr hsq)
  have ht := mul_le_mul_of_nonneg_left hT hcoef
  have hcancel : gamma*(1-eps^2)*((1-w)/(1+eps))=gamma*(1-eps)*(1-w) := by
    field_simp [ne_of_gt (by linarith : 0<1+eps)]
    ring
  rw [hcancel] at ht
  have hp := (le_div_iff₀ hd).mp ((ht.trans hL).trans hU)
  have hw : cStar gamma e eps*(1-w)≤w := by unfold cStar; nlinarith [hp]
  apply (div_le_iff₀ (by linarith : 0<1+cStar gamma e eps)).mpr
  nlinarith [hw]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- One buffer ell=s+a simultaneously controls BOTH model-derived error
sequences. All constants are fixed before p, core length and witness C. -/
theorem model_fixed_buffer_positive_weight (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ a : ℕ,∃ gamma e eps : ℝ,0<gamma ∧ 0≤e ∧ e<1 ∧ 0≤eps ∧ eps<1 ∧
      0<cStar gamma e eps ∧
      ∀ (p : ℕ) (hsep : 2*(s+a)+2≤s+(a+p)+1) (hcore : s-1≤p+1-(s+a))
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
        openAt h (s+(a+p)+1) (by omega)*C=0 →
        cStar gamma e eps/(1+cStar gamma e eps)≤rawW A s a p C := by
  obtain ⟨gamma,hgamma,etaL,hLt,hLp,hLb⟩ :=
    model_raw_GNS_energy_lower hc A rho hrho ht hu hf h hh hff s hs hspan hunique hl
  obtain ⟨etaU,hUt,hUp,hUb⟩ :=
    model_raw_GNS_energy_upper A rho hrho ht hu hf s hs hspan h hh hup hff
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((tendsto_order.mp hLt).2 (1/4) (by norm_num : (0:ℝ)<1/4))
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((tendsto_order.mp hUt).2 (1/4) (by norm_num : (0:ℝ)<1/4))
  let a := L+U+1
  let e := etaU (s+a-1)
  let eps := 2*etaL (s+a)+(etaL (s+a))^2
  have hLq : etaL (s+a)<1/4 := hL _ (by dsimp [a]; omega)
  have hUq : e<1/4 := hU _ (by dsimp [a]; omega)
  have he0 : 0≤e := hUp _
  have he1 : e<1 := by linarith
  have hL0 := hLp (s+a)
  have hep0 : 0≤eps := by dsimp [eps]; positivity
  have hep1 : eps<1 := by
    have hL0 := hLp (s+a)
    have hsquare : (etaL (s+a))^2≤(1/4:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hLq.le) (add_nonneg hL0 (by norm_num : (0:ℝ)≤1/4))]
    dsimp [eps]
    nlinarith
  have hcstar : 0<cStar gamma e eps := by
    unfold cStar
    exact div_pos (mul_pos (mul_pos hgamma (sq_pos_of_pos (sub_pos.mpr he1))) (sub_pos.mpr hep1)) (by norm_num)
  refine ⟨a,gamma,e,eps,hgamma,he0,he1,hep0,hep1,hcstar,?_⟩
  intro p hsep hcore C hC hz
  have hdis : 2*(s+a)≤s+(a+p)+1 := by omega
  have hb := hLb a p hdis hcore C hC (by linarith)
  have hupper := hUb a p hsep hcore C hC hz he1
  have htrace := hb.1.2
  exact (scalar_positive_weight gamma e eps
    (rawGNSEnergy (canonicalState A rho hrho.posSemidef ht hf hu) A rho h s a p hdis C)
    (rawTau A rho s a p hdis C).trace.re (rawW A s a p C)
    hgamma he1 hep0 hep1 hb.2 hupper htrace).2

#print axioms scalar_positive_weight
#print axioms model_fixed_buffer_positive_weight
end B22Continuation.MPSFixedBufferPositiveWeight
