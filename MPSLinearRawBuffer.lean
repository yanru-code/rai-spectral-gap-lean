import MPSActualBoundaryDefectControl
import MPSNestedPenaltyTrace

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 50000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSLinearRawBuffer
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSActualBoundaryDefectControl B22Continuation.MPSNestedPenaltyTrace
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSRawFixedCertificate
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawNearOptimalFace
open B22Continuation.MPSGroundProjection B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSLocalParent B22Continuation.MPSActualPenaltyDomination
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.PSDTraceSupport
open B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPhysicalGNSPreparation
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem block_real_smul {u N : ℕ} (x : ℝ) (B : Matrix (Word σ u) (Word σ u) ℂ)
    (hu : u≤N) (i : Fin (N-u+1)) :
    blockWindow (x • B) N hu i=x • blockWindow B N hu i := by
  have h1 : x • B=(x : ℂ) • B := by ext v w;exact Complex.real_smul
  have h2 : x • blockWindow B N hu i=(x : ℂ) • blockWindow B N hu i := by ext v w;exact Complex.real_smul
  rw [h1,h2]
  simp only [blockWindow,← placementHom_apply,← castHom_apply,map_smul]

theorem block_sub {u N : ℕ} (B C : Matrix (Word σ u) (Word σ u) ℂ)
    (hu : u≤N) (i : Fin (N-u+1)) :
    blockWindow (B-C) N hu i=blockWindow B N hu i-blockWindow C N hu i := by
  simp only [blockWindow,← placementHom_apply,← castHom_apply,map_sub]

/-- A LINEAR long-buffer defect estimate for every full raw dual matrix.
Only one fixed short-buffer canonical gap is used. No uniform canonical
OBC gap is an input or an asserted conclusion of this theorem. -/
theorem linear_defect_from_fixed_certificate (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop)
    (r : ℕ) (hR : s≤r+1) (kappa : ℝ) (hkappa : 0<kappa)
    (Y : Matrix (Word σ r) (Word σ r) ℂ)
    (hcert : (manuscriptSlack A s r hR h (by omega) kappa Y).PosSemidef) :
    ∃ K : ℝ,0<K ∧ ∃ R0 n0 : ℕ,∀ (R : ℕ),R0≤R → ∀ (n : ℕ) (hn : 3≤n),n0≤n →
      ∀ hfit : R≤n+1,∀ C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ,
      C ∈ fullRawFeasible h n hn →
      (C*blockWindow (excitedProjection A R) (n+1) hfit 0).trace.re≤K*(R : ℝ) := by
  obtain ⟨c,hcpos,a,hbound⟩ := model_boundary_operator_control hc A rho hrho ht hu hf s hs hspan h hh hup hff hunique hl
  obtain ⟨gamma,hgamma,hfixed⟩ := fixed_buffer_penalty_bound A s hs hspan a r hR h (by omega) kappa hkappa Y hcert
  let T : ℝ := 2*((a+1 : ℕ)*((r : ℝ)/(kappa*(r+1-s+1 : ℕ)))/gamma)+2
  have hT : 0<T := by dsimp [T];positivity
  let K := (2+(c+4)*T)/c
  refine ⟨K,by dsimp [K];positivity,2*(s+a)+s+2,max 3 r,?_⟩
  intro R hRbig n hn hn0 hfit C hC
  obtain ⟨p,rfl⟩ : ∃ p : ℕ,R=s+(a+p)+1 := ⟨R-1-s-a,by omega⟩
  let R := s+(a+p)+1
  have hsep : 2*(s+a)+2≤R := by dsimp [R];omega
  have hcore : s-1≤p+1-(s+a) := by dsimp [R] at hsep;omega
  have hb := hbound p hsep hcore
  have hd := (actual_penalty_domination A h hh s a p (by omega) hsep).1
  have hlocal : ((2 : ℝ) • openAt h R (by dsimp [R];omega)+
      (c+4) • rawBufferPenalty A (s+a) h R (by omega) hsep-c • excitedProjection A R).PosSemidef := by
    convert hb.add (hd.smul (by positivity : 0≤c+4)) using 1
    simp only [smul_sub]
    abel
  have hplace := castMat_psd (show R+(n+1-R)=n+1 by omega) (window_psd hlocal (n+1-R) 0)
  have hp := trace_pairing_re_nonneg hC.1 hplace
  change 0≤(C*blockWindow ((2 : ℝ) • openAt h R (by dsimp [R];omega)+
    (c+4) • rawBufferPenalty A (s+a) h R (by omega) hsep-c • excitedProjection A R) (n+1) hfit 0).trace.re at hp
  simp only [block_sub,block_add,block_real_smul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Complex.sub_re,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp
  have hE : (C*blockWindow (openAt h R (by dsimp [R];omega)) (n+1) hfit 0).trace.re=(R : ℝ)-1 := by
    have he := block_trace_openAt h R (by dsimp [R];omega) n hfit C hC.2.2
    have hnorm : (C*blockWindow h (n+1) (by omega) 0).trace=1 := hC.2.1
    rw [hnorm,mul_one,show R-2+1=R-1 by dsimp [R];omega] at he
    have her := congrArg Complex.re he
    simpa only [Complex.natCast_re,Nat.cast_sub (by dsimp [R];omega : 1≤R),Nat.cast_one,
      Complex.sub_re,Complex.one_re] using her
  have hW := prefix_penalty_trace A h (s+a) R n (by omega) hsep hn hfit C hC
  have hf := hfixed n hn (by omega) (by omega) C hC
  change (C*rawBufferPenalty A (s+a) h (n+1) (by omega) (by omega)).trace.re≤T at hf
  rw [hE,hW] at hp
  have hwt := mul_le_mul_of_nonneg_left hf (by positivity : 0≤c+4)
  have hR1 : (1 : ℝ)≤(R : ℝ) := by exact_mod_cast (show 1≤R by dsimp [R];omega)
  have hnon := mul_nonneg (show 0≤(c+4)*T by positivity) (sub_nonneg.mpr hR1)
  have hK : c*(K*(R : ℝ))=(2+(c+4)*T)*(R : ℝ) := by
    dsimp [K]
    field_simp
  by_contra hbad
  have hprod := mul_pos hcpos (sub_pos.mpr (lt_of_not_ge hbad))
  nlinarith only [hp,hwt,hnon,hK,hprod]

#print axioms block_real_smul
#print axioms block_sub
#print axioms linear_defect_from_fixed_certificate
end B22Continuation.MPSLinearRawBuffer
