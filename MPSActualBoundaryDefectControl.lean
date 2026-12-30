import MPSBoundaryDefectTrace
import MPSBufferedCoercivity

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 240000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualBoundaryDefectControl
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSBoundaryDefectTrace B22Continuation.MPSBufferedCoercivity
open B22Continuation.MPSProjectedFirstMomentUpper B22Continuation.MPSGroundProjection
open B22Continuation.MPSBufferFilterPhysicalGluing B22Continuation.MPSPhysicalFilteredPullback
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSPaddingTransport B22Continuation.MPSRawWitnessWhitening
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSOpenAtLength
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.PSDTraceSupport
open B22Continuation.MPSPhysicalBufferAnnihilation
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem model_boundary_trace_control (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ c : ℝ,0<c ∧ ∃ a : ℕ,∀ (p : ℕ) (hsep : 2*(s+a)+2≤s+(a+p)+1)
      (hcore : s-1≤p+1-(s+a)),∀ C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ,
      C.PosSemidef →
      c*(C*excitedProjection A (s+(a+p)+1)).trace.re≤
        2*(C*openAt h (s+(a+p)+1) (by omega)).trace.re+
        (c+4)*(C*(1-bufferFilter A s a p)).trace.re := by
  obtain ⟨c,hcpos,J,hJ⟩ := model_buffered_coercivity hc A rho hrho ht hu hf (s-1) (by omega) hspan h hh hff hunique hl
  have hJell : ∀ (ell : ℕ) (hell : J+1≤ell) (k : ℕ),s-1≤k →
      ∀ C : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ,C.PosSemidef →
      filtered A ell k C*groundProjection A (ell+(k+ell))=0 →
      c*(filtered A ell k C).trace.re≤(filtered A ell k C*openAt h (ell+(k+ell)) (by omega)).trace.re := by
    intro ell hell
    cases ell with
    | zero => omega
    | succ j => exact hJ j (by omega)
  refine ⟨c,hcpos,J+2,?_⟩
  intro p hsep hcore C hC
  let a := J+2
  let N := s+(a+p)+1
  let ell := s+a
  let k := p+1-ell
  let e : ell+(k+ell)=N := by dsimp [ell,k,N];omega
  let P := groundProjection A N
  let F := bufferFilter A s a p
  let D := excitedProjection A N*C*excitedProjection A N
  let sigma := F*D*Fᴴ
  let C0 := castMat e.symm D
  let sigma0 := filtered A ell k C0
  have hD : D.PosSemidef := by
    have hp := hC.mul_mul_conjTranspose_same (excitedProjection A N)
    simpa only [(excitedProjection_hermitian A N).eq] using hp
  have hF := actual_bufferFilter_projection A s a p (by dsimp [a] at *;omega)
  have hFP : F*P=P := (bufferFilter_preserves_ground A s hs hspan a p).1
  have hDP : D*P=0 := by
    dsimp [D,P]
    rw [Matrix.mul_assoc,excited_ground_zero,Matrix.mul_zero]
  have hsigzero : sigma*P=0 := by
    calc
      sigma*P=F*(D*(Fᴴ*P)) := by simp only [sigma,Matrix.mul_assoc]
      _ = F*(D*P) := by rw [hF.1.eq,hFP]
      _ = 0 := by rw [hDP,Matrix.mul_zero]
  have hk : k+(s+a)=p+1 := by dsimp [k,ell];omega
  have hsigma0 : sigma0.PosSemidef := (castMat_psd e.symm hD).mul_mul_conjTranspose_same _
  have hP0 : (groundProjection A (ell+(k+ell))).PosSemidef :=
    hermitian_idempotent_psd (groundProjection_hermitian A _) (groundProjection_idempotent A _)
  have hzero0 : sigma0*groundProjection A (ell+(k+ell))=0 := by
    have he := filter_moment_transport A s a p k hk D P
    change (sigma0*castMat e.symm P).trace=(sigma*P).trace at he
    have hpcast : castMat e.symm P=groundProjection A (ell+(k+ell)) := castMat_ground A e.symm
    rw [hpcast] at he
    rw [hsigzero,Matrix.trace_zero] at he
    exact (trace_pairing_zero_products hsigma0 hP0 he).2
  have hlow := hJell ell (by dsimp [ell,a];omega) k hcore C0 (castMat_psd e.symm hD) hzero0
  have htr : sigma0.trace=sigma.trace := by
    have he := filter_moment_transport A s a p k hk D 1
    simpa only [castMat_one,Matrix.mul_one] using he
  let H := openAt h N (by dsimp [N];omega)
  have hH : castMat e.symm H=openAt h (ell+(k+ell)) (by dsimp [ell,k,N];omega) := by
    have ht : ∀ (v w : ℕ) (he : v=w) (hv : 2≤v) (hw : 2≤w),
        castMat he (openAt h v hv)=openAt h w hw := by
      intro v w he
      cases he
      intros
      rfl
    exact ht _ _ e.symm (by dsimp [N];omega) (by dsimp [ell,k,N];omega)
  have henergy : (sigma0*openAt h (ell+(k+ell)) (by dsimp [ell,k,N];omega)).trace=(sigma*H).trace := by
    rw [← hH]
    exact filter_moment_transport A s a p k hk D H
  rw [htr,henergy] at hlow
  have hupper := actual_projected_first_upper A rho hrho h hh hup hff s a p (by omega) hsep D hD
  have hHP : H*P=0 := by
    dsimp [H,P]
    rw [openAt_window_sum,Matrix.sum_mul]
    exact Finset.sum_eq_zero (fun i _ => physical_local_ground_zero A rho hrho h hh hff N (by dsimp [N];omega) i)
  exact defect_trace_from_projection P F H C c (groundProjection_hermitian A N)
    (groundProjection_idempotent A N) hF.1 hF.2 hFP (openAt_psd h hh N (by dsimp [N];omega)).isHermitian
    hHP hlow hupper

theorem model_boundary_operator_control (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ c : ℝ,0<c ∧ ∃ a : ℕ,∀ (p : ℕ) (hsep : 2*(s+a)+2≤s+(a+p)+1)
      (hcore : s-1≤p+1-(s+a)),
      ((2 : ℝ) • openAt h (s+(a+p)+1) (by omega)+(c+4) • (1-bufferFilter A s a p)-
        c • excitedProjection A (s+(a+p)+1)).PosSemidef := by
  obtain ⟨c,hcpos,a,hbound⟩ := model_boundary_trace_control hc A rho hrho ht hu hf s hs hspan h hh hup hff hunique hl
  refine ⟨c,hcpos,a,?_⟩
  intro p hsep hcore
  let N := s+(a+p)+1
  let F := bufferFilter A s a p
  let M := (2 : ℝ) • openAt h N (by dsimp [N];omega)+(c+4) • (1-F)-c • excitedProjection A N
  have hF := (actual_bufferFilter_projection A s a p (by omega)).1
  have hM : M.IsHermitian :=
    (((openAt_psd h hh N (by dsimp [N];omega)).isHermitian.smul (IsSelfAdjoint.all (2 : ℝ))).add
      ((Matrix.isHermitian_one.sub hF).smul (IsSelfAdjoint.all (c+4)))).sub
        ((excitedProjection_hermitian A N).smul (IsSelfAdjoint.all c))
  apply Matrix.PosSemidef.of_forall_trace_mul_nonneg hM
  intro C hC
  have hb := hbound p hsep hcore C hC
  have hre : 0≤(M*C).trace.re := by
    rw [Matrix.trace_mul_comm]
    dsimp only [M]
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,
      Complex.sub_re,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at hb
    exact sub_nonneg.mpr hb
  have hself : IsSelfAdjoint ((M*C).trace) := by
    rw [isSelfAdjoint_iff,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hM.eq,hC.isHermitian.eq,Matrix.trace_mul_comm]
  exact (Complex.re_nonneg_iff_nonneg hself).mp hre

#print axioms model_boundary_trace_control
#print axioms model_boundary_operator_control
end B22Continuation.MPSActualBoundaryDefectControl
