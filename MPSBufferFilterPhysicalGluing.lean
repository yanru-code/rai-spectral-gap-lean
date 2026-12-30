import MPSModelUniformRcalCap
import MPSActualProjectionCapDerived
import MPSCenteredMarginalChannels

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSBufferFilterPhysicalGluing
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSActualPeriodicGluing B22Continuation.MPSModelUniformRcalCap
open B22Continuation.MPSPhysicalFilteredPullback B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
open B22Continuation.MPSPaddingTransport B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSGroundProjection
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSRawWitnessWhitening
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSLocalParent B22Continuation.MPSDisjointPadding
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def endPads (A : σ → Matrix b b ℂ) (ell q : ℕ) :=
  rightPad (groundProjection A ell) q*leftPad (groundProjection A ell) q

theorem cast_end_pads (A : σ → Matrix b b ℂ) (ell q v : ℕ) (he : q=v) :
    castMat (congrArg (fun z => ell+z) he) (endPads A ell q)=endPads A ell v := by
  cases he
  rfl

theorem actual_filter_transport (A : σ → Matrix b b ℂ) (s a p k : ℕ)
    (hk : k+(s+a)=p+1) :
    castMat (show (s+a)+(k+(s+a))=s+(a+p)+1 by omega) (endFilter A (s+a) k)=
      bufferFilter A s a p := by
  have hL : 1-leftBufferQ A s a p=
      castMat (Nat.add_assoc s a (p+1)) (rightPad (groundProjection A (s+a)) (p+1)) := by
    rw [leftBufferQ,← castMat_one (Nat.add_assoc s a (p+1)),← castMat_sub,
      ← rightPad_one (s+a) (p+1),← rightPad_sub,excitedProjection,sub_sub_cancel]
  have hR : 1-rightBufferQ A s a p=
      castMat (Nat.add_assoc s a (p+1)) (leftPad (groundProjection A (s+a)) (p+1)) := by
    rw [rightBufferQ,← castMat_one (Nat.add_assoc s a (p+1)),← castMat_sub,
      ← leftPad_one (s+a) (p+1),← leftPad_sub,excitedProjection,sub_sub_cancel]
  rw [bufferFilter,hL,hR,← castMat_mul]
  change castMat _ (endPads A (s+a) (k+(s+a)))=castMat _ (endPads A (s+a) (p+1))
  rw [← cast_end_pads A (s+a) (k+(s+a)) (p+1) hk,castMat_trans]

theorem filter_moment_transport (A : σ → Matrix b b ℂ) (s a p k : ℕ)
    (hk : k+(s+a)=p+1) (C O : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) :
    let e : (s+a)+(k+(s+a))=s+(a+p)+1 := by omega
    (filtered A (s+a) k (castMat e.symm C)*castMat e.symm O).trace=
      (bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*O).trace := by
  let e : (s+a)+(k+(s+a))=s+(a+p)+1 := by omega
  have hf := actual_filter_transport A s a p k hk
  change (filtered A (s+a) k (castMat e.symm C)*castMat e.symm O).trace=_
  rw [← castMat_trace e,castMat_mul,filtered,castMat_mul,castMat_mul,castMat_star]
  rw [hf,castMat_trans,castMat_trans]
  rfl

/-- Literal original s/a/p bufferFilter, arbitrary PSD C and EVERY larger
periodic volume; no unproved identification of finite physical states. -/
theorem model_actual_buffer_gluing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    ∃ J : ℕ,∀ (s a p : ℕ) (hsa : J≤s+a)
      (hsep : 2*(s+a)+2≤s+(a+p)+1),∀ N : ℕ,s+(a+p)+1≤N →
      ∀ C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ,C.PosSemidef →
      0<(bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
        openAt h (s+(a+p)+1) (by omega)).trace.re →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        ((bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
          (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega))).trace.re/
          (bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
            openAt h (s+(a+p)+1) (by omega)).trace.re) := by
  obtain ⟨J,hJ⟩ := model_filtered_all_larger_volumes A rho hrho ht hu hf r hr hspan h hh hff t ht0 ht1
  have hJell : ∀ (ell : ℕ) (hell : J+1≤ell) (k N : ℕ),ell+(k+ell)≤N →
      ∀ C : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ,C.PosSemidef →
      0<(filtered A ell k C*openAt h (ell+(k+ell)) (by omega)).trace.re →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        ((filtered A ell k C*(openAt h (ell+(k+ell)) (by omega)*openAt h (ell+(k+ell)) (by omega))).trace.re/
          (filtered A ell k C*openAt h (ell+(k+ell)) (by omega)).trace.re) := by
    intro ell hell
    cases ell with
    | zero => omega
    | succ j => exact hJ j (by omega)
  refine ⟨J+2,?_⟩
  intro s a p hsa hsep N hN C hC hE
  let ell := s+a
  let k := p+1-ell
  let e : ell+(k+ell)=s+(a+p)+1 := by dsimp [ell,k];omega
  have hk : k+(s+a)=p+1 := by dsimp [k,ell];omega
  have hb := hJell ell (by dsimp [ell];omega) k N (by dsimp [ell,k];omega)
  let H := openAt h (s+(a+p)+1) (by omega)
  have hH : castMat e.symm H=openAt h (ell+(k+ell)) (by dsimp [ell,k];omega) := by
    have ht : ∀ (v w : ℕ) (he : v=w) (hv : 2≤v) (hw : 2≤w),
        castMat he (openAt h v hv)=openAt h w hw := by
      intro v w he
      cases he
      intros
      rfl
    exact ht _ _ e.symm (by omega) (by dsimp [ell,k];omega)
  have h2 : castMat e.symm (H*H)=
      openAt h (ell+(k+ell)) (by dsimp [ell,k];omega)*openAt h (ell+(k+ell)) (by dsimp [ell,k];omega) := by
    rw [castMat_mul,hH]
  have hE0 : 0<(filtered A ell k (castMat e.symm C)*openAt h (ell+(k+ell)) (by dsimp [ell,k];omega)).trace.re := by
    rw [← hH,filter_moment_transport A s a p k hk C H]
    exact hE
  have hg := hb (castMat e.symm C) (castMat_psd e.symm hC) hE0
  rw [← h2,← hH,filter_moment_transport A s a p k hk C H,
    filter_moment_transport A s a p k hk C (H*H)] at hg
  exact hg

#print axioms cast_end_pads
#print axioms actual_filter_transport
#print axioms filter_moment_transport
#print axioms model_actual_buffer_gluing
end B22Continuation.MPSBufferFilterPhysicalGluing
