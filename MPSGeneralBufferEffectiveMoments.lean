import MPSModelBufferMoments
import MPSPositiveEnergyComponent

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSGeneralBufferEffectiveMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSOpenAtLength B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSPhysicalCoreCommutation
open B22Continuation.MPSActualBufferGeometry B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSBetaOptimization B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSGroundProjection B22Continuation.MPSPositiveEnergyComponent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sandwich_complete_moments (H B F C : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hB : B.IsHermitian) (hF : F.IsHermitian) (ha : H*F=B*F) :
    (F*C*F*H).trace=(F*C*F*B).trace ∧
    (F*C*F*(H*H)).trace=(F*C*F*(B*B)).trace := by
  have hb : F*H=F*B := by
    have he := congrArg Matrix.conjTranspose ha
    simpa only [Matrix.conjTranspose_mul,hH.eq,hB.eq,hF.eq] using he
  have ht (T : Matrix ι ι ℂ) : (F*C*F*T).trace=(C*(F*T*F)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm F (C*F*T)
  have h2 : F*(H*H)*F=F*(B*B)*F := by
    calc
      _ = (F*H)*(H*F) := by simp only [Matrix.mul_assoc]
      _ = (F*B)*(B*F) := by rw [ha,hb]
      _ = _ := by simp only [Matrix.mul_assoc]
  constructor
  · rw [ht,ht,hb]
  · rw [ht,ht,h2]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Exact selection from the actual near-optimal matrices supplied by
MPSModelBufferMoments. The trace scale is m=n, not Tr(C). -/
theorem actual_positive_energy_component (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (s a n : ℕ) (hn : 3≤n) (hell : 2≤s+a) (hsep : 2*(s+a)+2≤n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C ∈ rawFeasible A n (prefixH h hh n hn))
    (hE : (C*openAt h (n+1) (by omega)).trace=(n : ℂ))
    (hM : (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
      (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4)
    (T pen : ℝ) (hpen : 0≤pen)
    (hT : (C*rawBufferPenalty A (s+a) h (n+1) hell hsep).trace.re≤T) :
    let H := openAt h (n+1) (by omega)
    let W := rawBufferPenalty A (s+a) h (n+1) hell hsep
    let Rcal := (C*cutoffJ h (n+1) (by omega)).trace.re+4/(n : ℝ)+pen*T/(n : ℝ)
    ∃ U : Matrix (Word σ (n+1)) Unit ℂ,excitedProjection A (n+1)*U=U ∧
      0<(U*Uᴴ*H).trace.re ∧
      (U*Uᴴ*(H*H)).trace.re+pen*(U*Uᴴ*W).trace.re≤Rcal*(U*Uᴴ*H).trace.re := by
  have hnpos : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have he := congrArg Complex.re hE
  simp only [Complex.natCast_re] at he
  have hpos : 0<(C*openAt h (n+1) (by omega)).trace.re := by rw [he];exact hnpos
  have hscale : ((C*cutoffJ h (n+1) (by omega)).trace.re+4/(n : ℝ)+pen*T/(n : ℝ))*(n : ℝ)=
      (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4+pen*T := by
    field_simp
    <;> ring
  apply psd_positive_component C _ _ (excitedProjection A (n+1)) hC.1
    (openAt_psd h hh (n+1) (by omega)) (rawBufferPenalty_psd A (s+a) h hh (n+1) hell hsep)
    (excitedProjection_hermitian A (n+1)) (excitedProjection_idempotent A (n+1)) hC.2.1
    pen _ hpen hpos
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [he,hscale]
  have ht := mul_le_mul_of_nonneg_left hT hpen
  linarith

/-- For arbitrary input, not just a RawZero witness. All internal core
terms and both interfaces remain in the effective physical operator. -/
theorem actual_effective_action (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1) :
    openAt h (s+(a+p)+1) (by omega)*bufferFilter A s a p=
      (K0 h (s+a) (s+(a+p)+1) (by omega)+
        BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep)*
        bufferFilter A s a p := by
  obtain ⟨hL,hR⟩ := actual_buffer_regions_filter_zero A rho hrho h hh hff s a p hell (by omega)
  rw [physical_cut_decomposition h (s+a) (s+(a+p)+1) hell hsep]
  simp only [Matrix.add_mul,hL,hR,zero_add,add_zero]
  abel

theorem actual_cut_commutator (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1) :
    let H := openAt h (s+(a+p)+1) (by omega)
    let F := bufferFilter A s a p
    let B := BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep
    H*F-F*H=B*F-F*B := by
  have ha := actual_effective_action A rho hrho h hh hff s a p hell hsep
  have hF := (actual_bufferFilter_projection A s a p (by omega)).1
  have hK := (physical_regions_psd h hh (s+a) (s+(a+p)+1) (by omega)).2.1.isHermitian
  have hL := (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (leftCutIndex (s+a) _ hell hsep)).isHermitian
  have hR := (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (rightCutIndex (s+a) _ hell hsep)).isHermitian
  change (BL h (s+a) (s+(a+p)+1) hell hsep).IsHermitian at hL
  change (BR h (s+a) (s+(a+p)+1) hell hsep).IsHermitian at hR
  have hb := congrArg Matrix.conjTranspose ha
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,
    (openAt_psd h hh (s+(a+p)+1) (by omega)).isHermitian.eq,hF.eq,hK.eq,hL.eq,hR.eq] at hb
  have hc := actual_core_filter_commute A h s a p hell hsep
  dsimp only
  rw [ha,hb]
  simp only [Matrix.add_mul,Matrix.mul_add]
  rw [hc]
  abel

/-- Exact COMPLETE H² compression for the actual filtered physical state.
No energy-zero hypothesis, trace normalization, or selected ground vector. -/
theorem actual_effective_complete_moments (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) :
    let H := openAt h (s+(a+p)+1) (by omega)
    let F := bufferFilter A s a p
    let B := K0 h (s+a) (s+(a+p)+1) (by omega)+
      BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep
    (F*C*F*H).trace=(F*C*F*B).trace ∧
      (F*C*F*(H*H)).trace=(F*C*F*(B*B)).trace := by
  have hK := (physical_regions_psd h hh (s+a) (s+(a+p)+1) (by omega)).2.1.isHermitian
  have hL := (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (leftCutIndex (s+a) _ hell hsep)).isHermitian
  have hR := (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (rightCutIndex (s+a) _ hell hsep)).isHermitian
  exact sandwich_complete_moments _ _ _ C
    (openAt_psd h hh (s+(a+p)+1) (by omega)).isHermitian
    ((hK.add hL).add hR) (actual_bufferFilter_projection A s a p (by omega)).1
    (actual_effective_action A rho hrho h hh hff s a p hell hsep)

#print axioms sandwich_complete_moments
#print axioms actual_positive_energy_component
#print axioms actual_effective_action
#print axioms actual_cut_commutator
#print axioms actual_effective_complete_moments
end B22Continuation.MPSGeneralBufferEffectiveMoments
