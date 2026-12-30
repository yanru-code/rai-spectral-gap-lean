import MPSActualProjectionCapDerived

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSProjectedFirstMomentUpper
open B22Continuation.PSDTraceSupport B22Continuation.MPSBufferProjectionAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem boundary_projection_upper (B F : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (hB2 : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef)
    (hF : F.IsHermitian) (hFF : F*F=F) :
    ((2 : ℝ) • B+(4 : ℝ) • (1-F)-F*B*F).PosSemidef := by
  let Q := 1-F
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hF
  have hQQ : Q*Q=Q := complement_idempotent hFF
  have h1 := hB.mul_mul_conjTranspose_same (1+Q)
  rw [(Matrix.isHermitian_one.add hQ).eq] at h1
  have h2 := hB2.mul_mul_conjTranspose_same Q
  simp only [hQ.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQQ] at h2
  have hp := (h1.add h2).add h2
  have he : ((1+Q)*B*(1+Q)+((2 : ℝ) • Q-Q*B*Q))+((2 : ℝ) • Q-Q*B*Q)=
      (2 : ℝ) • B+(4 : ℝ) • Q-F*B*F := by
    have h4 : (4 : ℝ) • Q=(Q+Q)+(Q+Q) := by module
    rw [h4]
    simp only [two_smul]
    dsimp [Q]
    noncomm_ring
  rwa [he] at hp

theorem core_projection_upper (K F : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hF : F.IsHermitian) (hFF : F*F=F) (hcomm : F*K=K*F) :
    (K-F*K*F).PosSemidef := by
  have hp := hK.mul_mul_conjTranspose_same (1-F)
  rw [(Matrix.isHermitian_one.sub hF).eq] at hp
  have he : F*K*F=K*F := by rw [hcomm,Matrix.mul_assoc,hFF]
  have heq : (1-F)*K*(1-F)=K-F*K*F := by
    have hex : (1-F)*K*(1-F)=K-F*K-K*F+F*K*F := by noncomm_ring
    rw [hex,he,hcomm]
    abel
  rwa [heq] at hp

theorem projected_first_moment_upper (H K B F C : Matrix ι ι ℂ)
    (hK : K.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hB2 : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef)
    (hOut : (H-K-B).PosSemidef) (hF : F.IsHermitian) (hFF : F*F=F)
    (hcomm : F*K=K*F) (ha : H*F=(K+B)*F) :
    (F*C*Fᴴ*H).trace.re≤2*(C*H).trace.re+4*(C*(1-F)).trace.re := by
  have hp := ((hOut.smul (by norm_num : (0 : ℝ)≤2)).add
    ((core_projection_upper K F hK hF hFF hcomm).add hK)).add
      (boundary_projection_upper B F hB hB2 hF hFF)
  have heq : (2 : ℝ) • (H-K-B)+(K-F*K*F+K)+((2 : ℝ) • B+(4 : ℝ) • (1-F)-F*B*F)=
      (2 : ℝ) • H+(4 : ℝ) • (1-F)-F*H*F := by
    have he : F*H*F=F*K*F+F*B*F := by
      rw [Matrix.mul_assoc,ha,Matrix.add_mul,Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    rw [he]
    simp only [smul_sub,two_smul]
    abel
  rw [heq] at hp
  have ht := trace_pairing_re_nonneg hC hp
  have hcyc : (C*(F*H*F)).trace=(F*C*Fᴴ*H).trace := by
    rw [hF.eq]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (C*F*H) F
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,
    Complex.sub_re,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ht
  rw [hcyc] at ht
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith

open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSPhysicalCoreCommutation
open B22Continuation.MPSGeneralBufferEffectiveMoments B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem actual_projected_first_upper (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) (hC : C.PosSemidef) :
    let F := bufferFilter A s a p
    let H := openAt h (s+(a+p)+1) (by omega)
    (F*C*Fᴴ*H).trace.re≤2*(C*H).trace.re+4*(C*(1-F)).trace.re := by
  let N := s+(a+p)+1
  let K := K0 h (s+a) N (by dsimp [N];omega)
  let B := BL h (s+a) N hell hsep+BR h (s+a) N hell hsep
  have hr := physical_regions_psd h hh (s+a) N (by dsimp [N];omega)
  have hb := physical_cuts_bounds h hh hup (s+a) N hell hsep
  have hp := actual_bufferFilter_projection A s a p (by omega)
  apply projected_first_moment_upper _ K B _ C hr.2.1 (hb.1.add hb.2.1) hC
    (by
      have ht := hb.2.2.1.add hb.2.2.2
      convert ht using 1
      simp only [two_smul]
      dsimp [B]
      abel)
    (by
      rw [physical_cut_decomposition h (s+a) N hell hsep]
      convert hr.1.add hr.2.2 using 1
      dsimp [K,B]
      abel) hp.1 hp.2 (actual_core_filter_commute A h s a p hell hsep).symm
  have he := actual_effective_action A rho hrho h hh hff s a p hell hsep
  simpa only [K,B,N,Matrix.add_mul,Matrix.mul_add,add_assoc] using he

#print axioms boundary_projection_upper
#print axioms core_projection_upper
#print axioms projected_first_moment_upper
#print axioms actual_projected_first_upper
end B22Continuation.MPSProjectedFirstMomentUpper
