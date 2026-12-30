import MPSProjectedFirstMomentUpper
import MPSRawNearOptimalFace

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace B22Continuation.MPSBoundaryDefectTrace
open B22Continuation.MPSRawNearOptimalFace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The boundary-corrected trace estimate needed for linear buffer
growth. The finite sector coercivity and projection upper bound are
separate inputs here; their physical instantiation is kept distinct. -/
theorem defect_trace_from_projection (P F H C : Matrix ι ι ℂ) (c : ℝ)
    (hP : P.IsHermitian) (hPP : P*P=P) (hF : F.IsHermitian) (hFF : F*F=F)
    (hFP : F*P=P) (hH : H.IsHermitian) (hHP : H*P=0)
    (hlower : c*(F*((1-P)*C*(1-P))*Fᴴ).trace.re≤
      (F*((1-P)*C*(1-P))*Fᴴ*H).trace.re)
    (hupper : (F*((1-P)*C*(1-P))*Fᴴ*H).trace.re≤
      2*((1-P)*C*(1-P)*H).trace.re+4*((1-P)*C*(1-P)*(1-F)).trace.re) :
    c*(C*(1-P)).trace.re≤2*(C*H).trace.re+(c+4)*(C*(1-F)).trace.re := by
  let Q := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q*Q=Q := by
    have he : (1-P)*(1-P)=1-P-P+P*P := by noncomm_ring
    dsimp [Q]
    rw [he,hPP]
    abel
  have hPF : P*F=P := by
    have he := congrArg Matrix.conjTranspose hFP
    simpa only [Matrix.conjTranspose_mul,hP.eq,hF.eq] using he
  have hPH : P*H=0 := by
    have he := congrArg Matrix.conjTranspose hHP
    simpa only [Matrix.conjTranspose_mul,hP.eq,hH.eq,Matrix.conjTranspose_zero] using he
  have hHS : H=Q*H*Q := by
    have he : Q*H*Q=H-P*H-H*P+P*H*P := by dsimp [Q];noncomm_ring
    rw [he,hPH,hHP,Matrix.zero_mul]
    simp
  have hOS : 1-F=Q*(1-F)*Q := by
    have he : Q*(1-F)*Q=(1-F)-(P-P*F)-(P-F*P)+(P*P-P*F*P) := by dsimp [Q];noncomm_ring
    have hPFP : P*F*P=P := by rw [hPF,hPP]
    rw [he]
    simp only [hPF,hFP,hPP,hPFP,sub_self,sub_zero,add_zero]
  have htH : (Q*C*Q*H).trace=(C*H).trace := face_trace_pairing Q C H hQ hHS
  have htO : (Q*C*Q*(1-F)).trace=(C*(1-F)).trace := face_trace_pairing Q C (1-F) hQ hOS
  have htQ : (Q*C*Q).trace=(C*Q).trace := by
    calc
      _ = (C*Q*Q).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Q (C*Q)
      _ = _ := by rw [Matrix.mul_assoc,hQQ]
  have htF : (F*(Q*C*Q)*Fᴴ).trace=(Q*C*Q).trace-(Q*C*Q*(1-F)).trace := by
    rw [hF.eq]
    have he : (F*(Q*C*Q)*F).trace=(Q*C*Q*F).trace := by
      simpa only [Matrix.mul_assoc,hFF] using Matrix.trace_mul_comm F ((Q*C*Q)*F)
    have hd : (Q*C*Q*(1-F)).trace=(Q*C*Q).trace-(Q*C*Q*F).trace := by
      rw [Matrix.mul_sub (Q*C*Q) 1 F,Matrix.mul_one,Matrix.trace_sub]
    rw [he,hd,sub_sub_cancel]
  change c*(F*(Q*C*Q)*Fᴴ).trace.re≤(F*(Q*C*Q)*Fᴴ*H).trace.re at hlower
  change (F*(Q*C*Q)*Fᴴ*H).trace.re≤2*(Q*C*Q*H).trace.re+4*(Q*C*Q*(1-F)).trace.re at hupper
  rw [htF,Complex.sub_re,htQ,htO] at hlower
  rw [htH,htO] at hupper
  change c*(C*Q).trace.re≤_
  nlinarith only [hlower,hupper]

#print axioms defect_trace_from_projection
end B22Continuation.MPSBoundaryDefectTrace
