import MPSFixedBufferBound

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 350000
set_option autoImplicit false
namespace B22Continuation.MPSCutProjectionAlgebra
open B22Continuation.PSDTraceSupport
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_add_zero_product (rho K B : Matrix ι ι ℂ)
    (hrho : rho.PosSemidef) (hK : K.PosSemidef) (hB : B.PosSemidef)
    (hz : (K+B)*rho=0) : K*rho=0 ∧ B*rho=0 := by
  have hsum : (rho*K).trace+(rho*B).trace=0 := by
    rw [← Matrix.trace_add,← Matrix.mul_add,Matrix.trace_mul_comm,hz,Matrix.trace_zero]
  have hkpos := hrho.trace_mul_nonneg hK
  have hbpos := hrho.trace_mul_nonneg hB
  have hkzero : (rho*K).trace=0 := le_antisymm (by
    calc
      _ ≤ (rho*K).trace+(rho*B).trace := le_add_of_nonneg_right hbpos
      _ = 0 := hsum) hkpos
  have hbzero : (rho*B).trace=0 := by simpa only [hkzero,zero_add] using hsum
  exact ⟨(trace_pairing_zero_products hrho hK hkzero).1,(trace_pairing_zero_products hrho hB hbzero).1⟩

/-- Exact finite geometry conditions are stated explicitly. Their placement in
the original spin chain is a further obligation, not a new main hypothesis. -/
theorem cut_decomposition_zero (rho KL K0 KR BL BR P : Matrix ι ι ℂ)
    (hrho : rho.PosSemidef) (hKL : KL.PosSemidef) (hK0 : K0.PosSemidef)
    (hKR : KR.PosSemidef) (hBL : BL.PosSemidef) (hBR : BR.PosSemidef)
    (hzero : (KL+K0+KR+(BL+BR))*rho=0)
    (hLP : KL*P=0) (hRP : KR*P=0) (hcomm : K0*P=P*K0) :
    (BL+BR)*rho=0 ∧ (KL+K0+KR)*P*rho=0 := by
  obtain ⟨hKrho,hBrho⟩ := psd_add_zero_product rho (KL+K0+KR) (BL+BR)
    hrho ((hKL.add hK0).add hKR) (hBL.add hBR) hzero
  obtain ⟨hLK,hR⟩ := psd_add_zero_product rho (KL+K0) KR hrho (hKL.add hK0) hKR hKrho
  obtain ⟨hL,h0⟩ := psd_add_zero_product rho KL K0 hrho hKL hK0 hLK
  refine ⟨hBrho,?_⟩
  simp only [Matrix.add_mul,hLP,hRP,Matrix.zero_mul,zero_add,add_zero]
  rw [hcomm,Matrix.mul_assoc,h0,Matrix.mul_zero]

theorem cut_trace_identities (rho H B P : Matrix ι ι ℂ)
    (hrho : rho.IsHermitian) (hH : H.IsHermitian) (hB : B.IsHermitian) (hP : P.IsHermitian)
    (hBrho : B*rho=0) (hHP : H*P*rho=B*P*rho) :
    (P*rho*P*H).trace=(rho*(1-P)*B*(1-P)).trace ∧
    (P*rho*P*(H*H)).trace=(rho*(1-P)*(B*B)*(1-P)).trace := by
  let Q := (1 : Matrix ι ι ℂ)-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hrhoB : rho*B=0 := by
    have he := congrArg Matrix.conjTranspose hBrho
    simpa only [Matrix.conjTranspose_mul,hrho.eq,hB.eq,Matrix.conjTranspose_zero] using he
  have hneg : H*P*rho=-(B*Q*rho) := by
    rw [hHP]
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = B*rho := by dsimp [Q]; noncomm_ring
      _ = 0 := hBrho
  have hneg' : rho*P*H=-(rho*Q*B) := by
    have he := congrArg Matrix.conjTranspose hneg
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,
      hrho.eq,hH.eq,hB.eq,hP.eq,hQ.eq,Matrix.mul_assoc] using he
  have hPB : (rho*P*B).trace=0 := by rw [Matrix.trace_mul_cycle,hBrho,Matrix.zero_mul,Matrix.trace_zero]
  have hswap : (rho*P*B*P).trace=(rho*Q*B*Q).trace := by
    have he : rho*Q*B*Q=rho*B-rho*P*B-rho*B*P+rho*P*B*P := by dsimp [Q]; noncomm_ring
    rw [he]
    simp only [Matrix.trace_add,Matrix.trace_sub,hrhoB,Matrix.zero_mul,Matrix.trace_zero,
      Matrix.trace_neg,hPB,sub_zero,zero_sub,zero_add,neg_zero]
  constructor
  · calc
      _ = (H*P*rho*P).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P*rho*P) H
      _ = (B*P*rho*P).trace := by rw [hHP]
      _ = (rho*P*B*P).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B*P) (rho*P)
      _ = _ := hswap
  · have hm : H*P*rho*P*H=B*Q*rho*Q*B := by
      calc
        _ = -(B*Q)*(rho*P*H) := by rw [hneg]; simp only [neg_mul,Matrix.mul_assoc]
        _ = _ := by rw [hneg']; simp only [mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]
    calc
      _ = (H*P*rho*P*H).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (P*rho*P) H H
      _ = (B*Q*rho*Q*B).trace := by rw [hm]
      _ = (rho*Q*(B*B)*Q).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B*Q) (rho*Q*B)

theorem projection_trace_decomposition (rho P : Matrix ι ι ℂ) (hPP : P*P=P) :
    (P*rho*P).trace=rho.trace-(rho*(1-P)).trace := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,sub_sub_cancel]
  calc
    _ = (rho*P*P).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm P (rho*P)
    _ = _ := by rw [Matrix.mul_assoc,hPP]

#print axioms psd_add_zero_product
#print axioms cut_decomposition_zero
#print axioms cut_trace_identities
#print axioms projection_trace_decomposition
end B22Continuation.MPSCutProjectionAlgebra
