import MPSCutProjectionAlgebra

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSCutMomentBounds
open B22Continuation.MPSCutProjectionAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sandwich_trace_upper (rho Q B : Matrix ι ι ℂ) (c : ℝ)
    (hrho : rho.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q*Q=Q)
    (hgap : (c • (1 : Matrix ι ι ℂ)-B).PosSemidef) :
    (rho*Q*B*Q).trace.re ≤ c*(rho*Q).trace.re := by
  have hs := hgap.conjTranspose_mul_mul_same Q
  rw [hQ.eq] at hs
  have hp := (Complex.nonneg_iff.mp (hrho.trace_mul_nonneg hs)).1
  have he : rho*(Q*(c • (1 : Matrix ι ι ℂ)-B)*Q)=
      c • (rho*Q)-rho*Q*B*Q := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.mul_assoc,hQQ]
  rw [he] at hp
  simp only [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  linarith

theorem two_cut_square_upper (B : Matrix ι ι ℂ)
    (hB : B.PosSemidef) (hgap : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef) :
    ((4 : ℝ) • (1 : Matrix ι ι ℂ)-B*B).PosSemidef := by
  have htwo : (2 : ℝ) • (1 : Matrix ι ι ℂ)=(2 : Matrix ι ι ℂ) := by
    simp only [two_smul]; norm_num
  have hfour : (4 : ℝ) • (1 : Matrix ι ι ℂ)=(4 : Matrix ι ι ℂ) := by
    calc
      _ = (2 : ℝ) • (1 : Matrix ι ι ℂ)+(2 : ℝ) • (1 : Matrix ι ι ℂ) := by rw [← add_smul]; norm_num
      _ = (2 : Matrix ι ι ℂ)+2 := by rw [htwo]
      _ = 4 := by norm_num
  rw [htwo] at hgap
  have hplus : ((2 : Matrix ι ι ℂ)+B).PosSemidef := by
    have hp := (B22Continuation.PSDTraceSupport.hermitian_idempotent_psd (Matrix.isHermitian_one (n:=ι) (α:=ℂ)) (one_mul _)).smul (show (0 : ℝ) ≤ 2 by norm_num)
    rw [htwo] at hp
    exact hp.add hB
  have hc : Commute ((2 : Matrix ι ι ℂ)-B) ((2 : Matrix ι ι ℂ)+B) := by
    change _ = _
    noncomm_ring
  have hp := hc.mul_nonneg hgap.nonneg hplus.nonneg
  have he : ((2 : Matrix ι ι ℂ)-B)*(2+B)=4-B*B := by
    noncomm_ring
    norm_num [two_smul]
    abel
  rw [he] at hp
  rw [hfour]
  exact Matrix.nonneg_iff_posSemidef.mp hp

theorem sum_of_two_contractions (BL BR : Matrix ι ι ℂ)
    (hBL : BL.PosSemidef) (hBR : BR.PosSemidef)
    (hBLup : ((1 : Matrix ι ι ℂ)-BL).PosSemidef)
    (hBRup : ((1 : Matrix ι ι ℂ)-BR).PosSemidef) :
    (BL+BR).PosSemidef ∧ ((2 : ℝ) • (1 : Matrix ι ι ℂ)-(BL+BR)).PosSemidef := by
  refine ⟨hBL.add hBR,?_⟩
  have he : (2 : ℝ) • (1 : Matrix ι ι ℂ)-(BL+BR)=(1-BL)+(1-BR) := by
    rw [two_smul]; noncomm_ring
  rw [he]
  exact hBLup.add hBRup

/-- Bounds the FULL second moment of H after the cut, including all cross terms. -/
theorem cut_first_second_moments (rho H B P : Matrix ι ι ℂ)
    (hrho : rho.PosSemidef) (hH : H.IsHermitian) (hB : B.PosSemidef)
    (hP : P.IsHermitian) (hPP : P*P=P)
    (hBrho : B*rho=0) (hHP : H*P*rho=B*P*rho)
    (hgap : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef) :
    (P*rho*P*H).trace.re ≤ 2*(rho*(1-P)).trace.re ∧
    (P*rho*P*(H*H)).trace.re ≤ 4*(rho*(1-P)).trace.re := by
  have hid := cut_trace_identities rho H B P hrho.isHermitian hH hB.isHermitian hP hBrho hHP
  have hQ : ((1 : Matrix ι ι ℂ)-P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : ((1 : Matrix ι ι ℂ)-P)*(1-P)=1-P := by
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hPP]; abel
  constructor
  · rw [hid.1]
    exact sandwich_trace_upper rho (1-P) B 2 hrho hQ hQQ hgap
  · rw [hid.2]
    exact sandwich_trace_upper rho (1-P) (B*B) 4 hrho hQ hQQ (two_cut_square_upper B hB hgap)

#print axioms sandwich_trace_upper
#print axioms two_cut_square_upper
#print axioms sum_of_two_contractions
#print axioms cut_first_second_moments
end B22Continuation.MPSCutMomentBounds
