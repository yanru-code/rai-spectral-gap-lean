import MPSPenaltyScaleAdmissibility
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSUniformRateScalar
open B22Continuation.MPSReverseErrorScales B22Continuation.MPSPenaltyScaleAdmissibility
open B22Continuation.MPSQuantitativePenaltyBalance
theorem scalar_uniform_reverse_rate (Delta gap delta A T K ell n : ℝ) (hD : 0<Delta)
    (hA : 0≤A) (hT : 0≤T) (hK : 0≤K) (hell : 0≤ell)
    (hn : 2≤n) (hlog : 1≤Real.log n) (hscale : ell≤K*Real.log n)
    (hsound : delta≤Delta)
    (hreverse : gap≤reverseFactor (1/n)*(delta+5/n+2*Real.sqrt (A*T*ell/n))) :
    gap-delta≤
      (52*Delta+135+54*Real.sqrt (A*T*K))*Real.sqrt (Real.log n/n) := by
  have hn0 : 0<n := by linarith
  have ht0 : 0≤1/n := by positivity
  have ht2 : 1/n≤(1/2 : ℝ) := (div_le_iff₀ hn0).mpr (by linarith)
  obtain ⟨hF1,hF27,hFm⟩ := factor_bounds (1/n) ht0 ht2
  have hF0 : 0≤reverseFactor (1/n) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsound (show 0≤reverseFactor (1/n)-1 by linarith)
  have hprod2 := mul_le_mul_of_nonneg_right hFm hD.le
  have hnon : 0≤5/n+2*Real.sqrt (A*T*ell/n) := by positivity
  have htail := mul_le_mul_of_nonneg_right hF27 hnon
  have herror : gap-delta≤(52*Delta+135)/n+54*Real.sqrt (A*T*ell/n) := by
    have he : (52*(1/n))*Delta+27*(5/n+2*Real.sqrt (A*T*ell/n))=
        (52*Delta+135)/n+54*Real.sqrt (A*T*ell/n) := by ring
    rw [← he]
    nlinarith only [hreverse,hprod,hprod2,htail]
  have hsmall := inverse_le_log_rate n (by linarith) hlog
  have hfirst := mul_le_mul_of_nonneg_left hsmall (show 0≤52*Delta+135 by positivity)
  have hsecond := mul_le_mul_of_nonneg_left
    (balanced_log_bound A T K ell n hA hT hK hell (by linarith) hscale)
    (by norm_num : (0 : ℝ)≤27)
  have he : (52*Delta+135)*(1/n)=(52*Delta+135)/n := by ring
  rw [he] at hfirst
  nlinarith only [herror,hfirst,hsecond]


#print axioms scalar_uniform_reverse_rate
end B22Continuation.MPSUniformRateScalar
