import MPSLogarithmicBufferScales
import MPSQuantitativePenaltyBalance

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSPenaltyScaleAdmissibility
open B22Continuation.MPSQuantitativePenaltyBalance
open B22Continuation.MPSReverseErrorScales

theorem penalty_eventually_admissible (A L : ℝ) (hA : 0<A) (hL : 0<L)
    (x : ℕ → ℝ) (hx : ∀ᶠ n in atTop,0<x n) (hx0 : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      L≤Real.sqrt (A/x n) ∧ Real.sqrt (A/x n)*x n≤1 ∧
      A/Real.sqrt (A/x n)+Real.sqrt (A/x n)*x n=2*Real.sqrt (A*x n) := by
  have htol : 0<min (A/L^2) (1/A) := by positivity
  filter_upwards [hx,hx0.eventually (gt_mem_nhds htol)] with n hn hsmall
  have h1 : x n*L^2≤A := by
    have hh := hsmall.le.trans (min_le_left _ _)
    exact (le_div_iff₀ (sq_pos_of_pos hL)).mp hh
  have h2 : A*x n≤1 := by
    have hh := hsmall.le.trans (min_le_right _ _)
    have hb := (le_div_iff₀ hA).mp hh
    nlinarith only [hb]
  have hbalance := exact_penalty_balance A (x n) hA hn
  have hp := hbalance.1
  have hp2 := Real.sq_sqrt (div_nonneg hA.le hn.le)
  have heq : (Real.sqrt (A/x n)*x n)^2=A*x n := by
    have hmul : (Real.sqrt (A/x n))^2*x n=A := by rw [hp2];field_simp
    nlinarith only [congrArg (fun z : ℝ => z*x n) hmul]
  refine ⟨balance_penalty_threshold A (x n) L hA hn hL h1,?_,hbalance.2⟩
  have hnon : 0≤Real.sqrt (A/x n)*x n := mul_nonneg hp.le hn.le
  nlinarith only [heq,h2,hnon]

theorem inverse_le_log_rate (n : ℝ) (hn : 1≤n) (hlog : 1≤Real.log n) :
    1/n≤Real.sqrt (Real.log n/n) := by
  have hn0 : 0<n := by linarith
  have hq : 0≤1/n := by positivity
  have hq1 : 1/n≤1 := (div_le_one hn0).mpr hn
  have hlogq : 1/n≤Real.log n/n := div_le_div_of_nonneg_right hlog hn0.le
  have hs := Real.sq_sqrt (by positivity : 0≤Real.log n/n)
  have hnns := Real.sqrt_nonneg (Real.log n/n)
  have hq2 : (1/n)^2≤1/n := by nlinarith
  nlinarith only [hq2,hlogq,hs,hnns,hq]

theorem scalar_reverse_rate (Delta delta A T K ell n : ℝ) (hD : 0<Delta)
    (hA : 0≤A) (hT : 0≤T) (hK : 0≤K) (hell : 0≤ell)
    (hn : 2≤n) (hlog : 1≤Real.log n) (hscale : ell≤K*Real.log n)
    (hsound : delta≤Delta)
    (hreverse : Delta≤reverseFactor (1/n)*(delta+5/n+2*Real.sqrt (A*T*ell/n))) :
    0≤Delta-delta ∧ Delta-delta≤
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
  have herror : Delta-delta≤(52*Delta+135)/n+54*Real.sqrt (A*T*ell/n) := by
    have he : (52*(1/n))*Delta+27*(5/n+2*Real.sqrt (A*T*ell/n))=
        (52*Delta+135)/n+54*Real.sqrt (A*T*ell/n) := by ring
    rw [← he]
    nlinarith only [hreverse,hprod,hprod2,htail]
  have hsmall := inverse_le_log_rate n (by linarith) hlog
  have hfirst := mul_le_mul_of_nonneg_left hsmall (show 0≤52*Delta+135 by positivity)
  have hsecond := mul_le_mul_of_nonneg_left
    (balanced_log_bound A T K ell n hA hT hK hell (by linarith) hscale)
    (by norm_num : (0 : ℝ)≤27)
  refine ⟨sub_nonneg.mpr hsound,?_⟩
  have he : (52*Delta+135)*(1/n)=(52*Delta+135)/n := by ring
  rw [he] at hfirst
  nlinarith only [herror,hfirst,hsecond]

#print axioms penalty_eventually_admissible
#print axioms inverse_le_log_rate
#print axioms scalar_reverse_rate
end B22Continuation.MPSPenaltyScaleAdmissibility
