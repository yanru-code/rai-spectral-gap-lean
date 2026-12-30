import MPSReverseErrorScales

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSQuantitativePenaltyBalance

/-- Exact balancing of the two penalty errors. This scalar result does
not instantiate the physical buffer/logarithmic scales by itself. -/
theorem exact_penalty_balance (A q : ℝ) (hA : 0<A) (hq : 0<q) :
    let pen := Real.sqrt (A/q)
    0<pen ∧ A/pen+pen*q=2*Real.sqrt (A*q) := by
  let pen := Real.sqrt (A/q)
  have hp : 0<pen := Real.sqrt_pos.mpr (div_pos hA hq)
  have hp2 : pen^2=A/q := Real.sq_sqrt (div_nonneg hA.le hq.le)
  have hpq : pen^2*q=A := by rw [hp2];field_simp
  have hdiv : A/pen=pen*q := by
    apply (div_eq_iff hp.ne').mpr
    nlinarith only [hpq]
  have hsq : (pen*q)^2=(Real.sqrt (A*q))^2 := by
    rw [Real.sq_sqrt (mul_nonneg hA.le hq.le)]
    have hm := congrArg (fun z : ℝ => z*q) hpq
    nlinarith only [hm]
  have he : pen*q=Real.sqrt (A*q) :=
    (sq_eq_sq₀ (mul_nonneg hp.le hq.le) (Real.sqrt_nonneg _)).mp hsq
  exact ⟨hp,by rw [hdiv,he];ring⟩

theorem balance_penalty_threshold (A q B : ℝ) (hA : 0<A) (hq : 0<q) (hB : 0<B)
    (hsmall : q*B^2≤A) : B≤Real.sqrt (A/q) := by
  have hs := Real.sq_sqrt (div_nonneg hA.le hq.le)
  have hb : B^2≤A/q := (le_div_iff₀ hq).mpr (by nlinarith only [hsmall])
  nlinarith [Real.sqrt_nonneg (A/q)]

theorem balanced_log_bound (A T C ell n : ℝ) (hA : 0≤A) (hT : 0≤T) (hC : 0≤C)
    (hell : 0≤ell) (hn : 1≤n) (hlog : ell≤C*Real.log n) :
    2*Real.sqrt (A*T*ell/n)≤(2*Real.sqrt (A*T*C))*Real.sqrt (Real.log n/n) := by
  have hn0 : 0<n := by linarith
  have hln : 0≤Real.log n := Real.log_nonneg hn
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (mul_nonneg hA hT)) hn0.le
  have he : A*T*(C*Real.log n)/n=(A*T*C)*(Real.log n/n) := by ring
  rw [he] at hi
  have hs := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul (by positivity : 0≤A*T*C)] at hs
  nlinarith only [hs]

#print axioms exact_penalty_balance
#print axioms balance_penalty_threshold
#print axioms balanced_log_bound
end B22Continuation.MPSQuantitativePenaltyBalance
