import MPSLogarithmicGramTail

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSLogarithmicBufferScales
open B22Continuation.MPSLogarithmicGramTail

def bufferA (q C : ℝ) (r a0 n : ℕ) : ℕ :=
  a0+r*tailBlock q C (1/(n : ℝ))+1

/-- An explicit integer scale, for every sufficiently large n, rather
than a subsequence or a nonquantified choice of mixing length. -/
theorem integer_log_scales (q C : ℝ) (hq : 0<q) (hq1 : q<1) (hC : 1≤C)
    (r s a0 : ℕ) (hr : 0<r) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ n : ℕ in atTop,
      a0≤bufferA q C r a0 n ∧
      C*q^((s+bufferA q C r a0 n-1)/r)≤1/(n : ℝ) ∧
      ((s+bufferA q C r a0 n : ℕ) : ℝ)≤K*Real.log (n : ℝ) := by
  let kappa := -Real.log q
  have hk : 0<kappa := neg_pos.mpr (Real.log_neg hq hq1)
  let B : ℝ := ((s+a0+1 : ℕ) : ℝ)+(r : ℝ)+(r : ℝ)*Real.log C/kappa
  let K : ℝ := B+(r : ℝ)/kappa
  have hB : 0<B := by
    dsimp [B]
    have hlog := Real.log_nonneg hC
    positivity
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),hloglim.eventually_ge_atTop 1] with n hn hl
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have ht0 : (0 : ℝ)<1/(n : ℝ) := one_div_pos.mpr hn0
  have ht1 : 1/(n : ℝ)<1 := (div_lt_one hn0).mpr hn1
  obtain ⟨htail,hbound⟩ := logarithmic_integer_tail q C (1/(n : ℝ)) hq hq1 hC ht0 ht1 r hr
  have hpow : q^((s+bufferA q C r a0 n-1)/r)≤q^((r*tailBlock q C (1/(n : ℝ)))/r) := by
    apply pow_le_pow_of_le_one hq.le hq1.le
    apply Nat.div_le_div_right
    dsimp [bufferA]
    omega
  refine ⟨by dsimp [bufferA];omega,(mul_le_mul_of_nonneg_left hpow (by linarith)).trans htail,?_⟩
  have hlogid : Real.log (1/(n : ℝ))= -Real.log (n : ℝ) := by simp
  rw [hlogid] at hbound
  push_cast at hbound
  have hlinear : ((s+bufferA q C r a0 n : ℕ) : ℝ)≤B+((r : ℝ)/kappa)*Real.log (n : ℝ) := by
    dsimp only [bufferA,B,kappa]
    push_cast
    have he : (r : ℝ)*(1+(Real.log C- -Real.log (n : ℝ))/(-Real.log q))=
        (r : ℝ)+(r : ℝ)*Real.log C/(-Real.log q)+((r : ℝ)/(-Real.log q))*Real.log (n : ℝ) := by ring
    rw [he] at hbound
    linarith
  have hmul := mul_le_mul_of_nonneg_left hl hB.le
  dsimp only [K]
  nlinarith only [hlinear,hmul]

theorem logarithmic_buffer_density_zero (q C : ℝ) (hq : 0<q) (hq1 : q<1) (hC : 1≤C)
    (r s a0 : ℕ) (hr : 0<r) :
    Tendsto (fun n : ℕ => ((s+bufferA q C r a0 n : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hscale⟩ := integer_log_scales q C hq hq1 hC r s a0 hr
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => K*(Real.log (n : ℝ)/(n : ℝ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul K
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))) _ hu
  filter_upwards [hscale] with n hn
  have hh := div_le_div_of_nonneg_right hn.2.2 (Nat.cast_nonneg n : (0 : ℝ)≤n)
  simpa only [mul_div_assoc] using hh

#print axioms integer_log_scales
#print axioms logarithmic_buffer_density_zero
end B22Continuation.MPSLogarithmicBufferScales
