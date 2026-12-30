import MPSRawSecondMomentBound

noncomputable section
set_option maxHeartbeats 210000
set_option autoImplicit false
namespace B22Continuation.MPSRetainedPenaltyScalar

/-- The retained negative penalty gives an O(1/p), rather than O(1/sqrt p),
correction. The actual physical projection estimates remain separate inputs
to this scalar lemma and are not asserted here. -/
theorem retained_penalty_ratio (E M w Eu Mu R B p : ℝ)
    (hE : 0<E) (hM : 0≤M) (hw : 0≤w) (hR : 0≤R) (hB : 0<B) (hRB : R≤B)
    (hp16 : 16*B^2≤p) (hp72 : 72≤p)
    (hbudget : M+p*w≤R*E)
    (hfirst : E-2*Real.sqrt (M*w)≤Eu)
    (hsecond : Mu≤M+12*Real.sqrt (M*w)+36*w) :
    E/2≤Eu ∧ 0<Eu ∧ Mu/Eu≤R+4*B*(6+B)^2/p := by
  have hp : 0<p := by linarith
  have hRE : 0≤R*E := mul_nonneg hR hE.le
  have hMw : 0≤M*w := mul_nonneg hM hw
  have hs := Real.sqrt_nonneg (M*w)
  have hs2 := Real.sq_sqrt hMw
  have hsum : M+p*w≤B*E := hbudget.trans (mul_le_mul_of_nonneg_right hRB hE.le)
  have hsum0 : 0≤M+p*w := by positivity
  have hsum2 : (M+p*w)^2≤(B*E)^2 :=
    (sq_le_sq₀ hsum0 (by positivity)).mpr hsum
  have ham : 4*p*(M*w)≤B^2*E^2 := by
    nlinarith only [hsum2,sq_nonneg (M-p*w)]
  have hpm := mul_le_mul_of_nonneg_right hp16 hMw
  have hB2 : 0<B^2 := sq_pos_of_pos hB
  have hsmall : 16*(M*w)≤E^2 := by
    apply (mul_le_mul_iff_right₀ hB2).mp
    nlinarith only [hpm,ham,mul_nonneg hB2.le (sq_nonneg E)]
  have hroot : 4*Real.sqrt (M*w)≤E := by nlinarith only [hs,hs2,hsmall,hE]
  have hEu : E/2≤Eu := by linarith
  have hEup : 0<Eu := by linarith
  have hMRE : M≤R*E := by nlinarith [mul_nonneg hp.le hw]
  have hx := Real.sqrt_nonneg w
  have hx2 := Real.sq_sqrt hw
  have hy := Real.sqrt_nonneg (R*E)
  have hy2 := Real.sq_sqrt hRE
  have hq : Real.sqrt (M*w)≤Real.sqrt (R*E)*Real.sqrt w := by
    rw [← Real.sqrt_mul hRE]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hMRE hw)
  have hD : Mu-R*Eu≤-(p-36)*w+2*(6+R)*Real.sqrt (R*E)*Real.sqrt w := by
    have hcross := mul_le_mul_of_nonneg_left hq (show 0≤2*(6+R) by positivity)
    have hFE := mul_le_mul_of_nonneg_left hfirst hR
    nlinarith only [hbudget,hsecond,hcross,hFE]
  have ha : 0<p-36 := by linarith
  have hsquare : 0≤(p-36)^2*w-2*(p-36)*(6+R)*Real.sqrt (R*E)*Real.sqrt w+
      (6+R)^2*(R*E) := by
    nlinarith only [sq_nonneg ((p-36)*Real.sqrt w-(6+R)*Real.sqrt (R*E)),hx2,hy2]
  have hnum : (p-36)*(Mu-R*Eu)≤R*E*(6+R)^2 := by
    have hm := mul_le_mul_of_nonneg_left hD ha.le
    nlinarith only [hm,hsquare]
  have hpoly : R*(6+R)^2≤B*(6+B)^2 := by gcongr
  have hdelta : p*(Mu-R*Eu)≤4*B*(6+B)^2*Eu := by
    by_cases hd : Mu-R*Eu≤0
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le hd).trans (by positivity)
    · have hd0 : 0≤Mu-R*Eu := le_of_lt (lt_of_not_ge hd)
      calc
        _ ≤ 2*(p-36)*(Mu-R*Eu) := by nlinarith only [mul_le_mul_of_nonneg_right hp72 hd0]
        _ ≤ 2*(R*E*(6+R)^2) := by linarith
        _ ≤ 2*(B*E*(6+B)^2) := by nlinarith only [mul_le_mul_of_nonneg_right hpoly hE.le]
        _ ≤ 4*B*(6+B)^2*Eu := by nlinarith only [mul_le_mul_of_nonneg_left hEu (show 0≤4*B*(6+B)^2 by positivity)]
  refine ⟨hEu,hEup,(div_le_iff₀ hEup).mpr ?_⟩
  have hd := (le_div_iff₀ hp).mpr (show (Mu-R*Eu)*p≤(4*B*(6+B)^2)*Eu by nlinarith only [hdelta])
  calc
    Mu ≤ R*Eu+(4*B*(6+B)^2)*Eu/p := by linarith
    _ = (R+4*B*(6+B)^2/p)*Eu := by ring

#print axioms retained_penalty_ratio
end B22Continuation.MPSRetainedPenaltyScalar
