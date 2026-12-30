import MPSProjectionHilbertSchmidt

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace
set_option maxHeartbeats 190000
set_option autoImplicit false
namespace B22Continuation.MPSPositiveProjectionBounds
open B22Continuation.MPSProjectionHilbertSchmidt B22Continuation.MPSPurificationNorms
open B22Continuation.PSDTraceSupport B22Continuation.MPSCutMomentBounds
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem projection_contractions (F : Matrix ι ι ℂ) (hF : F.IsHermitian) (hFF : F*F=F)
    (U : Matrix ι κ ℂ) :
    ‖vectorize (F*U)‖≤‖vectorize U‖ ∧ ‖vectorize ((1-F)*U)‖≤‖vectorize U‖ := by
  have hFc : ((1 : Matrix ι ι ℂ)-F).IsHermitian := Matrix.isHermitian_one.sub hF
  have hcc : ((1 : Matrix ι ι ℂ)-F)*(1-F)=1-F := by
    calc
      _ = 1-F-F+F*F := by noncomm_ring
      _ = _ := by rw [hFF];abel
  have hp := hermitian_idempotent_psd hF hFF
  have hpc := hermitian_idempotent_psd hFc hcc
  constructor
  · have hu : (((1 : ℝ)^2) • (1 : Matrix ι ι ℂ)-Fᴴ*F).PosSemidef := by simpa only [one_pow,one_smul,hF.eq,hFF] using hpc
    simpa only [one_mul] using norm_action_bound F U 1 (by norm_num) hu
  · have hu : (((1 : ℝ)^2) • (1 : Matrix ι ι ℂ)-(1-F)ᴴ*(1-F)).PosSemidef := by
      simpa only [one_pow,one_smul,hFc.eq,hcc,sub_sub_cancel] using hp
    simpa only [one_mul] using norm_action_bound (1-F) U 1 (by norm_num) hu

theorem residual_norm_bound (F W : Matrix ι ι ℂ) (hF : F.IsHermitian) (hFF : F*F=F)
    (hW : W.PosSemidef) (hres : (W-(1-F)).PosSemidef) (U : Matrix ι κ ℂ) :
    ‖vectorize ((1-F)*U)‖≤Real.sqrt (energy W U) := by
  have hw := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hW
  have ht := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hres
  change 0≤energy W U at hw
  have hcc : ((1 : Matrix ι ι ℂ)-F)ᴴ*(1-F)=1-F := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hF.eq]
    calc
      _ = 1-F-F+F*F := by noncomm_ring
      _ = _ := by rw [hFF];abel
  have he := norm_action_sq (1-F) U
  rw [hcc] at he
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at ht
  change 0≤energy W U-energy (1-F) U at ht
  nlinarith [Real.sq_sqrt hw,Real.sqrt_nonneg (energy W U),norm_nonneg (vectorize ((1-F)*U))]

theorem first_projection_bound (H F W : Matrix ι ι ℂ) (hH : H.PosSemidef)
    (hF : F.IsHermitian) (hFF : F*F=F) (hW : W.PosSemidef)
    (hres : (W-(1-F)).PosSemidef) (U : Matrix ι κ ℂ) :
    energy H U-2*Real.sqrt (energy (H*H) U*energy W U)≤energy H (F*U) := by
  let V := (1-F)*U
  have hUV : F*U=U-V := by dsimp only [V];rw [Matrix.sub_mul,Matrix.one_mul];abel
  have he : energy H (F*U)=energy H U-
      (⟪vectorize V,vectorize (H*U)⟫_ℂ).re-
      (⟪vectorize U,vectorize (H*V)⟫_ℂ).re+energy H V := by
    calc
      _ = (⟪vectorize (U-V),vectorize (H*(U-V))⟫_ℂ).re := by rw [inner_energy,hUV]
      _ = _ := by
        simp only [Matrix.mul_sub,vectorize_sub,inner_sub_left,inner_sub_right,Complex.sub_re,
          inner_energy]
        ring
  have hv := residual_norm_bound F W hF hFF hW hres U
  have hc := re_inner_le_norm (𝕜:=ℂ) (vectorize V) (vectorize (H*U))
  change (⟪vectorize V,vectorize (H*U)⟫_ℂ).re≤‖vectorize V‖*‖vectorize (H*U)‖ at hc
  have hs := hermitian_cross_real H hH.isHermitian U V
  have hpos := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose V) hH
  change 0≤energy H V at hpos
  have hnorm := norm_action_sq H U
  rw [hH.isHermitian.eq] at hnorm
  have hw := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hW
  change 0≤energy W U at hw
  have hM : 0≤energy (H*H) U := by rw [← hnorm];positivity
  have hprod : ‖vectorize (H*U)‖*Real.sqrt (energy W U)=Real.sqrt (energy (H*H) U*energy W U) := by
    rw [Real.sqrt_mul hM,← hnorm,Real.sqrt_sq (norm_nonneg _)]
  have hc' := mul_le_mul_of_nonneg_right hv (norm_nonneg (vectorize (H*U)))
  change ‖vectorize V‖*‖vectorize (H*U)‖≤_ at hc'
  have hc'' : (⟪vectorize V,vectorize (H*U)⟫_ℂ).re≤Real.sqrt (energy (H*H) U*energy W U) := by
    exact hc.trans (hc'.trans (by nlinarith only [hprod]))
  nlinarith only [he,hc'',hs,hpos]

theorem commutator_norm_bound (H F B W : Matrix ι ι ℂ)
    (hF : F.IsHermitian) (hFF : F*F=F) (hB : B.PosSemidef)
    (hBup : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef)
    (hW : W.PosSemidef) (hres : (W-(1-F)).PosSemidef) (hBW : (W-B).PosSemidef)
    (hcomm : H*F-F*H=B*F-F*B) (U : Matrix ι κ ℂ) :
    ‖vectorize ((H*F-F*H)*U)‖≤6*Real.sqrt (energy W U) := by
  have hw := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hW
  change 0≤energy W U at hw
  have hr := residual_norm_bound F W hF hFF hW hres U
  have hsq := two_cut_square_relative B hB hBup
  have hp := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hsq
  have hb := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hBW
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp hb
  have hn := norm_action_sq B U
  rw [hB.isHermitian.eq] at hn
  have hBU : ‖vectorize (B*U)‖≤2*Real.sqrt (energy W U) := by
    change 0≤2*energy B U-energy (B*B) U at hp
    change 0≤energy W U-energy B U at hb
    nlinarith [Real.sq_sqrt hw,Real.sqrt_nonneg (energy W U),norm_nonneg (vectorize (B*U))]
  have hfour : ((2 : ℝ)^2 • (1 : Matrix ι ι ℂ)-Bᴴ*B).PosSemidef := by
    simpa only [hB.isHermitian.eq,show (2 : ℝ)^2=4 by norm_num] using two_cut_square_upper B hB hBup
  have hBR := norm_action_bound B ((1-F)*U) 2 (by norm_num) hfour
  have hC := (projection_contractions F hF hFF (B*U)).2
  have hid : ((H*F-F*H)*U)=(1-F)*(B*U)-B*((1-F)*U) := by
    rw [hcomm]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc]
    abel
  rw [hid,vectorize_sub]
  have ht := norm_sub_le (vectorize ((1-F)*(B*U))) (vectorize (B*((1-F)*U)))
  nlinarith [Real.sqrt_nonneg (energy W U)]

theorem second_projection_bound (H F B W : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hF : F.IsHermitian) (hFF : F*F=F) (hB : B.PosSemidef)
    (hBup : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef)
    (hW : W.PosSemidef) (hres : (W-(1-F)).PosSemidef) (hBW : (W-B).PosSemidef)
    (hcomm : H*F-F*H=B*F-F*B) (U : Matrix ι κ ℂ) :
    energy (H*H) (F*U)≤energy (H*H) U+
      12*Real.sqrt (energy (H*H) U*energy W U)+36*energy W U := by
  have hcom := commutator_norm_bound H F B W hF hFF hB hBup hW hres hBW hcomm U
  have hFHU := (projection_contractions F hF hFF (H*U)).1
  have hid : H*(F*U)=F*(H*U)+(H*F-F*H)*U := by
    simp only [Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have hn : ‖vectorize (H*(F*U))‖≤‖vectorize (H*U)‖+6*Real.sqrt (energy W U) := by
    rw [hid,vectorize_add]
    exact (norm_add_le _ _).trans (add_le_add hFHU hcom)
  have hN := norm_action_sq H U
  have hNF := norm_action_sq H (F*U)
  rw [hH.eq] at hN hNF
  have hM : 0≤energy (H*H) U := by rw [← hN];positivity
  have hw := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hW
  change 0≤energy W U at hw
  have hprod : ‖vectorize (H*U)‖*Real.sqrt (energy W U)=Real.sqrt (energy (H*H) U*energy W U) := by
    rw [Real.sqrt_mul hM,← hN,Real.sqrt_sq (norm_nonneg _)]
  nlinarith [Real.sq_sqrt hw,Real.sqrt_nonneg (energy W U),norm_nonneg (vectorize (H*U)),
    norm_nonneg (vectorize (H*(F*U)))]

#print axioms projection_contractions
#print axioms residual_norm_bound
#print axioms first_projection_bound
#print axioms commutator_norm_bound
#print axioms second_projection_bound
end B22Continuation.MPSPositiveProjectionBounds
