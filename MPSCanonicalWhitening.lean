import MPSActualEndpointMixing

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 700000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSWordSpan
variable {i : Type*} [Fintype i] [DecidableEq i]

def invRoot (S : Matrix i i ℂ) := (CFC.sqrt S)⁻¹

theorem invRoot_properties (S : Matrix i i ℂ) (hS : S.PosDef) :
    (invRoot S).IsHermitian ∧ IsUnit (invRoot S) ∧ (invRoot S)ᴴ*S*invRoot S=1 := by
  have hr : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hu : IsUnit (CFC.sqrt S) := (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  have hiL := Matrix.nonsing_inv_mul (CFC.sqrt S) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hiR := Matrix.mul_nonsing_inv (CFC.sqrt S) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hW : (invRoot S).IsHermitian := hr.inv
  refine ⟨hW,?_,?_⟩
  · exact isUnit_iff_exists_inv.mpr ⟨CFC.sqrt S,hiL⟩
  · rw [hW.eq]
    change (CFC.sqrt S)⁻¹*S*(CFC.sqrt S)⁻¹=1
    calc
      _ = (CFC.sqrt S)⁻¹*(CFC.sqrt S*CFC.sqrt S)*(CFC.sqrt S)⁻¹ :=
        congrArg (fun Y => (CFC.sqrt S)⁻¹*Y*(CFC.sqrt S)⁻¹)
          (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg).symm
      _ = 1 := by rw [← Matrix.mul_assoc,hiL,Matrix.one_mul,hiR]

/-- Convert relative Gram order into an operator-norm metric bound after the
actual inverse-root whitening. No finite map is presumed unital. -/
theorem whitened_metric_norm (S T : Matrix i i ℂ) (hS : S.PosDef) (hT : T.IsHermitian)
    (eta : ℝ) (he : 0≤eta) (hl : (T-(1-eta) • S).PosSemidef)
    (hu : ((1+eta) • S-T).PosSemidef) :
    ‖1-(invRoot S)ᴴ*T*invRoot S‖≤eta := by
  let W := invRoot S
  let M := Wᴴ*T*W
  have hWI : Wᴴ*S*W=1 := (invRoot_properties S hS).2.2
  have hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul W hT
  have hlo : (M-(1-eta) • (1 : Matrix i i ℂ)).PosSemidef := by
    have hh := hl.mul_mul_conjTranspose_same Wᴴ
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,hWI] using hh
  have hup : ((1+eta) • (1 : Matrix i i ℂ)-M).PosSemidef := by
    have hh := hu.mul_mul_conjTranspose_same Wᴴ
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,hWI] using hh
  have hl' : (-eta) • (1 : Matrix i i ℂ)≤1-M := by
    apply Matrix.le_iff.mpr
    convert hup using 1 <;> rw [add_smul,one_smul,neg_smul] <;> abel
  have hu' : 1-M≤eta • (1 : Matrix i i ℂ) := by
    apply Matrix.le_iff.mpr
    convert hlo using 1 <;> rw [sub_smul,one_smul] <;> abel
  have hnorm := IsSelfAdjoint.norm_le_max_of_le_of_le hl' hu' (Matrix.isHermitian_one.sub hM).isSelfAdjoint
  have hnorm1 : ‖(1 : Matrix i i ℂ)‖≤1 := by
    rcases isEmpty_or_nonempty i with hh|hh
    · letI := hh
      have hz : (1 : Matrix i i ℂ)=0 := Subsingleton.elim _ _
      rw [hz,norm_zero]
      norm_num
    · letI := hh
      simp
  have hscalar : ‖eta • (1 : Matrix i i ℂ)‖≤eta := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_of_le_one_right he hnorm1
  have hneg : ‖(-eta) • (1 : Matrix i i ℂ)‖≤eta := by rwa [neg_smul,norm_neg]
  exact hnorm.trans (max_le hneg hscalar)

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def actualW (rho : Matrix b b ℂ) := invRoot ((1 : Matrix b b ℂ) ⊗ₖ rho)
def actualU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) := gamma A j*actualW rho

theorem actualU_gram (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) :
    (actualU A rho j)ᴴ*actualU A rho j=(actualW rho)ᴴ*wordGram A j*actualW rho := by
  simp only [actualU,wordGram,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem actualU_range (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (j : ℕ) : Set.range (actualU A rho j).mulVec=Set.range (gamma A j).mulVec := by
  have hS : ((1 : Matrix b b ℂ) ⊗ₖ rho).PosDef := Matrix.PosDef.one.kronecker hrho
  have hs : Function.Surjective (actualW rho).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (invRoot_properties _ hS).2.1
  have hf : (actualU A rho j).mulVec=(gamma A j).mulVec ∘ (actualW rho).mulVec := by
    funext x
    exact (Matrix.mulVec_mulVec _ _ _).symm
  rw [hf,Set.range_comp]
  rw [Set.range_eq_univ.mpr hs,Set.image_univ]

theorem actual_whitened_gram_mixing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a, A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r) (hs : wordSpan A r=⊤) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ ∀ j,
      ‖1-(actualU A rho j)ᴴ*actualU A rho j‖≤eta j := by
  obtain ⟨d,lambda,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr hs
  let eta : ℕ → ℝ := fun j => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)
  refine ⟨eta,htend,?_⟩
  intro j
  have he : 0≤eta j := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hd1.le) _)
  rw [actualU_gram]
  exact whitened_metric_norm _ _ (Matrix.PosDef.one.kronecker hrho)
    (Matrix.isHermitian_conjTranspose_mul_self _) (eta j) he (hbounds j).1 (hbounds j).2

#print axioms invRoot_properties
#print axioms whitened_metric_norm
#print axioms actualU_gram
#print axioms actualU_range
#print axioms actual_whitened_gram_mixing
end B22Continuation.MPSCanonicalWhitening
