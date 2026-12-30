import MPSLocalExcitationPreparation
import MPSRelativeChoiOrder
import MPSPhysicalEndpointMaps
import MPSCanonicalLowerBound

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSWordCPMinorization
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSPhysicalEndpointMaps
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSCanonicalLowerBound
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSFaithfulDensity
variable {i : Type*} [Fintype i] [DecidableEq i]

theorem pd_minorizes_psd (T S : Matrix i i ℂ) (hT : T.PosDef) (hS : S.PosSemidef) :
    ∃ delta : ℝ, 0<delta ∧ delta<1 ∧ (T-delta • S).PosSemidef := by
  obtain ⟨g,hg,hTg⟩ := pd_lower_bound T hT
  let delta : ℝ := min (1/2) (g/(2*(‖S‖+1)))
  have hd : 0<delta := lt_min (by norm_num) (div_pos hg (by positivity))
  have hdlt : delta<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hdn : delta*(2*(‖S‖+1))≤g := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hnon : 0≤g-delta*‖S‖ := by nlinarith [mul_nonneg hd.le (norm_nonneg S)]
  have hSn : (‖S‖ • (1 : Matrix i i ℂ)-S).PosSemidef := by
    have hh := Matrix.le_iff.mp (IsSelfAdjoint.le_algebraMap_norm_self S hS.isHermitian.isSelfAdjoint)
    simpa only [Algebra.algebraMap_eq_smul_one] using hh
  have hp := hTg.add ((hSn.smul hd.le).add (Matrix.PosSemidef.one.smul hnon))
  have he : (T-g • (1 : Matrix i i ℂ))+
      (delta • (‖S‖ • 1-S)+(g-delta*‖S‖) • 1)=T-delta • S := by
    rw [smul_sub,smul_smul,sub_smul]
    abel
  exact ⟨delta,hd,hdlt,by rwa [he] at hp⟩

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem gamma_column_injective (A : σ → Matrix b b ℂ) (r : ℕ) (hs : wordSpan A r=⊤) :
    Function.Injective (gamma A r).mulVec := by
  intro x y hxy
  change (boundaryMatrix A r).submatrix id (Equiv.prodComm b b)*ᵥx=
    (boundaryMatrix A r).submatrix id (Equiv.prodComm b b)*ᵥy at hxy
  rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv] at hxy
  have he : boundaryMatrix A r*ᵥ(x ∘ (Equiv.prodComm b b).symm)=
      boundaryMatrix A r*ᵥ(y ∘ (Equiv.prodComm b b).symm) := hxy
  have hh := boundary_column_injective A r hs he
  funext p
  exact congrFun hh p.swap

theorem wordGram_posDef (A : σ → Matrix b b ℂ) (r : ℕ) (hs : wordSpan A r=⊤) :
    (wordGram A r).PosDef :=
  (Matrix.posSemidef_conjTranspose_mul_self (gamma A r)).posDef_iff_isUnit.mpr
    (full_column_gram_isUnit _ (gamma_column_injective A r hs))

def wordChannel (A : σ → Matrix b b ℂ) (r : ℕ) :=
  krausMap (fun w : Word σ r => wordProduct A w)

theorem choi_wordChannel (A : σ → Matrix b b ℂ) (r : ℕ) :
    choi (wordChannel A r)=wordGram A r := by rw [wordChannel,choi_kraus]; rfl

def replacement (rho : Matrix b b ℂ) : Matrix b b ℂ →ₗ[ℂ] Matrix b b ℂ :=
  fromChoi ((1 : Matrix b b ℂ) ⊗ₖ rho)

theorem replacement_apply (rho X : Matrix b b ℂ) : replacement rho X=X.trace • rho := by
  ext a c
  change (∑ i, ∑ j, X i j*((1 : Matrix b b ℂ) ⊗ₖ rho) (i,a) (j,c))=X.trace*rho a c
  simp [Matrix.kronecker_apply,Matrix.one_apply,apply_ite,Matrix.trace,Matrix.diag,Finset.sum_mul]

/-- Actual finite-word CP minorization derived from the original word-span
condition, not assumed as a mixing hypothesis. delta is fixed by A,r,rho. -/
theorem word_channel_minorization (A : σ → Matrix b b ℂ) (r : ℕ)
    (hs : wordSpan A r=⊤) (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) :
    ∃ delta : ℝ, 0<delta ∧ delta<1 ∧
      ∀ (k : Type*) [Fintype k] [DecidableEq k]
        (X : Matrix (k×b) (k×b) ℂ), X.PosSemidef →
        (amplify (wordChannel A r) X-delta • amplify (replacement rho) X).PosSemidef := by
  obtain ⟨d,hd,hd1,hminor⟩ := pd_minorizes_psd (wordGram A r) ((1 : Matrix b b ℂ) ⊗ₖ rho)
    (wordGram_posDef A r hs) (Matrix.PosSemidef.one.kronecker hrho)
  refine ⟨d,hd,hd1,?_⟩
  intro k _ _ X hX
  apply amplified_relative_order _ _ _ _ X hX
  simpa only [choi_wordChannel,replacement,choi_fromChoi] using hminor

#print axioms pd_minorizes_psd
#print axioms gamma_column_injective
#print axioms wordGram_posDef
#print axioms choi_wordChannel
#print axioms replacement_apply
#print axioms word_channel_minorization
end B22Continuation.MPSWordCPMinorization
