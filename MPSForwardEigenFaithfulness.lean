import MPSStationaryExists

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace B22Continuation.MPSForwardEigenFaithfulness
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalKernel
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem blocked_forward_eigen (A : σ → Matrix b b ℂ) (R : Matrix b b ℂ) (r : ℝ)
    (he : (∑ i,A i*R*(A i)ᴴ)=r • R) :
    ∀ n, (∑ w : Word σ n,wordProduct A w*R*(wordProduct A w)ᴴ)=(r^n) • R := by
  intro n
  induction n with
  | zero => simp [wordProduct,Word,List.ofFn_zero]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => σ)
    rw [← e.sum_comp (fun w => wordProduct A w*R*(wordProduct A w)ᴴ),Fintype.sum_prod_type]
    change (∑ i,∑ w : Word σ n,wordProduct A (Fin.cons i w)*R*(wordProduct A (Fin.cons i w))ᴴ)=_
    simp only [wordProduct_cons,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hs : ∀ i,(∑ w : Word σ n,A i*(wordProduct A w*(R*((wordProduct A w)ᴴ*(A i)ᴴ))))=
        A i*(∑ w : Word σ n,wordProduct A w*R*(wordProduct A w)ᴴ)*(A i)ᴴ := by
      intro i
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    rw [show (∑ i,∑ w : Word σ n,A i*(wordProduct A w*(R*((wordProduct A w)ᴴ*(A i)ᴴ))))=
      ∑ i,A i*(∑ w : Word σ n,wordProduct A w*R*(wordProduct A w)ᴴ)*(A i)ᴴ from Finset.sum_congr rfl (fun i _ => hs i)]
    rw [ih]
    simp only [Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,he,smul_smul,pow_succ]

theorem forward_eigen_posDef (A : σ → Matrix b b ℂ) (n : ℕ)
    (hspan : wordSpan A n=⊤) (R : Matrix b b ℂ) (hR : R.PosSemidef)
    (htrace : R.trace=1) (r : ℝ) (he : (∑ i,A i*R*(A i)ᴴ)=r • R) : R.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hR.isHermitian
  intro x hx
  have hn : star x ⬝ᵥ (R*ᵥx)≠0 := by
    intro hz
    have hrx := hR.dotProduct_mulVec_zero_iff.mp hz
    let Bs : Word σ n → Matrix b b ℂ := fun w => wordProduct A w*R*(wordProduct A w)ᴴ
    have hBs : ∀ w,(Bs w).PosSemidef := fun w => hR.mul_mul_conjTranspose_same _
    have hxs : ∀ w,Bs w*ᵥx=0 := (psd_sum_kernel_iff Bs hBs x).mp (by
      change (∑ w : Word σ n,wordProduct A w*R*(wordProduct A w)ᴴ)*ᵥx=0
      rw [blocked_forward_eigen A R r he n,Matrix.smul_mulVec,hrx,smul_zero])
    obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
    have hy : R=Yᴴ*Y := by simpa only [Matrix.star_eq_conjTranspose] using hY
    have hw : ∀ w : Word σ n,R*ᵥ((wordProduct A w)ᴴ*ᵥx)=0 := by
      intro w
      have hfact : Bs w=(Y*(wordProduct A w)ᴴ)ᴴ*(Y*(wordProduct A w)ᴴ) := by
        simp only [Bs,hy,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      have hYx : (Y*(wordProduct A w)ᴴ)*ᵥx=0 :=
        (Matrix.conjTranspose_mul_self_mulVec_eq_zero (Y*(wordProduct A w)ᴴ) x).mp (by
          rw [← hfact];exact hxs w)
      rw [hy,Matrix.mulVec_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec,hYx,Matrix.mulVec_zero]
    let f : Matrix b b ℂ →ₗ[ℂ] (b → ℂ) :=
      (Matrix.vecMulBilin ℂ ℂ (star x)).comp (LinearMap.mulRight ℂ R)
    have hf : f=0 := by
      apply LinearMap.ext_on_range (v := fun w : Word σ n => wordProduct A w)
      · exact hspan
      · intro w
        change star x ᵥ* (wordProduct A w*R)=0
        have hs := congrArg star (hw w)
        simpa only [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,hR.isHermitian.eq,
          Matrix.vecMul_vecMul,star_zero] using hs
    obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    have hzero : R=0 := by
      ext j k
      have heq := congrArg (fun g : Matrix b b ℂ →ₗ[ℂ] (b → ℂ) => g (Matrix.single i j 1) k) hf
      have heq' : star (x i)*R j k=0 := by
        simpa [f,Matrix.vecMul,dotProduct,Matrix.mul_apply,Matrix.single,Matrix.of_apply,ite_and] using heq
      exact (mul_eq_zero.mp heq').resolve_left (star_ne_zero.mpr hi)
    exact zero_ne_one (by simpa only [hzero,Matrix.trace_zero] using htrace)
  exact lt_of_le_of_ne (hR.dotProduct_mulVec_nonneg x) hn.symm

set_option pp.fullNames true in
#print axioms blocked_forward_eigen
set_option pp.fullNames true in
#print axioms forward_eigen_posDef
end B22Continuation.MPSForwardEigenFaithfulness
