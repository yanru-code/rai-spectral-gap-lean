
import MPSCanonicalDensity
import MPSInjectivityEquivalence
import Mathlib.Data.Matrix.Basis

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 350000
namespace B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalKernel
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def dualTransfer (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) : Matrix b b ℂ :=
  ∑ a, (A a)ᴴ * rho * A a

theorem blocked_stationarity (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hstationary : dualTransfer A rho = rho) :
    ∀ n, (∑ w : Word σ n, (wordProduct A w)ᴴ * rho * wordProduct A w) = rho := by
  intro n
  induction n with
  | zero => simp [wordProduct,Word,List.ofFn_zero]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => σ)
    rw [← e.sum_comp (fun w => (wordProduct A w)ᴴ * rho * wordProduct A w),Fintype.sum_prod_type]
    change (∑ a, ∑ w : Word σ n, (wordProduct A (Fin.cons a w))ᴴ * rho *
      wordProduct A (Fin.cons a w)) = rho
    simp only [wordProduct_cons,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [Finset.sum_comm]
    have heq : ∀ w : Word σ n,
        (∑ a, (wordProduct A w)ᴴ * ((A a)ᴴ * (rho * (A a * wordProduct A w)))) =
        (wordProduct A w)ᴴ * rho * wordProduct A w := by
      intro w
      calc
        _ = (wordProduct A w)ᴴ * (∑ a, (A a)ᴴ * rho * A a) * wordProduct A w := by
          simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        _ = _ := by rw [show (∑ a, (A a)ᴴ * rho * A a)=rho from hstationary]
    simp only [heq]
    exact ih

def rightEvaluation (x : b → ℂ) : Matrix b b ℂ →ₗ[ℂ] (b → ℂ) where
  toFun B := B *ᵥ x
  map_add' B C := Matrix.add_mulVec B C x
  map_smul' c B := Matrix.smul_mulVec c B x

/-- Full word span forces a normalized PSD stationary virtual state to be
strictly positive. Positive definiteness is a CONCLUSION, not an input. -/
theorem stationary_posDef (A : σ → Matrix b b ℂ) (n : ℕ)
    (hspan : wordSpan A n = ⊤) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (htrace : rho.trace=1) (hstationary : dualTransfer A rho=rho) :
    rho.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hrho.isHermitian
  intro x hx
  have hne : star x ⬝ᵥ (rho *ᵥ x) ≠ 0 := by
    intro hz
    have hrx := hrho.dotProduct_mulVec_zero_iff.mp hz
    have hblocked := blocked_stationarity A rho hstationary n
    let Bs : Word σ n → Matrix b b ℂ := fun w => (wordProduct A w)ᴴ * rho * wordProduct A w
    have hBs : ∀ w, (Bs w).PosSemidef := fun w => hrho.conjTranspose_mul_mul_same _
    have hxs : ∀ w, Bs w *ᵥ x=0 := (psd_sum_kernel_iff Bs hBs x).mp (by
      change (∑ w, (wordProduct A w)ᴴ * rho * wordProduct A w) *ᵥ x=0
      rwa [hblocked])
    obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hrho.nonneg
    have hy : rho=Yᴴ*Y := by simpa only [Matrix.star_eq_conjTranspose] using hY
    have hw : ∀ w : Word σ n, rho *ᵥ (wordProduct A w *ᵥ x)=0 := by
      intro w
      have hfact : Bs w=(Y*wordProduct A w)ᴴ*(Y*wordProduct A w) := by
        simp only [Bs,hy,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      have hYx : (Y*wordProduct A w) *ᵥ x=0 :=
        (Matrix.conjTranspose_mul_self_mulVec_eq_zero (Y*wordProduct A w) x).mp (by
          rw [← hfact]; exact hxs w)
      rw [hy,Matrix.mulVec_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec,hYx,Matrix.mulVec_zero]
    let f : Matrix b b ℂ →ₗ[ℂ] (b → ℂ) := (Matrix.mulVecLin rho).comp (rightEvaluation x)
    have hf : f=0 := by
      apply LinearMap.ext_on_range (v := fun w : Word σ n => wordProduct A w)
      · exact hspan
      · exact hw
    obtain ⟨j,hj⟩ : ∃ j, x j≠0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    have hrzero : rho=0 := by
      ext k i
      have he := congrArg (fun g : Matrix b b ℂ →ₗ[ℂ] (b → ℂ) => g (Matrix.single i j 1)) hf
      change rho *ᵥ (Matrix.single i j 1 *ᵥ x)=0 at he
      rw [Matrix.single_mulVec_eq,one_mul,Matrix.mulVec_smul,Matrix.mulVec_single_one] at he
      have hek := congrFun he k
      change x j * rho k i=0 at hek
      exact (mul_eq_zero.mp hek).resolve_left hj
    have : (0 : ℂ)=1 := by simpa only [hrzero,Matrix.trace_zero] using htrace
    exact zero_ne_one this
  exact lt_of_le_of_ne (hrho.dotProduct_mulVec_nonneg x) hne.symm

#print axioms blocked_stationarity
#print axioms stationary_posDef
end B22Continuation.MPSFixedPointFaithfulness
