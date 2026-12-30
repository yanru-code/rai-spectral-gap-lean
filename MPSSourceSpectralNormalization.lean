import MPSScalarTensorGeometry
import MPSSourceConjugation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSSourceSpectralNormalization
open B22Continuation.MPSWordNesting B22Continuation.MPSScalarTensorGeometry
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSSimilarityGauge
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem sqrt_inverse_factor (r : ℝ) (hr : 0<r) :
    ((((Real.sqrt r)⁻¹ : ℝ) : ℂ)^2)*(r : ℂ)=1 := by
  have hre : (Real.sqrt r)⁻¹^2*r=1 := by
    calc
      _ = (Real.sqrt r)⁻¹^2*(Real.sqrt r)^2 :=
        congrArg (fun x : ℝ => (Real.sqrt r)⁻¹^2*x) (Real.sq_sqrt hr.le).symm
      _ = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr hr)))]
  exact_mod_cast hre

theorem normalized_eigen_data (V : σ → Matrix b b ℂ) (L R : Matrix b b ℂ)
    (r : ℝ) (hr : 0<r) (hl : dualTransfer V L=r • L)
    (hR : (∑ i,V i*R*(V i)ᴴ)=r • R) :
    let C : σ → Matrix b b ℂ := fun i => ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V i)
    dualTransfer C L=L ∧ (∑ i,C i*R*(C i)ᴴ)=R := by
  let q : ℝ := (Real.sqrt r)⁻¹
  let C : σ → Matrix b b ℂ := fun i => (q : ℂ) • V i
  have hs : star (q : ℂ)=(q : ℂ) := by simp
  have h1 : ∀ i,(C i)ᴴ*L*C i=(q : ℂ)^2 • ((V i)ᴴ*L*V i) := by
    intro i
    simp only [C,Matrix.conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have h2 : ∀ i,C i*R*(C i)ᴴ=(q : ℂ)^2 • (V i*R*(V i)ᴴ) := by
    intro i
    simp only [C,Matrix.conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have hq : (q : ℂ)^2*(r : ℂ)=1 := sqrt_inverse_factor r hr
  change dualTransfer C L=L ∧ (∑ i,C i*R*(C i)ᴴ)=R
  constructor
  · change (∑ i,(C i)ᴴ*L*C i)=L
    simp only [h1,← Finset.smul_sum]
    rw [show (∑ i,(V i)ᴴ*L*V i)=r • L from hl]
    ext i j
    change (q : ℂ)^2*((r : ℂ)*L i j)=L i j
    rw [← mul_assoc,hq,one_mul]
  · simp only [h2,← Finset.smul_sum]
    rw [hR]
    ext i j
    change (q : ℂ)^2*((r : ℂ)*R i j)=R i j
    rw [← mul_assoc,hq,one_mul]

/-- Exact normalization of the published matrix-unit coefficient, including
the complete r^(-n) factor; h and the physical word order are unchanged. -/
theorem normalized_word_coefficient (V : σ → Matrix b b ℂ) (L R : Matrix b b ℂ)
    (r : ℝ) (hr : 0<r) (n : ℕ) (w v : Word σ n) :
    let C : σ → Matrix b b ℂ := fun i => ((((Real.sqrt r)⁻¹ : ℝ) : ℂ) • V i)
    (L*wordProduct C w*R*(wordProduct C v)ᴴ).trace=
      ((r : ℂ)⁻¹)^n*(L*wordProduct V w*R*(wordProduct V v)ᴴ).trace := by
  let q : ℝ := (Real.sqrt r)⁻¹
  have hrC : (r : ℂ)≠0 := by exact_mod_cast hr.ne'
  have hq : (q : ℂ)^2=(r : ℂ)⁻¹ := by
    calc
      _ = ((q : ℂ)^2*(r : ℂ))*(r : ℂ)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hrC,mul_one]
      _ = _ := by rw [sqrt_inverse_factor r hr,one_mul]
  have hs : star ((q : ℂ)^n)=(q : ℂ)^n := by simp
  change (L*wordProduct (fun i => (q : ℂ) • V i) w*R*
    (wordProduct (fun i => (q : ℂ) • V i) v)ᴴ).trace=_
  rw [wordProduct_smul,wordProduct_smul,Matrix.conjTranspose_smul,hs]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_smul,smul_eq_mul]
  rw [← mul_pow,← pow_two,hq]

set_option pp.fullNames true in
#print axioms normalized_eigen_data
set_option pp.fullNames true in
#print axioms normalized_word_coefficient
end B22Continuation.MPSSourceSpectralNormalization
