import MPSRepresentationData

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 80000
namespace B22Continuation.MPSScalarTensorGeometry
open B22Continuation.MPSWordNesting
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem wordProduct_smul (A : σ → Matrix b b ℂ) (c : ℂ) :
    ∀ n (w : Word σ n),wordProduct (fun i => c • A i) w=(c^n) • wordProduct A w := by
  intro n
  induction n with
  | zero => intro w;simp [wordProduct]
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w,wordProduct_cons,wordProduct_cons,ih]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ,mul_comm]

theorem boundaryMap_smul (A : σ → Matrix b b ℂ) (c : ℂ) (n : ℕ) (B : Matrix b b ℂ) :
    boundaryMap (fun i => c • A i) n B=(c^n) • boundaryMap A n B := by
  apply PiLp.ext
  intro w
  change (B*wordProduct (fun i => c • A i) w).trace=(c^n)*(B*wordProduct A w).trace
  rw [wordProduct_smul,Matrix.mul_smul,Matrix.trace_smul]
  rfl

theorem injectivity_smul (A : σ → Matrix b b ℂ) (c : ℂ) (hc : c≠0) (n : ℕ)
    (hinj : Function.Injective (boundaryMap A n)) :
    Function.Injective (boundaryMap (fun i => c • A i) n) := by
  intro B C hBC
  apply hinj
  rw [boundaryMap_smul,boundaryMap_smul] at hBC
  have he := congrArg (fun v => (c^n)⁻¹ • v) hBC
  simpa only [smul_smul,inv_mul_cancel₀ (pow_ne_zero n hc),one_smul] using he

theorem groundSpace_smul (A : σ → Matrix b b ℂ) (c : ℂ) (hc : c≠0) (n : ℕ) :
    groundSpace (fun i => c • A i) n=groundSpace A n := by
  ext v
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨c^n • B,by rw [map_smul,boundaryMap_smul]⟩
  · rintro ⟨B,rfl⟩
    refine ⟨(c^n)⁻¹ • B,?_⟩
    rw [boundaryMap_smul,map_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero n hc),one_smul]

set_option pp.fullNames true in
#print axioms wordProduct_smul
set_option pp.fullNames true in
#print axioms boundaryMap_smul
set_option pp.fullNames true in
#print axioms injectivity_smul
set_option pp.fullNames true in
#print axioms groundSpace_smul
end B22Continuation.MPSScalarTensorGeometry
