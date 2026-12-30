import MPSRepresentationData
import MPSPositiveBlockInjectivity

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSSourceConjugation
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def conjugate (X : Matrix b b ℂ) := X.map (starRingEnd ℂ)

@[simp] theorem conjugate_mul (X Y : Matrix b b ℂ) : conjugate (X*Y)=conjugate X*conjugate Y :=
  Matrix.map_mul
@[simp] theorem conjugate_adjoint (X : Matrix b b ℂ) : conjugate Xᴴ=(conjugate X)ᴴ := by
  ext i j;simp [conjugate,Matrix.conjTranspose_apply]
@[simp] theorem conjugate_conjugate (X : Matrix b b ℂ) : conjugate (conjugate X)=X := by
  ext i j;simp [conjugate]
@[simp] theorem conjugate_trace (X : Matrix b b ℂ) : (conjugate X).trace=star X.trace :=
  (AddMonoidHom.map_trace (starRingEnd ℂ) X).symm
@[simp] theorem conjugate_sum {ι : Type*} [Fintype ι] (X : ι → Matrix b b ℂ) :
    conjugate (∑ i,X i)=∑ i,conjugate (X i) := by
  ext i j;simp [conjugate,Matrix.sum_apply,map_sum]

theorem conjugate_posDef (X : Matrix b b ℂ) (hX : X.PosDef) : (conjugate X).PosDef := by
  have he : conjugate X=Xᵀ := by
    ext i j
    exact congrArg (fun M : Matrix b b ℂ => M j i) hX.isHermitian.eq
  rw [he]
  exact hX.transpose

theorem conjugate_words (V : σ → Matrix b b ℂ) :
    ∀ n (w : Word σ n),wordProduct (fun i => conjugate (V i)) w=conjugate (wordProduct V w) := by
  intro n
  induction n with
  | zero => intro w;simp [wordProduct,conjugate]
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w,wordProduct_cons,wordProduct_cons,ih,conjugate_mul]

theorem conjugate_boundary_trace (V : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix b b ℂ) (w : Word σ n) :
    (B*wordProduct (fun i => conjugate (V i)) w).trace=
      star ((conjugate B*wordProduct V w).trace) := by
  rw [← conjugate_trace,conjugate_mul,conjugate_conjugate,conjugate_words]

theorem conjugate_injective (V : σ → Matrix b b ℂ) (n : ℕ)
    (hi : Function.Injective (boundaryMap V n)) :
    Function.Injective (boundaryMap (fun i => conjugate (V i)) n) := by
  intro B C hBC
  have hc : conjugate B=conjugate C := by
    apply hi
    apply PiLp.ext
    intro w
    have he := congrArg (fun x : EuclideanSpace ℂ (Word σ n) => x w) hBC
    change (B*wordProduct (fun i => conjugate (V i)) w).trace=
      (C*wordProduct (fun i => conjugate (V i)) w).trace at he
    rw [conjugate_boundary_trace,conjugate_boundary_trace] at he
    exact star_injective he
  have hh := congrArg conjugate hc
  simpa only [conjugate_conjugate] using hh

theorem conjugate_fixed_points (V : σ → Matrix b b ℂ) (L R : Matrix b b ℂ)
    (hl : dualTransfer V L=L) (hr : (∑ i,V i*R*(V i)ᴴ)=R)
    (ht : (L*R).trace=1) :
    dualTransfer (fun i => conjugate (V i)) (conjugate L)=conjugate L ∧
    (∑ i,conjugate (V i)*conjugate R*(conjugate (V i))ᴴ)=conjugate R ∧
    (conjugate L*conjugate R).trace=1 := by
  have h1 := congrArg conjugate hl
  have h2 := congrArg conjugate hr
  simp only [dualTransfer,conjugate_sum,conjugate_mul,conjugate_adjoint] at h1 h2
  refine ⟨h1,h2,?_⟩
  rw [← conjugate_mul,conjugate_trace,ht,star_one]

/-- Published matrix-unit expectation convention versus density entries.
The physical observable is unchanged; conjugation is on virtual tensors. -/
theorem source_density_entry (V : σ → Matrix b b ℂ) (L R : Matrix b b ℂ)
    (hL : L.IsHermitian) (hR : R.IsHermitian) (n : ℕ) (w v : Word σ n) :
    twoBoundaryDensity (fun i => conjugate (V i)) n (conjugate L) (conjugate R) v w=
      (L*wordProduct V w*R*(wordProduct V v)ᴴ).trace := by
  simp only [twoBoundaryDensity,conjugate_words,← conjugate_adjoint,← conjugate_mul,conjugate_trace]
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hL.eq,hR.eq]
  simpa only [Matrix.mul_assoc] using
    (Matrix.trace_mul_cycle (wordProduct V w*R) (wordProduct V v)ᴴ L)

set_option pp.fullNames true in
#print axioms conjugate_injective
set_option pp.fullNames true in
#print axioms conjugate_fixed_points
set_option pp.fullNames true in
#print axioms source_density_entry
end B22Continuation.MPSSourceConjugation
