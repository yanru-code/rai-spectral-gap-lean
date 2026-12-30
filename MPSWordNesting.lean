
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open Matrix
namespace B22Continuation.MPSWordNesting
variable {σ b : Type*} [Fintype b] [DecidableEq b]
abbrev Word (σ : Type*) (n : ℕ) := Fin n → σ

def wordProduct (A : σ → Matrix b b ℂ) {n : ℕ} (w : Word σ n) : Matrix b b ℂ :=
  (List.ofFn (fun i => A (w i))).prod

theorem wordProduct_cons (A : σ → Matrix b b ℂ) {n : ℕ} (a : σ) (w : Word σ n) :
    wordProduct A (Fin.cons a w) = A a * wordProduct A w := by
  unfold wordProduct
  rw [List.ofFn_succ]
  simp

theorem wordProduct_snoc (A : σ → Matrix b b ℂ) {n : ℕ} (w : Word σ n) (a : σ) :
    wordProduct A (Fin.snoc w a) = wordProduct A w * A a := by
  unfold wordProduct
  rw [List.ofFn_succ']
  simp

variable [Fintype σ] [DecidableEq σ]
def boundaryMap (A : σ → Matrix b b ℂ) (n : ℕ) :
    Matrix b b ℂ →ₗ[ℂ] EuclideanSpace ℂ (Word σ n) where
  toFun B := WithLp.toLp 2 (fun w => (B * wordProduct A w).trace)
  map_add' B C := by apply PiLp.ext; intro w; simp [Matrix.add_mul,Matrix.trace_add]
  map_smul' c B := by apply PiLp.ext; intro w; simp [Matrix.smul_mul,Matrix.trace_smul]

def groundSpace (A : σ → Matrix b b ℂ) (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Word σ n)) := LinearMap.range (boundaryMap A n)

def leftSlice {n : ℕ} (a : σ) (v : EuclideanSpace ℂ (Word σ (n+1))) :
    EuclideanSpace ℂ (Word σ n) := WithLp.toLp 2 (fun w => v (Fin.cons a w))
def rightSlice {n : ℕ} (a : σ) (v : EuclideanSpace ℂ (Word σ (n+1))) :
    EuclideanSpace ℂ (Word σ n) := WithLp.toLp 2 (fun w => v (Fin.snoc w a))

theorem leftSlice_boundary (A : σ → Matrix b b ℂ) (n : ℕ) (B : Matrix b b ℂ) (a : σ) :
    leftSlice a (boundaryMap A (n+1) B) = boundaryMap A n (B * A a) := by
  apply PiLp.ext
  intro w
  change (B * wordProduct A (Fin.cons a w)).trace = ((B * A a) * wordProduct A w).trace
  rw [wordProduct_cons,Matrix.mul_assoc]

theorem rightSlice_boundary (A : σ → Matrix b b ℂ) (n : ℕ) (B : Matrix b b ℂ) (a : σ) :
    rightSlice a (boundaryMap A (n+1) B) = boundaryMap A n (A a * B) := by
  apply PiLp.ext
  intro w
  change (B * wordProduct A (Fin.snoc w a)).trace = ((A a * B) * wordProduct A w).trace
  rw [wordProduct_snoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]

theorem left_nesting (A : σ → Matrix b b ℂ) (n : ℕ)
    {v : EuclideanSpace ℂ (Word σ (n+1))} (hv : v ∈ groundSpace A (n+1)) (a : σ) :
    leftSlice a v ∈ groundSpace A n := by
  obtain ⟨B,rfl⟩ := hv
  exact ⟨B * A a,(leftSlice_boundary A n B a).symm⟩

theorem right_nesting (A : σ → Matrix b b ℂ) (n : ℕ)
    {v : EuclideanSpace ℂ (Word σ (n+1))} (hv : v ∈ groundSpace A (n+1)) (a : σ) :
    rightSlice a v ∈ groundSpace A n := by
  obtain ⟨B,rfl⟩ := hv
  exact ⟨A a * B,(rightSlice_boundary A n B a).symm⟩

#print axioms wordProduct_cons
#print axioms wordProduct_snoc
#print axioms leftSlice_boundary
#print axioms rightSlice_boundary
#print axioms left_nesting
#print axioms right_nesting
end B22Continuation.MPSWordNesting
