
import MPSWordNesting
import Mathlib.LinearAlgebra.Span.Basic

/-! Finite word-span tools for the actual MPS tensor. No normalization/gauge
assumption is added. The trace-pairing strategy is also used in TNLean,
IntersectionProperty.lean at commit cea806066722e1326da5f595a78e848f20f52a53
(Apache-2.0). This module imports only the previously checked local MPS model. -/
noncomputable section
open Matrix
namespace B22Continuation.MPSWordSpan
open B22Continuation.MPSWordNesting
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def wordSpan (A : σ → Matrix b b ℂ) (n : ℕ) : Submodule ℂ (Matrix b b ℂ) :=
  Submodule.span ℂ (Set.range (fun w : Word σ n => wordProduct A w))

theorem boundaryMap_injective_of_wordSpan (A : σ → Matrix b b ℂ) (n : ℕ)
    (hspan : wordSpan A n = ⊤) : Function.Injective (boundaryMap A n) := by
  intro B C hBC
  have hf : (Matrix.traceLinearMap b ℂ ℂ).comp (LinearMap.mulLeft ℂ B) =
      (Matrix.traceLinearMap b ℂ ℂ).comp (LinearMap.mulLeft ℂ C) := by
    apply LinearMap.ext_on_range (v := fun w : Word σ n => wordProduct A w)
    · exact hspan
    · intro w
      exact congrArg (fun v : EuclideanSpace ℂ (Word σ n) => v w) hBC
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro M
  exact congrArg (fun f : Matrix b b ℂ →ₗ[ℂ] ℂ => f M) hf

def lastFactorMap (A : σ → Matrix b b ℂ) : (σ → Matrix b b ℂ) →ₗ[ℂ] Matrix b b ℂ where
  toFun R := ∑ j, R j * A j
  map_add' R S := by simp [Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c R := by simp [Matrix.smul_mul,Finset.smul_sum]

/-- Full span at any positive block length supplies a matrix-valued one-sided
inverse. No one-site injectivity, canonical gauge or positive fixed point is assumed. -/
theorem exists_one_sided_inverse (A : σ → Matrix b b ℂ) (k : ℕ)
    (hspan : wordSpan A (k+1) = ⊤) : ∃ R : σ → Matrix b b ℂ, ∑ j, R j * A j = 1 := by
  have hw : ∀ w : Word σ (k+1), wordProduct A w ∈ (lastFactorMap A).range := by
    intro w
    refine ⟨fun j => if j = w (Fin.last k) then wordProduct A (Fin.init w) else 0,?_⟩
    change (∑ j, (if j = w (Fin.last k) then wordProduct A (Fin.init w) else 0) * A j) = wordProduct A w
    simp only [ite_mul,Matrix.zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa only [Fin.snoc_init_self] using (wordProduct_snoc A (Fin.init w) (w (Fin.last k))).symm
  have hs : wordSpan A (k+1) ≤ (lastFactorMap A).range := by
    apply Submodule.span_le.mpr
    rintro M ⟨w,rfl⟩
    exact hw w
  have hi : (1 : Matrix b b ℂ) ∈ wordSpan A (k+1) := by rw [hspan]; trivial
  exact hs hi

#print axioms boundaryMap_injective_of_wordSpan
#print axioms exists_one_sided_inverse
end B22Continuation.MPSWordSpan
