
import MPSWordSpan
import MPSProjectionSize
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basis

noncomputable section
open Matrix
set_option maxHeartbeats 300000
namespace B22Continuation.MPSInjectivityEquivalence
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSProjectionSize
variable {b : Type*} [Fintype b] [DecidableEq b]

theorem exists_trace_representative (f : Matrix b b ℂ →ₗ[ℂ] ℂ) :
    ∃ B : Matrix b b ℂ, ∀ C, (B*C).trace=f C := by
  let B : Matrix b b ℂ := fun i j => f (Matrix.single j i 1)
  refine ⟨B,fun C => ?_⟩
  refine Matrix.induction_on' (P := fun C => (B*C).trace=f C) C ?_ ?_ ?_
  · simp
  · intro U V hU hV
    simp only [Matrix.mul_add,Matrix.trace_add,map_add,hU,hV]
  · intro i j a
    rw [Matrix.trace_mul_single]
    have he : Matrix.single i j a = a • Matrix.single i j (1 : ℂ) := by simp
    rw [he,map_smul]
    change f (Matrix.single i j 1) * a = a * f (Matrix.single i j 1)
    exact mul_comm _ _

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem wordSpan_of_boundary_injective (A : σ → Matrix b b ℂ) (n : ℕ)
    (hinj : Function.Injective (boundaryMap A n)) : wordSpan A n = ⊤ := by
  by_contra hne
  obtain ⟨f,hf,hker⟩ := (wordSpan A n).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  obtain ⟨B,hB⟩ := exists_trace_representative f
  have hzero : boundaryMap A n B = 0 := by
    apply PiLp.ext
    intro w
    change (B * wordProduct A w).trace = 0
    rw [hB]
    exact hker (Submodule.subset_span (Set.mem_range_self w))
  have hBzero : B=0 := hinj (by rw [map_zero]; exact hzero)
  apply hf
  ext C
  rw [← hB C,hBzero,Matrix.zero_mul,Matrix.trace_zero]
  rfl

theorem boundary_injective_iff_wordSpan (A : σ → Matrix b b ℂ) (n : ℕ) :
    Function.Injective (boundaryMap A n) ↔ wordSpan A n = ⊤ :=
  ⟨wordSpan_of_boundary_injective A n,boundaryMap_injective_of_wordSpan A n⟩

theorem eventually_dimension_inequality (hd : 2 ≤ Fintype.card σ) (n : ℕ)
    (hn : Fintype.card b * Fintype.card b ≤ n) :
    Fintype.card b * Fintype.card b < (Fintype.card σ)^(n+1) := by
  calc
    _ < n+1 := by omega
    _ ≤ 2^(n+1) := (n+1).lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_left hd _

#print axioms exists_trace_representative
#print axioms wordSpan_of_boundary_injective
#print axioms boundary_injective_iff_wordSpan
#print axioms eventually_dimension_inequality
end B22Continuation.MPSInjectivityEquivalence
