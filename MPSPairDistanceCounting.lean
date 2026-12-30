import MPSRawPairPlacement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Dist

noncomputable section
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSPairDistanceCounting
open Finset

def distanceSum (c : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m,∑ j ∈ range m,c (Nat.dist i j)
def corrWeights (c : ℕ → ℝ) (m : ℕ) := ∑ t ∈ range m,((m-1-t : ℕ) : ℝ)*c (t+1)

theorem reflected_tail (c : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m,c (m-i))=∑ t ∈ range m,c (t+1) := by
  calc
    _ = ∑ i ∈ range m,c (m-1-i+1) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      have:=mem_range.mp hi
      omega
    _ = _ := sum_range_reflect (fun t => c (t+1)) m

theorem distance_sum_succ (c : ℕ → ℝ) (m : ℕ) :
    distanceSum c (m+1)=distanceSum c m+2*(∑ t ∈ range m,c (t+1))+c 0 := by
  have hL : (∑ i ∈ range m,c (Nat.dist i m))=∑ i ∈ range m,c (m-i) := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.dist_eq_sub_of_le (le_of_lt (mem_range.mp hi))]
  have hR : (∑ i ∈ range m,c (Nat.dist m i))=∑ i ∈ range m,c (m-i) := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.dist_eq_sub_of_le_right (le_of_lt (mem_range.mp hi))]
  unfold distanceSum
  rw [sum_range_succ]
  simp_rw [sum_range_succ]
  rw [sum_add_distrib,hL,hR,reflected_tail]
  simp only [Nat.dist_self]
  ring

theorem corr_weights_succ (c : ℕ → ℝ) (m : ℕ) :
    corrWeights c (m+1)=corrWeights c m+∑ t ∈ range m,c (t+1) := by
  unfold corrWeights
  rw [sum_range_succ]
  have hz : m+1-1-m=0 := by omega
  simp only [hz,Nat.cast_zero,zero_mul,add_zero]
  calc
    _ = ∑ t ∈ range m,(((m-1-t : ℕ) : ℝ)*c (t+1)+c (t+1)) := by
      apply sum_congr rfl
      intro t ht
      have he : m+1-1-t=(m-1-t)+1 := by have:=mem_range.mp ht;omega
      rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    _ = _ := sum_add_distrib

/-- Exact multiplicities of every diagonal and directed off-diagonal
pair. The final zero-weight term makes m=0 valid as well. -/
theorem distance_sum_count (c : ℕ → ℝ) (m : ℕ) :
    distanceSum c m=(m : ℝ)*c 0+2*corrWeights c m := by
  induction m with
  | zero => simp [distanceSum,corrWeights]
  | succ m ih =>
    rw [distance_sum_succ,ih,corr_weights_succ,Nat.cast_add,Nat.cast_one]
    ring

#print axioms reflected_tail
#print axioms distance_sum_succ
#print axioms corr_weights_succ
#print axioms distance_sum_count
end B22Continuation.MPSPairDistanceCounting
