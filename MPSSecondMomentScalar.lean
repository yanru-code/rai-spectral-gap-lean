import MPSRawCorrelationMoments

noncomputable section
open Finset
set_option maxHeartbeats 130000
set_option autoImplicit false
namespace B22Continuation.MPSSecondMomentScalar
open B22Continuation.MPSPairDistanceCounting

theorem scalar_weight_split (c : ℕ → ℝ) (n : ℕ) (hn : 3≤n) :
    corrWeights c n=(∑ t ∈ range (n-2),((n-1-t : ℕ) : ℝ)*c (t+1))+c (n-1) := by
  let f := fun t => ((n-1-t : ℕ) : ℝ)*c (t+1)
  have he := sum_range_add f (n-2) 2
  rw [show n-2+2=n by omega] at he
  have ht : (∑ j ∈ range 2,f (n-2+j))=c (n-1) := by
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
    change ((n-1-(n-2) : ℕ) : ℝ)*c (n-2+1)+
      ((n-1-(n-2+1) : ℕ) : ℝ)*c (n-2+1+1)=c (n-1)
    rw [show n-1-(n-2)=1 by omega,show n-1-(n-2+1)=0 by omega,
      show n-2+1=n-1 by omega]
    simp
  change (∑ t ∈ range n,f t)=(∑ t ∈ range (n-2),f t)+c (n-1)
  rw [he,ht]

/-- The exact conservative endpoint correction is bounded by four.
The adjacent correlation may be negative; only the disjoint ones are
assumed nonnegative, and each premise is derived in the physical wrapper. -/
theorem full_scalar_second_bound (c : ℕ → ℝ) (n : ℕ) (hn : 3≤n)
    (hfirst : -1≤c 1) (hfar : ∀ t,2≤t → t≤n-2 → 0≤c t) (hlast : c (n-1)≤1) :
    (n : ℝ)*c 0+2*corrWeights c n≤
      (n : ℝ)*(c 0+2*(∑ t ∈ range (n-2),c (t+1)))+4 := by
  have hpoint (t : ℕ) (ht : t ∈ range (n-2)) :
      ((n-1-t : ℕ) : ℝ)*c (t+1)≤(n : ℝ)*c (t+1)+(if t=0 then 1 else 0) := by
    have htn := mem_range.mp ht
    by_cases hz : t=0
    · subst t
      have hcast : ((n-1 : ℕ) : ℝ)=(n : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      simp only [Nat.sub_zero,Nat.zero_add,ite_true]
      rw [hcast]
      nlinarith
    · have hpos := hfar (t+1) (by omega) (by omega)
      have hcoef : ((n-1-t : ℕ) : ℝ)≤(n : ℝ) := by exact_mod_cast (show n-1-t≤n by omega)
      simpa only [if_neg hz,add_zero] using mul_le_mul_of_nonneg_right hcoef hpos
  have hs := sum_le_sum hpoint
  have hone : (∑ t ∈ range (n-2),if t=0 then (1 : ℝ) else 0)=1 := by
    simp [sum_ite_eq',show 0<n-2 by omega]
  rw [sum_add_distrib,← mul_sum,hone] at hs
  rw [scalar_weight_split c n hn]
  nlinarith

#print axioms scalar_weight_split
#print axioms full_scalar_second_bound
end B22Continuation.MPSSecondMomentScalar
