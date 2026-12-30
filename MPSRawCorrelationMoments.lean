import MPSPairDistanceCounting

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 170000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawCorrelationMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSRawPairPlacement B22Continuation.MPSPairDistanceCounting
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSOpenAtLength B22Continuation.MPSRawStrongDuality
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_trace_swap (C A B : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (C*(A*B)).trace.re=(C*(B*A)).trace.re := by
  have he : star (C*(A*B)).trace=(C*(B*A)).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hA.eq,hB.eq,hC.eq,Matrix.trace_mul_comm]
  have hr := congrArg Complex.re he
  simpa only [Complex.star_def,Complex.conj_re] using hr

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem actual_pair_distance (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C.IsHermitian) (hc : traceLeft C=traceRight C) (i j : Fin (n+1-2+1)) :
    (C*(physicalWindow h (n+1) (by omega) i*physicalWindow h (n+1) (by omega) j)).trace.re=
      rawCorrelation h n hn C (Nat.dist i.val j.val) := by
  by_cases hij : i.val≤j.val
  · rw [Nat.dist_eq_sub_of_le hij]
    exact actual_pair_translation h n hn C hc i j hij
  · rw [real_trace_swap C _ _ hC (physicalWindow_psd h hh (n+1) (by omega) i).isHermitian
      (physicalWindow_psd h hh (n+1) (by omega) j).isHermitian,
      Nat.dist_eq_sub_of_le_right (by omega)]
    exact actual_pair_translation h n hn C hc j i (by omega)

theorem correlation_zero (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    rawCorrelation h n hn C 0=
      (C*(physicalWindow h (n+1) (by omega) 0*physicalWindow h (n+1) (by omega) 0)).trace.re := by
  rw [rawCorrelation,dif_pos (show 0<n by omega)]
  rfl

private theorem real_sum {κ : Type*} [Fintype κ] (f : κ → ℂ) :
    (∑ i,f i).re=∑ i,(f i).re := map_sum Complex.reCLM f Finset.univ

/-- Every diagonal, overlap, disjoint and endpoint pair, with its exact
finite multiplicity. No square of the first energy expectation is used. -/
theorem actual_second_moment_count (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C.IsHermitian) (hc : traceLeft C=traceRight C) :
    (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re=
      (n : ℝ)*rawCorrelation h n hn C 0+2*corrWeights (rawCorrelation h n hn C) n := by
  let c := rawCorrelation h n hn C
  have hm : openAt h (n+1) (by omega)*openAt h (n+1) (by omega)=
      ∑ i : Fin (n+1-2+1),∑ j : Fin (n+1-2+1),
        physicalWindow h (n+1) (by omega) i*physicalWindow h (n+1) (by omega) j := by
    rw [openAt_window_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mul_sum]
  have he : (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re=
      ∑ i : Fin (n+1-2+1),∑ j : Fin (n+1-2+1),c (Nat.dist i.val j.val) := by
    rw [hm]
    simp only [Matrix.mul_sum,Matrix.trace_sum,real_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact actual_pair_distance h hh n hn C hC hc i j
  have hs : (∑ i : Fin (n+1-2+1),∑ j : Fin (n+1-2+1),c (Nat.dist i.val j.val))=
      distanceSum c (n+1-2+1) := by
    calc
      _ = ∑ i : Fin (n+1-2+1),∑ j ∈ Finset.range (n+1-2+1),c (Nat.dist i.val j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.sum_range (n:=n+1-2+1) (fun j => c (Nat.dist i.val j))).symm
      _ = _ := (Finset.sum_range (n:=n+1-2+1)
        (fun i => ∑ j ∈ Finset.range (n+1-2+1),c (Nat.dist i j))).symm
  rw [he,hs,show n+1-2+1=n by omega,distance_sum_count]

theorem prefix_anticorrelation (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C.IsHermitian)
    (j : Fin (n+1-2+1)) :
    (C*(physicalWindow h (n+1) (by omega) 0*physicalWindow h (n+1) (by omega) j+
      physicalWindow h (n+1) (by omega) j*physicalWindow h (n+1) (by omega) 0)).trace.re=
        2*rawCorrelation h n hn C j.val := by
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rw [real_trace_swap C (physicalWindow h (n+1) (by omega) j)
    (physicalWindow h (n+1) (by omega) 0) hC
    (physicalWindow_psd h hh (n+1) (by omega) j).isHermitian
    (physicalWindow_psd h hh (n+1) (by omega) 0).isHermitian]
  rw [rawCorrelation,dif_pos (show j.val<n by have:=j.isLt;omega)]
  have hj : (⟨j.val,by have:=j.isLt;omega⟩ : Fin (n+1-2+1))=j := by apply Fin.ext;rfl
  rw [hj]
  ring

theorem actual_cutoff_objective (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C.IsHermitian) :
    (C*cutoffJ h (n+1) (by omega)).trace.re=
      rawCorrelation h n hn C 0+2*(∑ t ∈ Finset.range (n-2),rawCorrelation h n hn C (t+1)) := by
  rw [cutoffJ,Matrix.mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_sum,Matrix.trace_sum,real_sum]
  rw [← correlation_zero h n hn C]
  simp only [prefix_anticorrelation h hh n hn C hC,Fin.val_mk]
  rw [← Finset.mul_sum]
  congr 2
  exact (Finset.sum_range (n:=n-2) (fun t => rawCorrelation h n hn C (t+1))).symm

#print axioms real_trace_swap
#print axioms actual_pair_distance
#print axioms correlation_zero
#print axioms actual_second_moment_count
#print axioms prefix_anticorrelation
#print axioms actual_cutoff_objective
end B22Continuation.MPSRawCorrelationMoments
