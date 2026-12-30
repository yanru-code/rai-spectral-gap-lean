import MPSPeriodicCorrelationCounting

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSPeriodicBlockRotation B22Continuation.MPSPeriodicCoboundary
open B22Continuation.MPSPeriodicTranslationCounts B22Continuation.MPSPeriodicPolynomialGeometry
open B22Continuation.MPSPeriodicCorrelationCounting B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPaddingTransport
open B22Continuation.MPSBoundaryTensor
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem periodicPlacement_cast {r t : ℕ} (e : r=t) (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : t≤N) (i : Fin N) :
    periodicPlacement (castMat e B) N hN hfit i=periodicPlacement B N hN (by omega) i := by
  cases e
  rfl

theorem periodicPlacement_add {r : ℕ} (B C : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : r≤N) (i : Fin N) :
    periodicPlacement (B+C) N hN hfit i=periodicPlacement B N hN hfit i+periodicPlacement C N hN hfit i := by
  ext u v
  simp only [periodicPlacement,blockWindow,← placementHom_apply,← castHom_apply,
    map_add,Matrix.submatrix_apply,Matrix.add_apply]

theorem periodicPlacement_sum {r : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ r) (Word σ r) ℂ) (N : ℕ) (hN : 2≤N) (hfit : r≤N) (i : Fin N) :
    periodicPlacement (∑ j,B j) N hN hfit i=∑ j,periodicPlacement (B j) N hN hfit i := by
  ext u v
  simp only [periodicPlacement,blockWindow,← placementHom_apply,← castHom_apply,
    map_sum,Matrix.submatrix_apply,Matrix.sum_apply]

theorem periodic_physicalWindow (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 2≤n) (j : Fin (n-2+1)) (N : ℕ) (hN : 2≤N) (hfit : n≤N) (i : Fin N) :
    periodicPlacement (physicalWindow h n hn j) N hN hfit i=
      periodicBond h N hN (i+⟨j.val,by have:=j.isLt; omega⟩) := by
  rw [physicalWindow,periodicPlacement_cast,
    periodic_internal_window h (n-2) j N hN (by omega) i (by have:=j.isLt; omega)]
  simp only [periodicPlacement,blockWindow,window_zero,periodicBond]

/-- Exactly the original conservative NN density: starts 1 through n-2,
with the endpoint start n-1 omitted. No change of normalization. -/
def cutoffJ (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :=
  let B := physicalWindow h n (by omega) 0
  B*B+∑ j : Fin (n-3),
    (B*physicalWindow h n (by omega) ⟨j.val+1,by have:=j.isLt; omega⟩+
      physicalWindow h n (by omega) ⟨j.val+1,by have:=j.isLt; omega⟩*B)

theorem sum_short_offsets {N : ℕ} [NeZero N] (n : ℕ) (hn : 4≤n) (hfit : n≤N)
    (f : Fin N → Matrix (Word σ N) (Word σ N) ℂ) :
    (∑ r : Fin N,if short (n-2) r then f r else 0)=
      ∑ j : Fin (n-3),f ⟨j.val+1,by have:=j.isLt; omega⟩ := by
  classical
  rw [← Finset.sum_filter (s:=Finset.univ) (short (n-2)) f]
  symm
  refine Finset.sum_bij (fun j _ => (⟨j.val+1,by have:=j.isLt; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j hj
    change (⟨j.val+1,_⟩ : Fin N) ∈ Finset.univ.filter (short (n-2))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change 0<j.val+1 ∧ j.val+1<n-2
    have:=j.isLt
    omega
  · intro a ha b hb he
    apply Fin.ext
    have he' := congrArg Fin.val he
    dsimp at he'
    omega
  · intro r hr
    have hs := (Finset.mem_filter.mp hr).2
    rcases hs with ⟨h0,hs⟩
    refine ⟨⟨r.val-1,by omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · intro j hj
    rfl

theorem cutoffJ_periodic_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 4≤n) (N : ℕ) (hN : 2≤N) (hfit : n≤N) :
    letI : NeZero N := ⟨by omega⟩
    periodicSum (cutoffJ h n hn) N hN hfit=
      correlation (periodicBond h N hN) 0+
      ∑ r : Fin N,if short (n-2) r then
        correlation (periodicBond h N hN) r+correlation (periodicBond h N hN) (-r) else 0 := by
  letI : NeZero N := ⟨by omega⟩
  rw [sum_short_offsets n hn hfit]
  unfold periodicSum
  simp only [cutoffJ,periodicPlacement_add,periodicPlacement_sum,periodicPlacement_mul,
    periodic_physicalWindow]
  have hz : (⟨0,by omega⟩ : Fin N)=0 := rfl
  simp only [Fin.val_zero,hz,add_zero]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [correlation,add_zero]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_add_distrib,correlation_reverse]
    rfl

theorem cutoff_complement_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 4≤n) (N : ℕ) (hvol : 2*n≤N) :
    (periodicHamiltonian h N (by omega)*periodicHamiltonian h N (by omega)-
      periodicSum (cutoffJ h n hn) N (by omega) (by omega)).PosSemidef := by
  letI : NeZero N := ⟨by omega⟩
  rw [cutoffJ_periodic_sum]
  have he := square_partition (periodicBond h N (by omega)) (n-2) (by omega)
  change periodicHamiltonian h N (by omega)*periodicHamiltonian h N (by omega)=_ at he
  rw [he,add_sub_cancel_left]
  exact actual_omitted_sum_psd h hh (by omega) (n-2) (by omega) (by omega)

#print axioms periodicPlacement_cast
#print axioms periodicPlacement_add
#print axioms periodicPlacement_sum
#print axioms periodic_physicalWindow
#print axioms sum_short_offsets
#print axioms cutoffJ_periodic_sum
#print axioms cutoff_complement_psd
end B22Continuation.MPSConservativePeriodicSDP
