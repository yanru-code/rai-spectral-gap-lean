import MPSPeriodicBlockBondSum

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSTruePeriodicDecomposition
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicCoreCoordinates
open B22Continuation.MPSPeriodicBlockBondSum B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSFiniteCorePhysical
open B22Continuation.MPSFiniteOutsideFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem core_with_seam_bond_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    physicalObservable j k (effectiveInput h k)=
      periodicBond h (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩+
        ∑ t : Fin k,periodicBond h (k+(j+2)) (by omega) ⟨t.val,by have:=t.isLt;omega⟩ := by
  rw [effectiveInput,physical_effective_periodic,periodic_open_bond_sum]
  rw [Fin.sum_univ_succ]
  congr 1
  · congr 1
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Fin.val_zero,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · apply Finset.sum_congr rfl
    intro t ht
    congr 1
    apply Fin.ext
    rw [Fin.val_add]
    change (k+(j+2)-1+(t.val+1))%(k+(j+2))=t.val
    rw [show k+(j+2)-1+(t.val+1)=k+(j+2)+t.val by omega,Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show t.val<k+(j+2) by have:=t.isLt;omega)]

theorem suffix_bond_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    outsideInternal h j k=∑ t : Fin (j+1),periodicBond h (k+(j+2)) (by omega)
      ⟨k+t.val,by have:=t.isLt;omega⟩ := by
  rw [outside_internal_periodic,periodic_open_bond_sum]
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.mod_eq_of_lt (by have:=t.isLt;change k+t.val<k+(j+2);omega)

/-- Exact operator identity on the TRUE periodic physical Word space.
Every NN term occurs once, including the last/first seam. This is algebraic
and imposes no FF, positivity, gap, MPS, or ground-uniqueness assumption. -/
theorem true_periodic_decomposition (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    periodicHamiltonian h (k+(j+2)) (by omega)=
      outsideInternal h j k+physicalObservable j k (effectiveInput h k) := by
  rw [core_with_seam_bond_sum,suffix_bond_sum,periodicHamiltonian]
  change (∑ i : Fin ((k+(j+1))+1),periodicBond h (k+(j+2)) (by omega) i)=_
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_add]
  change ((∑ t : Fin k,periodicBond h (k+(j+2)) (by omega) ⟨t.val,by have:=t.isLt;omega⟩)+
      ∑ t : Fin (j+1),periodicBond h (k+(j+2)) (by omega) ⟨k+t.val,by have:=t.isLt;omega⟩)+
        periodicBond h (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩=_
  abel

#print axioms core_with_seam_bond_sum
#print axioms suffix_bond_sum
#print axioms true_periodic_decomposition
end B22Continuation.MPSTruePeriodicDecomposition
