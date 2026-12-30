import MPSLocalEnergyCommutator
import MPSQuasilocalFFUniqueness

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSGlobalBondIdentification
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSLocalEnergyCommutator B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSActualOBCCompactLimit B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSOpenAtLength
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem global_transition (n r : ℕ) (hn : n≤r) (O : LocalMat σ n) :
    localToGlobal r (transition n r hn O)=localToGlobal n O := by
  change completionInclusion (localInclusion r (transition n r hn O))=
    completionInclusion (localInclusion n O)
  rw [localInclusion_compatible]

theorem placed_bond_eq_integer_bond (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 1≤n) (i : Fin ((n+n+1)-2+1)) :
    localToGlobal n (physicalWindow h (n+n+1) (by omega) i)=
      bondElement h ((i.val : ℤ)-(n : ℤ)) := by
  let z : ℤ := (i.val : ℤ)-(n : ℤ)
  let b := bondRadius z
  let r := max n b
  have hb : 1≤b := by dsimp [b,bondRadius];omega
  have hz := bondRadius_contains z
  have hi := i.isLt
  have he1 := global_transition n r (le_max_left _ _) (physicalWindow h (n+n+1) (by omega) i)
  have he2 := global_transition b r (le_max_right _ _) (physicalWindow h (b+b+1) (by omega) (bondIndex b z hz))
  rw [transition_physical_window h n r (le_max_left _ _) hn] at he1
  rw [transition_physical_window h b r (le_max_right _ _) hb] at he2
  have idx : (⟨i.val+(r-n),by omega⟩ : Fin ((r+r+1)-2+1))=
      ⟨(bondIndex b z hz).val+(r-b),by have hh:=(bondIndex b z hz).isLt;omega⟩ := by
    apply Fin.ext
    have hrn : n≤r := le_max_left _ _
    have hrb : b≤r := le_max_right _ _
    have hz0 : 0≤z+(b : ℤ) := by dsimp [b];omega
    have hzcast : (((z+(b : ℤ)).toNat : ℕ) : ℤ)=z+(b : ℤ) := Int.toNat_of_nonneg hz0
    change i.val+(r-n)=(z+(b : ℤ)).toNat+(r-b)
    dsimp [z] at hzcast
    omega
  rw [idx] at he1
  exact he1.symm.trans he2

theorem ff_global_energy_zero (q : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hff : IsFF q h) (n : ℕ) : q.functional (localToGlobal n (energy h (n+n+1)))=0 := by
  by_cases hn : 1≤n
  · rw [energy,dif_pos (by omega),openAt_window_sum,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [placed_bond_eq_integer_bond h n hn i]
    exact hff _
  · have hn0 : n=0 := by omega
    subst n
    simp [energy]

set_option pp.fullNames true in
#print axioms global_transition
set_option pp.fullNames true in
#print axioms placed_bond_eq_integer_bond
set_option pp.fullNames true in
#print axioms ff_global_energy_zero
end B22Continuation.MPSGlobalBondIdentification
