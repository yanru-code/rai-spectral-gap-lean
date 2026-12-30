import MPSDisjointPhysicalWindows
import MPSOddPeriodicPlacement

noncomputable section
open Matrix
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSLocalEnergyCommutator
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSDisjointPhysicalWindows
open B22Continuation.MPSPaddingTransport B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSOddPeriodicPlacement B22Continuation.MPSOpenAtLength
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem blockWindow_self {k : ℕ} (O : Matrix (Word σ k) (Word σ k) ℂ) :
    blockWindow O k le_rfl 0=O := by
  unfold blockWindow castMat
  apply eq_of_heq
  apply (cast_heq _ _).trans
  have hz (p : ℕ) (hp : p=0) : HEq (window O p 0) O := by
    subst p
    rfl
  exact hz (k-k) (Nat.sub_self k)

theorem transition_full_block (n r : ℕ) (hn : n≤r) (O : LocalMat σ n) :
    transition n r hn O=blockWindow O (r+r+1) (by omega) ⟨r-n,by omega⟩ := by
  have ht := transition_block O n r hn le_rfl 0
  rw [blockWindow_self] at ht
  simpa only [Fin.val_zero,zero_add] using ht

theorem transition_physical_window (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n r : ℕ) (hn : n≤r) (hn0 : 1≤n)
    (i : Fin ((n+n+1)-2+1)) :
    transition n r hn (physicalWindow h (n+n+1) (by omega) i)=
      physicalWindow h (r+r+1) (by omega) ⟨i.val+(r-n),by have:=i.isLt; omega⟩ := by
  exact transition_block h n r hn (by omega) i

theorem transition_local_energy (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n r : ℕ) (hn : n≤r) (hn0 : 1≤n) :
    transition n r hn (energy h (n+n+1))=
      ∑ i : Fin ((n+n+1)-2+1), physicalWindow h (r+r+1) (by omega) ⟨i.val+(r-n),by have:=i.isLt; omega⟩ := by
  rw [energy,dif_pos (by omega),openAt_window_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => transition_physical_window h n r hn hn0 i)

/-- Exact finite locality: the commutator of the full OBC Hamiltonian
with a fixed centered local O equals the commutator of the local block
INCLUDING both neighbouring interface bonds. -/
theorem open_commutator_localization (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n) :
    let A := transition n r (by omega) O
    let L := transition (n+1) r hn (energy h ((n+1)+(n+1)+1))
    energy h (r+r+1)*A-A*energy h (r+r+1)=L*A-A*L := by
  dsimp only
  let A := transition n r (by omega) O
  let f : Fin (((n+1)+(n+1)+1)-2+1) → Fin ((r+r+1)-2+1) :=
    fun i => ⟨i.val+(r-(n+1)),by have:=i.isLt; omega⟩
  let comm : Fin ((r+r+1)-2+1) → Matrix (Word σ (r+r+1)) (Word σ (r+r+1)) ℂ :=
    fun j => physicalWindow h (r+r+1) (by omega) j*A-A*physicalWindow h (r+r+1) (by omega) j
  have hout : ∀ j : Fin ((r+r+1)-2+1), j∉Finset.univ.image f → comm j=0 := by
    intro j hj
    have hjb := j.isLt
    have hdis : (j.val+2 ≤ r-n) ∨ (r-n+(n+n+1) ≤ j.val) := by
      by_cases hleft : j.val<r-(n+1)
      · left; omega
      · by_cases hright : r-n+(n+n+1)≤j.val
        · exact Or.inr hright
        · exfalso
          let i : Fin (((n+1)+(n+1)+1)-2+1) := ⟨j.val-(r-(n+1)),by omega⟩
          apply hj
          apply Finset.mem_image.mpr
          refine ⟨i,Finset.mem_univ _,?_⟩
          apply Fin.ext
          dsimp [f,i]
          omega
    have hc := disjoint_bond_block h O (r+r+1) (by omega) (by omega) ⟨r-n,by omega⟩ j hdis
    dsimp [comm,A]
    rw [transition_full_block]
    exact sub_eq_zero.mpr hc
  have hsum : (∑ j,comm j)=∑ i,comm (f i) := by
    calc
      _ = ∑ j ∈ Finset.univ.image f,comm j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j hj hnot
        exact hout j hnot
      _ = _ := Finset.sum_image (by
        intro i hi j hj hij
        apply Fin.ext
        have he := congrArg Fin.val hij
        dsimp [f] at he
        omega)
  have hE : energy h (r+r+1)=∑ j : Fin ((r+r+1)-2+1),physicalWindow h (r+r+1) (by omega) j := by
    rw [energy,dif_pos (by omega),openAt_window_sum]
  simp only [hE,transition_local_energy h (n+1) r hn (by omega)]
  simpa only [Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib,comm,f,A] using hsum

#print axioms blockWindow_self
#print axioms transition_full_block
#print axioms transition_physical_window
#print axioms transition_local_energy
#print axioms open_commutator_localization
end B22Continuation.MPSLocalEnergyCommutator
