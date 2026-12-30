import MPSPreparedGNSGap
import MPSActualInterfaceCompression
import MPSRawWitnessWhitening

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCoreInterfaceEnergyLocalization
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSCanonicalState
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSOpenAtLength B22Continuation.MPSDisjointPhysicalWindows
open B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSDisjointPadding
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem blockWindow_mul {s N : ℕ} (B C : Matrix (Word σ s) (Word σ s) ℂ)
    (hs : s≤N) (i : Fin (N-s+1)) :
    blockWindow (B*C) N hs i=blockWindow B N hs i*blockWindow C N hs i := by
  simp only [blockWindow,← placementHom_apply,map_mul,castMat_mul]

theorem blockWindow_star {s N : ℕ} (B : Matrix (Word σ s) (Word σ s) ℂ)
    (hs : s≤N) (i : Fin (N-s+1)) :
    blockWindow Bᴴ N hs i=(blockWindow B N hs i)ᴴ := by
  have he := map_star (placementHom s (N-s) i) B
  change placementHom s (N-s) i Bᴴ=(placementHom s (N-s) i B)ᴴ at he
  simp only [blockWindow,← placementHom_apply,he,MPSRawWitnessWhitening.castMat_star]

theorem block_window_nested {s : ℕ} (O : Matrix (Word σ s) (Word σ s) ℂ)
    (k : ℕ) (i : Fin (k+1)) (N : ℕ) (hN : s+k≤N) (q : Fin (N-(s+k)+1)) :
    blockWindow (window O k i) N hN q=
      blockWindow O N (by omega) ⟨i.val+q.val,by have:=i.isLt;have:=q.isLt;omega⟩ := by
  let f : s+(k+(N-(s+k)))=N := by omega
  have hb := congrArg (castMat f) (window_window O k i (N-(s+k)) q)
  rw [castMat_trans] at hb
  conv_rhs at hb => rw [block_cast_window]
  exact hb

theorem canonical_bond_density_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N) (i : Fin (N-2+1)) :
    physicalWindow h N hN i*localDensity A N rho=0 := by
  have hz := excited_density_zero A rho N
  simp only [excitedProjection,Matrix.sub_mul,Matrix.one_mul] at hz
  have hg : groundProjection A N*localDensity A N rho=localDensity A N rho := (sub_eq_zero.mp hz).symm
  calc
    _ = physicalWindow h N hN i*(groundProjection A N*localDensity A N rho) := congrArg _ hg.symm
    _ = 0 := by rw [← Matrix.mul_assoc,physical_local_ground_zero A rho hrho h hh hff N hN i,Matrix.zero_mul]

/-- Exact physical energy localization for any core length and asymmetric
exterior padding. Both nearest interface bonds remain. -/
theorem physical_core_energy (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (hu : (∑ a,A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (k N q : ℕ) (hfit : q+(k+2)≤N) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    let O_N := blockWindow O N (by omega) ⟨q+1,by omega⟩
    let B := window O 2 (1 : Fin 3)
    (localDensity A N rho*(O_Nᴴ*openAt h N (by omega)*O_N)).trace=
      (localDensity A (k+2) rho*(Bᴴ*openAt h (k+2) (by omega)*B)).trace := by
  let D := localDensity A N rho
  let ON := blockWindow O N (by omega) ⟨q+1,by omega⟩
  let B := window O 2 (1 : Fin 3)
  let f : Fin (k+1) → Fin (N-2+1) := fun i => ⟨i.val+q,by have:=i.isLt; omega⟩
  let term : Fin (N-2+1) → ℂ := fun i => (D*(ONᴴ*physicalWindow h N (by omega) i*ON)).trace
  have hout : ∀ i : Fin (N-2+1), i∉Finset.univ.image f → term i=0 := by
    intro i hi
    have hdis : (i.val+2 ≤ q+1) ∨ (q+1+k ≤ i.val) := by
      by_cases hl : i.val < q
      · left; omega
      · by_cases hr : q+k < i.val
        · right; omega
        · exfalso
          apply hi
          refine Finset.mem_image.mpr ⟨⟨i.val-q,by omega⟩,Finset.mem_univ _,?_⟩
          apply Fin.ext; dsimp [f]; omega
    have hc := disjoint_bond_block h O N (by omega) (by omega) ⟨q+1,by omega⟩ i hdis
    have hz := canonical_bond_density_zero A rho hrho h hh hff N (by omega) i
    have hzero : physicalWindow h N (by omega) i*ON*D=0 := by
      change physicalWindow h N (by omega) i*blockWindow O N (by omega) ⟨q+1,by omega⟩*D=0
      rw [hc,Matrix.mul_assoc,hz,Matrix.mul_zero]
    calc
      _ = (physicalWindow h N (by omega) i*ON*D*ONᴴ).trace := by
        simpa only [term,Matrix.mul_assoc] using Matrix.trace_mul_comm (D*ONᴴ) (physicalWindow h N (by omega) i*ON)
      _ = 0 := by rw [hzero,Matrix.zero_mul,Matrix.trace_zero]
  have hsum : (∑ i,term i)=∑ i,term (f i) := by
    calc
      _ = ∑ i ∈ Finset.univ.image f,term i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hnot; exact hout i hnot
      _ = _ := Finset.sum_image (by
        intro i hi t ht he
        apply Fin.ext
        have hv := congrArg Fin.val he
        dsimp [f] at hv
        omega)
  have hblock : blockWindow (openAt h (k+2) (by omega)) N (by omega) ⟨q,by omega⟩=
      ∑ i : Fin (k+1),physicalWindow h N (by omega) (f i) := by
    rw [openAt_window_sum,blockWindow_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact block_physicalWindow h (k+2) N (by omega) (by omega) i ⟨q,by omega⟩
  have hON : blockWindow B N (by omega) ⟨q,by omega⟩=ON := by
    simpa only [B,ON,Fin.val_one,Fin.val_mk,Nat.add_comm] using
      block_window_nested O 2 (1 : Fin 3) N (by omega) ⟨q,by omega⟩
  calc
    _ = ∑ i,term i := by simp only [openAt_window_sum,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,term,D,ON]
    _ = ∑ i,term (f i) := hsum
    _ = (D*(ONᴴ*blockWindow (openAt h (k+2) (by omega)) N (by omega) ⟨q,by omega⟩*ON)).trace := by
      rw [hblock]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,term]
    _ = (D*blockWindow (Bᴴ*openAt h (k+2) (by omega)*B) N (by omega) ⟨q,by omega⟩).trace := by
      rw [blockWindow_mul,blockWindow_mul,blockWindow_star,hON]
    _ = _ := block_expectation A rho hu hf _ N (by omega) ⟨q,by omega⟩

#print axioms blockWindow_mul
#print axioms blockWindow_star
#print axioms block_window_nested
#print axioms canonical_bond_density_zero
#print axioms physical_core_energy
end B22Continuation.MPSCoreInterfaceEnergyLocalization
