import MPSRawMomentTransport

noncomputable section
open Matrix
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawPairPlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem block_base_cast {r s : ℕ} (e : r=s) (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hs : s≤N) (j : Fin (N-s+1)) :
    blockWindow (castMat e B) N hs j=blockWindow B N (by omega) ⟨j.val,by have:=j.isLt; omega⟩ := by
  cases e
  rfl

/-- Exact local consistency for an arbitrary contiguous observable.
The maximal-width case has one placement and needs no shift. -/
theorem block_pairing_constant {s : ℕ} (B : Matrix (Word σ s) (Word σ s) ℂ)
    (n : ℕ) (hs : s≤n+1) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hc : traceLeft C=traceRight C) (i : Fin (n+1-s+1)) :
    (C*blockWindow B (n+1) hs i).trace=(C*blockWindow B (n+1) hs 0).trace := by
  by_cases he : s=n+1
  · subst s
    have hi : i=0 := by apply Fin.ext;have:=i.isLt;simp only [Fin.val_zero];omega
    subst i
    rfl
  · have hsn : s≤n := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hsn
    let j : Fin (k+2) := ⟨i.val,by have:=i.isLt;omega⟩
    have hw (q : Fin (k+2)) : window B (k+1) q=
        blockWindow B (s+k+1) (by omega) ⟨q.val,by have:=q.isLt;omega⟩ := by
      exact block_cast_window B (show s+(k+1)=s+k+1 by rfl) q
    have hp := full_window_pairing_constant B C hc j
    rw [hw j,hw 0] at hp
    exact hp

theorem nested_physical_window (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (r : ℕ) (hr : 2≤r) (j : Fin (r-2+1)) (N : ℕ) (hfit : r≤N) (q : Fin (N-r+1)) :
    blockWindow (physicalWindow h r hr j) N hfit q=
      physicalWindow h N (by omega) ⟨j.val+q.val,by have:=j.isLt;have:=q.isLt;omega⟩ := by
  rw [physicalWindow,block_base_cast,block_window_nested]
  rfl

def pairDensity (h : Matrix (Word σ 2) (Word σ 2) ℂ) (t : ℕ) :=
  physicalWindow h (t+2) (by omega) 0*physicalWindow h (t+2) (by omega) ⟨t,by omega⟩

theorem pair_density_window (h : Matrix (Word σ 2) (Word σ 2) ℂ) (t N : ℕ)
    (hfit : t+2≤N) (q : Fin (N-(t+2)+1)) :
    blockWindow (pairDensity h t) N hfit q=
      physicalWindow h N (by omega) ⟨q.val,by have:=q.isLt;omega⟩*
        physicalWindow h N (by omega) ⟨t+q.val,by have:=q.isLt;omega⟩ := by
  rw [pairDensity,MPSCoreInterfaceEnergyLocalization.blockWindow_mul,
    nested_physical_window,nested_physical_window]
  simp only [Fin.val_zero,Fin.val_mk,zero_add]

def rawCorrelation (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (t : ℕ) : ℝ :=
  if ht : t<n then
    (C*(physicalWindow h (n+1) (by omega) 0*
      physicalWindow h (n+1) (by omega) ⟨t,by omega⟩)).trace.re else 0

theorem actual_pair_translation (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hc : traceLeft C=traceRight C) (i j : Fin (n+1-2+1)) (hij : i.val≤j.val) :
    (C*(physicalWindow h (n+1) (by omega) i*physicalWindow h (n+1) (by omega) j)).trace.re=
      rawCorrelation h n hn C (j.val-i.val) := by
  let t := j.val-i.val
  have ht : t<n := by dsimp [t];have:=j.isLt;omega
  have hfit : t+2≤n+1 := by omega
  let q : Fin (n+1-(t+2)+1) := ⟨i.val,by dsimp [t];have:=j.isLt;omega⟩
  have hp := block_pairing_constant (pairDensity h t) n hfit C hc q
  rw [pair_density_window,pair_density_window] at hp
  have hj : (⟨t+q.val,by have:=q.isLt;omega⟩ : Fin (n+1-2+1))=j := by
    apply Fin.ext
    dsimp [t,q]
    omega
  have hz : (⟨t+(0 : Fin (n+1-(t+2)+1)).val,by omega⟩ : Fin (n+1-2+1))=⟨t,by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk,Fin.val_zero,Nat.add_zero]
  simp only [hj,hz,Fin.val_zero] at hp
  have hi : (⟨q.val,by have:=q.isLt;omega⟩ : Fin (n+1-2+1))=i := by apply Fin.ext;rfl
  have hzero : (⟨0,by omega⟩ : Fin (n+1-2+1))=0 := rfl
  rw [hi,hzero] at hp
  rw [rawCorrelation,dif_pos ht]
  exact congrArg Complex.re hp

#print axioms block_base_cast
#print axioms block_pairing_constant
#print axioms nested_physical_window
#print axioms pair_density_window
#print axioms actual_pair_translation
end B22Continuation.MPSRawPairPlacement
