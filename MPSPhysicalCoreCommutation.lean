import MPSPhysicalBufferAnnihilation

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 550000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalCoreCommutation
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSDisjointPadding
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSActualBufferGeometry B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSPhysicalBufferAnnihilation
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem suffix_physical_commute (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (ell d : ℕ) (hd : 2 ≤ d) (B : Matrix (Word σ ell) (Word σ ell) ℂ)
    (j : Fin (d-2+1)) :
    leftPad B d*physicalWindow h (ell+d) (by omega) ⟨j.val,by omega⟩=
      physicalWindow h (ell+d) (by omega) ⟨j.val,by omega⟩*leftPad B d := by
  have hc := rightPad_leftPad_commute (physicalWindow h d hd j) B
  have he := congrArg (castMat (Nat.add_comm d ell)) hc
  simp only [castMat_mul,castMat_trans] at he
  change castMat (Nat.add_comm d ell) (rightPad (physicalWindow h d hd j) ell)*leftPad B d=
    leftPad B d*castMat (Nat.add_comm d ell) (rightPad (physicalWindow h d hd j) ell) at he
  rw [physicalWindow_prefix_pad,physicalWindow_transport] at he
  exact he.symm

theorem actual_core_term_buffer_commute (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (s a p : ℕ)
    (hell : 2 ≤ s+a) (hsep : 2*(s+a)+2 ≤ s+(a+p)+1)
    (i : Fin (s+(a+p)+1-2+1))
    (hi : s+a ≤ i.val ∧ i.val<s+(a+p)+1-(s+a)-1) :
    physicalWindow h (s+(a+p)+1) (by omega) i*leftBufferQ A s a p=
      leftBufferQ A s a p*physicalWindow h (s+(a+p)+1) (by omega) i ∧
    physicalWindow h (s+(a+p)+1) (by omega) i*rightBufferQ A s a p=
      rightBufferQ A s a p*physicalWindow h (s+(a+p)+1) (by omega) i := by
  constructor
  · let j : Fin (p+1-2+1) := ⟨i.val-(s+a),by omega⟩
    have hc := prefix_physical_commute h (s+a) (p+1) (by omega) (excitedProjection A (s+a)) j
    have he := congrArg (castMat (Nat.add_assoc s a (p+1))) hc
    simp only [castMat_mul] at he
    rw [physicalWindow_transport] at he
    have hi' : (⟨j.val+(s+a),by omega⟩ : Fin (s+(a+p)+1-2+1))=i := by
      apply Fin.ext; dsimp [j]; omega
    rw [hi'] at he
    exact he.symm
  · let j : Fin (p+1-2+1) := ⟨i.val,by omega⟩
    have hc := suffix_physical_commute h (s+a) (p+1) (by omega) (excitedProjection A (s+a)) j
    have he := congrArg (castMat (Nat.add_assoc s a (p+1))) hc
    simp only [castMat_mul] at he
    rw [physicalWindow_transport] at he
    exact he.symm

/-- The central region commutes with the literal joint buffer projection. -/
theorem actual_core_filter_commute (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (s a p : ℕ)
    (hell : 2 ≤ s+a) (hsep : 2*(s+a)+2 ≤ s+(a+p)+1) :
    K0 h (s+a) (s+(a+p)+1) (by omega)*bufferFilter A s a p=
      bufferFilter A s a p*K0 h (s+a) (s+(a+p)+1) (by omega) := by
  have hL : K0 h (s+a) (s+(a+p)+1) (by omega)*leftBufferQ A s a p=
      leftBufferQ A s a p*K0 h (s+a) (s+(a+p)+1) (by omega) := by
    rw [K0,Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (actual_core_term_buffer_commute A h s a p hell hsep i (Finset.mem_filter.mp hi).2).1
  have hR : K0 h (s+a) (s+(a+p)+1) (by omega)*rightBufferQ A s a p=
      rightBufferQ A s a p*K0 h (s+a) (s+(a+p)+1) (by omega) := by
    rw [K0,Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (actual_core_term_buffer_commute A h s a p hell hsep i (Finset.mem_filter.mp hi).2).2
  have hLc : K0 h (s+a) (s+(a+p)+1) (by omega)*(1-leftBufferQ A s a p)=
      (1-leftBufferQ A s a p)*K0 h (s+a) (s+(a+p)+1) (by omega) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hL]
  have hRc : K0 h (s+a) (s+(a+p)+1) (by omega)*(1-rightBufferQ A s a p)=
      (1-rightBufferQ A s a p)*K0 h (s+a) (s+(a+p)+1) (by omega) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hR]
  unfold bufferFilter
  rw [← Matrix.mul_assoc,hLc,Matrix.mul_assoc,hRc,← Matrix.mul_assoc]

#print axioms suffix_physical_commute
#print axioms actual_core_term_buffer_commute
#print axioms actual_core_filter_commute
end B22Continuation.MPSPhysicalCoreCommutation
