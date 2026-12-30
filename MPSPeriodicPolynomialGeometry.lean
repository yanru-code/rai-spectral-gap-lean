import MPSPhysicalCanonicalComparison
import MPSPhysicalWindowLocalization
import MPSPeriodicOBCRestriction

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicPolynomialGeometry
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSPeriodicBlockRotation B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPhysicalWindowLocalization B22Continuation.MPSPeriodicOBCRestriction
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPaddingTransport
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem blockWindow_mul {r : ℕ} (B C : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hr : r≤N) (j : Fin (N-r+1)) :
    blockWindow (B*C) N hr j=blockWindow B N hr j*blockWindow C N hr j := by
  simp only [blockWindow,← placementHom_apply,← castHom_apply,map_mul]

theorem periodicPlacement_mul {r : ℕ} (B C : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hr : r≤N) (i : Fin N) :
    periodicPlacement (B*C) N hN hr i=
      periodicPlacement B N hN hr i*periodicPlacement C N hN hr i := by
  unfold periodicPlacement
  rw [blockWindow_mul,Matrix.submatrix_mul_equiv]

theorem periodicBond_rotate (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (i j : Fin N) :
    (periodicBond h N hN j).submatrix (rotateWord N hN i) (rotateWord N hN i)=
      periodicBond h N hN (i+j) := by
  ext u v
  simp only [periodicBond,Matrix.submatrix_apply,rotateWord_composition]

/-- Exact positivity of each omitted directed pair, including its true
cyclic placement. Distance at least two in both directions is essential. -/
theorem separated_periodic_product_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (N : ℕ) (hN : 2≤N) (r : ℕ) (hr : 2≤r) (hfit : r+2≤N)
    (i : Fin N) :
    (periodicBond h N hN i*periodicBond h N hN (i+⟨r,by omega⟩)).PosSemidef := by
  letI : NeZero N := ⟨by omega⟩
  let j : Fin (N-2+1) := ⟨r,by omega⟩
  have hz : periodicBond h N hN (0 : Fin N)=physicalWindow h N hN 0 :=
    periodicBond_eq_window h N hN 0
  have hj : periodicBond h N hN ⟨r,by omega⟩=physicalWindow h N hN j :=
    periodicBond_eq_window h N hN j
  have hc := prefix_physical_commute h 2 (N-2) (by omega) h ⟨r-2,by omega⟩
  have hct := congrArg (castMat (show 2+(N-2)=N by omega)) hc
  simp only [← castHom_apply] at hct
  simp only [map_mul,castHom_apply] at hct
  have hpref : castMat (show 2+(N-2)=N by omega) (rightPad h (N-2))=
      physicalWindow h N hN 0 := by simp only [physicalWindow,window_zero]
  have hwin : castMat (show 2+(N-2)=N by omega)
      (physicalWindow h (2+(N-2)) (by omega) ⟨(r-2)+2,by omega⟩)=
      physicalWindow h N hN j := by
    rw [physicalWindow_transport]
    congr 1
    apply Fin.ext
    dsimp [j]
    omega
  rw [hpref,hwin] at hct
  have hcomm : Commute (periodicBond h N hN 0) (periodicBond h N hN ⟨r,by omega⟩) := by
    change _=_
    rwa [hz,hj]
  have hpos := Matrix.nonneg_iff_posSemidef.mp
    (hcomm.mul_nonneg (periodicBond_psd h hh N hN 0).nonneg
      (periodicBond_psd h hh N hN ⟨r,by omega⟩).nonneg)
  have hrot := hpos.submatrix (rotateWord N hN i)
  rw [← Matrix.submatrix_mul_equiv (periodicBond h N hN 0)
    (periodicBond h N hN ⟨r,by omega⟩) (rotateWord N hN i)
    (rotateWord N hN i) (rotateWord N hN i),
    periodicBond_rotate,periodicBond_rotate,add_zero] at hrot
  exact hrot

#print axioms blockWindow_mul
#print axioms periodicPlacement_mul
#print axioms periodicBond_rotate
#print axioms separated_periodic_product_psd
end B22Continuation.MPSPeriodicPolynomialGeometry
