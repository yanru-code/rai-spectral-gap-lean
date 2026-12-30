import MPSPhysicalGNSOverlap
import Mathlib.Algebra.Group.Fin.Basic

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 100000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Literal cyclic change of physical sites j ↦ i+j (mod N). -/
def rotateWord (N : ℕ) (hN : 2≤N) (i : Fin N) : Equiv.Perm (Word σ N) :=
  letI : NeZero N := ⟨by omega⟩
  Equiv.arrowCongr (Equiv.addLeft i).symm (Equiv.refl σ)

def periodicBond (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) (i : Fin N) :=
  (castMat (show 2+(N-2)=N by omega) (rightPad h (N-2))).submatrix
    (rotateWord N hN i) (rotateWord N hN i)

def periodicHamiltonian (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :=
  ∑ i : Fin N, periodicBond h N hN i

theorem periodicBond_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (hN : 2≤N) (i : Fin N) : (periodicBond h N hN i).PosSemidef :=
  (castMat_psd _ (rightPad_psd hh (N-2))).submatrix _

theorem periodicHamiltonian_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (hN : 2≤N) : (periodicHamiltonian h N hN).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun i _ => periodicBond_psd h hh N hN i)

/-- The FULL zero-energy space, without a rank or uniqueness hypothesis. -/
def periodicZeroSpace (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :=
  LinearMap.ker (periodicHamiltonian h N hN).toEuclideanLin

def periodicZeroProjection (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    Matrix (Word σ N) (Word σ N) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Word σ N) ℂ).toBasis
    (EuclideanSpace.basisFun (Word σ N) ℂ).toBasis (periodicZeroSpace h N hN).starProjection.toLinearMap

theorem periodicZeroProjection_linear (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    (periodicZeroProjection h N hN).toEuclideanLin=(periodicZeroSpace h N hN).starProjection.toLinearMap := by
  exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun (Word σ N) ℂ).toBasis
    (EuclideanSpace.basisFun (Word σ N) ℂ).toBasis _

theorem periodicZeroProjection_hermitian (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    (periodicZeroProjection h N hN).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [periodicZeroProjection_linear]
  exact (periodicZeroSpace h N hN).starProjection_isSymmetric

theorem periodicZeroProjection_idempotent (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    periodicZeroProjection h N hN*periodicZeroProjection h N hN=periodicZeroProjection h N hN := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (_*_)=Matrix.toLpLin 2 2 _
  rw [Matrix.toLpLin_mul 2 2 2]
  change (periodicZeroProjection h N hN).toEuclideanLin ∘ₗ (periodicZeroProjection h N hN).toEuclideanLin=_
  rw [periodicZeroProjection_linear]
  exact (periodicZeroSpace h N hN).isSymmetricProjection_starProjection.isIdempotentElem

theorem periodic_H_zeroProjection (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    periodicHamiltonian h N hN*periodicZeroProjection h N hN=0 := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (_*_)=Matrix.toLpLin 2 2 0
  rw [Matrix.toLpLin_mul 2 2 2,map_zero]
  apply LinearMap.ext
  intro v
  change (periodicHamiltonian h N hN).toEuclideanLin ((periodicZeroProjection h N hN).toEuclideanLin v)=0
  rw [periodicZeroProjection_linear]
  exact (periodicZeroSpace h N hN).starProjection_apply_mem v

#print axioms periodicBond_psd
#print axioms periodicHamiltonian_psd
#print axioms periodicZeroProjection_linear
#print axioms periodicZeroProjection_hermitian
#print axioms periodicZeroProjection_idempotent
#print axioms periodic_H_zeroProjection
end B22Continuation.MPSPeriodicPhysicalOperator
