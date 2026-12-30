import MPSPeriodicKernelComparison
import MPSAuxiliaryBlockRigidity

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCanonicalPeriodicSupport
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSLocalParent B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicBlockRotation
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPaddingTransport
open B22Continuation.PSDTraceSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem periodicSum_rotation {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hr : r≤N) (i : Fin N) :
    (periodicSum B N hN hr).submatrix (rotateWord N hN i) (rotateWord N hN i)=periodicSum B N hN hr := by
  letI : NeZero N := ⟨by omega⟩
  have he (j : Fin N) : (periodicPlacement B N hN hr j).submatrix
      (rotateWord N hN i) (rotateWord N hN i)=periodicPlacement B N hN hr (i+j) := by
    ext u v
    simp only [periodicPlacement,Matrix.submatrix_apply,rotateWord_composition]
  calc
    _=∑ j : Fin N,(periodicPlacement B N hN hr j).submatrix (rotateWord N hN i) (rotateWord N hN i) := by
      ext u v
      simp only [periodicSum,Matrix.submatrix_apply,Matrix.sum_apply]
    _=∑ j : Fin N,periodicPlacement B N hN hr (i+j) := by simp only [he]
    _=_ := Equiv.sum_comp (Equiv.addLeft i) (fun j => periodicPlacement B N hN hr j)

theorem periodic_kernel_rotation {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hr : r≤N) (i : Fin N) (v : EuclideanSpace ℂ (Word σ N))
    (hv : periodicSum B N hN hr*ᵥv.ofLp=0) :
    periodicSum B N hN hr*ᵥ(v.ofLp ∘ rotateWord N hN i)=0 := by
  funext w
  have hz := congrFun hv (rotateWord N hN i w)
  change (∑ z,periodicSum B N hN hr (rotateWord N hN i w) z*v z)=0 at hz
  rw [← Equiv.sum_comp (rotateWord N hN i)
    (fun z => periodicSum B N hN hr (rotateWord N hN i w) z*v z)] at hz
  have he (u z : Word σ N) : periodicSum B N hN hr (rotateWord N hN i u) (rotateWord N hN i z)=
      periodicSum B N hN hr u z := congrArg (fun M => M u z) (periodicSum_rotation B N hN hr i)
  simpa only [he,Matrix.mulVec,dotProduct,Function.comp_apply,Pi.zero_apply] using hz

theorem canonical_periodic_ground_support (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (N : ℕ) (hfit : s≤N)
    (v : EuclideanSpace ℂ (Word σ N))
    (hv : periodicSum (excitedProjection A s) N (by omega) hfit*ᵥv.ofLp=0) : v∈groundSpace A N := by
  obtain ⟨k,rfl⟩ : ∃ k,N=s+k := ⟨N-s,by omega⟩
  have hQ : (excitedProjection A s).PosSemidef :=
    hermitian_idempotent_psd (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)
  have hterms : ∀ i : Fin (s+k),periodicPlacement (excitedProjection A s) (s+k) (by omega) hfit i*ᵥv.ofLp=0 :=
    (psd_sum_kernel_iff _ (fun i => (castMat_psd _ (window_psd hQ ((s+k)-s) 0)).submatrix _) v.ofLp).mp hv
  have hw (j : Fin (k+1)) : window (excitedProjection A s) k j*ᵥv.ofLp=0 := by
    have hz := hterms ⟨j.val,by have:=j.isLt;omega⟩
    rw [periodicPlacement,rotated_prefix_block] at hz
    · have he := block_cast_window (excitedProjection A s) (show s+k=s+k from rfl) j
      change window (excitedProjection A s) k j=blockWindow (excitedProjection A s) (s+k) (by omega) ⟨j.val,by have:=j.isLt;omega⟩ at he
      rw [← he] at hz
      exact hz
    · simp only [Fin.val_mk]
      have:=j.isLt;omega
  apply (canonicalParent_kernel A s hs hspan k v).mp
  change (∑ j : Fin (k+1),window (excitedProjection A s) k j)*ᵥv.ofLp=0
  simp only [Matrix.sum_mulVec,hw,Finset.sum_const_zero]

theorem canonical_periodic_rotated_support (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (N : ℕ) (hfit : s≤N)
    (v : EuclideanSpace ℂ (Word σ N))
    (hv : periodicSum (excitedProjection A s) N (by omega) hfit*ᵥv.ofLp=0) (i : Fin N) :
    WithLp.toLp 2 (v.ofLp ∘ rotateWord N (by omega) i)∈groundSpace A N := by
  apply canonical_periodic_ground_support A s hs hspan N hfit
  exact periodic_kernel_rotation _ N (by omega) hfit i v hv

#print axioms periodicSum_rotation
#print axioms periodic_kernel_rotation
#print axioms canonical_periodic_ground_support
#print axioms canonical_periodic_rotated_support
end B22Continuation.MPSCanonicalPeriodicSupport
