import MPSSourceCanonicalState
import MPSSourceSpectralNormalization
import MPSSourceBoundaryConvention

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 80000
namespace B22Continuation.MPSUnscaledSourceState
open B22Continuation.MPSWordNesting B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSSourceCanonicalState B22Continuation.MPSSourceSpectralNormalization
open B22Continuation.MPSSourceBoundaryConvention B22Continuation.MPSScalarTensorGeometry
open B22Continuation.MPSManuscriptCoordinates
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

/-- The original matrix-unit definition for an arbitrary spectral scale r.
No bare-state predicate or unproved canonical-state equality is assumed. -/
theorem unscaled_published_MPS_to_canonical
    (omega : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (r : ℝ) (hr : 0<r) (hl : dualTransfer V L=r • L)
    (hRfix : (∑ i,V i*R*(V i)ᴴ)=r • R) (ht : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (sourceBoundary V k))
    (hwords : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      omega.functional (coreEmbedding n (Matrix.single w v 1))=
        ((r : ℂ)⁻¹)^n*(L*wordProduct V w*R*(wordProduct V v)ᴴ).trace) :
    ∃ (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
      (hrho : rho.PosDef) (htr : rho.trace=1)
      (hu : (∑ i,A i*(A i)ᴴ)=1) (hf : dualTransfer A rho=rho),
      omega=canonicalState A rho hrho.posSemidef htr hf hu ∧
      (∃ j : ℕ,∀ m : ℕ,j≤m → Function.Injective (manuscriptMap A m)) := by
  let q : ℝ := (Real.sqrt r)⁻¹
  let C : σ → Matrix b b ℂ := fun i => (q : ℂ) • V i
  obtain ⟨hl',hr'⟩ := normalized_eigen_data V L R r hr hl hRfix
  have hiC : Function.Injective (boundaryMap C k) :=
    injectivity_smul V q (by exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hr))) k
      (source_injectivity_to_boundary V k hinj)
  have hCwords : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      omega.functional (coreEmbedding n (Matrix.single w v 1))=
        (L*wordProduct C w*R*(wordProduct C v)ᴴ).trace := by
    intro n hn w v
    rw [hwords n hn w v]
    exact (normalized_word_coefficient V L R r hr n w v).symm
  obtain ⟨A,rho,hrho,htr,hu,hf,hstate,hdens,hiA⟩ := published_MPS_to_canonical
    omega C L R hL hR hl' hr' ht k hk hiC hCwords
  exact ⟨A,rho,hrho,htr,hu,hf,hstate,hiA⟩

set_option pp.fullNames true in
#print axioms unscaled_published_MPS_to_canonical
end B22Continuation.MPSUnscaledSourceState
