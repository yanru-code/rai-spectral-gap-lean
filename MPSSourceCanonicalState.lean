import MPSSourceMatrixUnitFormula
import MPSRepresentationMain

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSSourceCanonicalState
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSSourceConjugation
open B22Continuation.MPSSourceMatrixUnitFormula B22Continuation.MPSGaugeNormalization
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalState
open B22Continuation.MPSUnitaryGauge B22Continuation.MPSPositiveBlockInjectivity
open B22Continuation.MPSManuscriptCoordinates
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

theorem quantumState_ext (q p : QuantumState σ) (hf : q.functional=p.functional) : q=p := by
  cases q
  cases p
  cases hf
  rfl

/-- Published primitive-MPS matrix-unit expectations, not a new state predicate.
All canonical equations, global state equality and injectivity are conclusions. -/
theorem published_MPS_to_canonical
    (q : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hl : dualTransfer V L=L) (hr : (∑ i,V i*R*(V i)ᴴ)=R) (ht : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap V k))
    (hq : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      q.functional (coreEmbedding n (Matrix.single w v 1))=
        (L*wordProduct V w*R*(wordProduct V v)ᴴ).trace) :
    ∃ (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
      (hrho : rho.PosDef) (ht' : rho.trace=1)
      (hu : (∑ i,A i*(A i)ᴴ)=1) (hf : dualTransfer A rho=rho),
      q=canonicalState A rho hrho.posSemidef ht' hf hu ∧
      (∀ n,localDensity A n rho=
        twoBoundaryDensity (fun i => conjugate (V i)) n (conjugate L) (conjugate R)) ∧
      (∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m)) := by
  let C : σ → Matrix b b ℂ := fun i => conjugate (V i)
  obtain ⟨hl',hr',ht'⟩ := conjugate_fixed_points V L R hl hr ht
  obtain ⟨S,T,hST,hTS,hu,hrho,htr,hf,hdens⟩ := canonicalize_faithful_fixed_points
    C (conjugate L) (conjugate R) (conjugate_posDef L hL) (conjugate_posDef R hR) hl' hr' ht'
  let A := gauge C S T
  let rho := Sᴴ*conjugate L*S
  have hinjA : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m) :=
    ⟨k,fun m hm => (manuscript_injective_iff A m).mpr
      (injectivity_gauge C S T hST hTS m
        (positive_block_eventual_injective C k hk (conjugate_injective V k hinj) m hm))⟩
  have hloc : ∀ n O,q.functional (localToGlobal n O)=
      (canonicalState A rho hrho.posSemidef htr hf hu).functional (localToGlobal n O) := by
    intro n O
    have hsrc := source_formula_all_matrices q V L R hL.isHermitian hR.isHermitian hq
      (n+n+1) (by omega) O
    have he : coreEmbedding (n+n+1) O=localToGlobal n O := by
      rw [coreEmbedding_apply]
      have htO := MPSGlobalBondIdentification.global_transition n (n+n+1) (by omega) O
      rw [MPSLocalEnergyCommutator.transition_full_block] at htO
      have hidx : (⟨(n+n+1)-(n+n+1)/2,by omega⟩ :
          Fin ((n+n+1+(n+n+1)+1)-(n+n+1)+1))=
          ⟨(n+n+1)-n,by omega⟩ := by apply Fin.ext;simp;omega
      rw [hidx]
      exact htO
    rw [he] at hsrc
    rw [canonicalState_local,hdens]
    exact hsrc
  have hfun : q.functional=(canonicalState A rho hrho.posSemidef htr hf hu).functional := by
    apply globalState_unique (canonicalFamily A rho hrho.posSemidef htr hf)
      (canonicalFamily_compatible A rho hrho.posSemidef htr hf hu) q.functional
    intro n O
    rw [← globalState_local _ (canonicalFamily_compatible A rho hrho.posSemidef htr hf hu)]
    exact hloc n O
  have hstate : q=canonicalState A rho hrho.posSemidef htr hf hu := quantumState_ext q _ hfun
  exact ⟨A,rho,hrho,htr,hu,hf,hstate,hdens,hinjA⟩

set_option pp.fullNames true in
#print axioms published_MPS_to_canonical
end B22Continuation.MPSSourceCanonicalState
