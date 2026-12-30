import MPSCanonicalStrictBeta
import MPSManuscriptBeta

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder MatrixOrder RealInnerProductSpace Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSManuscriptStrictBeta
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalStrictBeta B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSInjectivityEquivalence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]
variable (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (s : ℕ) (hs : 2≤s) (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)

include hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl

/-- The original manuscript's COMPLETE attainable image and attained dual,
not a different finite relaxation. Faithfulness of rho is DERIVED. -/
theorem manuscript_eventual_strict_beta :
    ∃ a P : ℕ,∀ p : ℕ,P≤p →
      0<sInf (manuscriptValues A s (s+(a+p)) (by omega) h (by omega)) ∧
      HasManuscriptBeta A s (s+(a+p)) (by omega) h (by omega) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨a,P,hP⟩ := model_eventual_numeric_beta_positive hc A rho hrpd ht hu hf h hh hne hup hff'
    s hs hspan hunique hl
  refine ⟨a,P+Fintype.card b*Fintype.card b,?_⟩
  intro p hp
  constructor
  · rw [manuscript_values_eq A s (s+(a+p)) (by omega) h hh]
    exact hP p (by omega)
  · exact manuscript_beta_at_length A s (s+(a+p)) hs hinj (by omega) (by omega)
      rho hrho ht hf h hh hne hff

/-- Literal finite manuscript certificate, kappa>0 and unrestricted
Hermitian boundary matrix on the original Q-face. -/
theorem manuscript_exists_positive_certificate :
    ∃ (n : ℕ) (hR : s≤n+1) (h2R : 2≤n+1) (kappa : ℝ)
      (Y : Matrix (Word σ n) (Word σ n) ℂ),
      0<kappa ∧ Y.IsHermitian ∧ Y=manuscriptQ A n*Y*manuscriptQ A n ∧
      (manuscriptSlack A s n hR h h2R kappa Y).PosSemidef := by
  obtain ⟨a,P,hP⟩ := manuscript_eventual_strict_beta hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  have hp := hP P le_rfl
  obtain ⟨v,Y,hY,hface,hmin,hinf,hv,hcert,hdual⟩ := hp.2
  have hvpos : 0<v := by have hx:=hp.1; rwa [hinf] at hx
  exact ⟨s+(a+P),by omega,by omega,v,Y,hvpos,hY,hface,hcert⟩

#print axioms manuscript_eventual_strict_beta
#print axioms manuscript_exists_positive_certificate
end B22Continuation.MPSManuscriptStrictBeta
