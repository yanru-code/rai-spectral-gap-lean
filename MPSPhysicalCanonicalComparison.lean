import MPSPeriodicTranslationCounts

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPhysicalCanonicalComparison
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor B22Continuation.MPSWordSpan
open B22Continuation.MPSPeriodicCertificatePlacement B22Continuation.MPSPeriodicCoboundary
open B22Continuation.MPSPeriodicTranslationCounts B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSManuscriptBeta B22Continuation.MPSManuscriptStrictBeta
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable [Fintype b] [DecidableEq b]

/-- The literal periodic sum of the original local slack, with both exact
overlap multiplicities and the operator coboundary fully eliminated. -/
theorem periodic_slack_exact (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2≤s)
    (hR : s≤n+1) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤n+1)
    (kappa : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : n+1≤N) :
    periodicSum (manuscriptSlack A s n hR h h2R kappa Y) N hN hfit=
      (n : ℝ) • periodicHamiltonian h N hN-
        (kappa*(n+1-s+1 : ℕ) : ℝ) • canonicalPeriodicParent A s N hN (by omega) := by
  rw [periodic_slack_decomposition,← periodicSum_sub,
    periodic_coboundary_zero Y (by omega),add_zero,
    periodic_physical_coefficient,periodic_canonical_coefficient A s n N (by omega)]
  have hn : n+1-1=n := by omega
  rw [hn,← Nat.cast_smul_eq_nsmul ℝ n,
    ← Nat.cast_smul_eq_nsmul ℝ (n+1-s+1)]
  congr 1
  ext u v
  simp [Matrix.smul_apply,Complex.real_smul,mul_assoc]

/-- One fixed positive finite manuscript certificate gives a single
positive comparison constant for every fitting physical periodic volume.
No uniform lower bound in the certificate length is used. -/
theorem certificate_comparison (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2≤s)
    (hR : s≤n+1) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤n+1)
    (kappa : ℝ) (hkappa : 0<kappa) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hcert : (manuscriptSlack A s n hR h h2R kappa Y).PosSemidef) :
    0<kappa*(n+1-s+1 : ℕ)/(n : ℝ) ∧
    ∀ (N : ℕ) (hN : 2≤N) (hfit : n+1≤N),
      (periodicHamiltonian h N hN-
        (kappa*(n+1-s+1 : ℕ)/(n : ℝ)) •
          canonicalPeriodicParent A s N hN (by omega)).PosSemidef := by
  have hn : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hq : (0 : ℝ)<(n+1-s+1 : ℕ) := by positivity
  refine ⟨div_pos (mul_pos hkappa hq) hn,?_⟩
  intro N hN hfit
  have hp := positive_certificate_all_periodic_volumes A s n hR h h2R kappa Y hcert N hN hfit
  rw [periodic_slack_exact A s n hs] at hp
  have hp' := hp.smul (inv_nonneg.mpr (le_of_lt hn))
  simpa only [smul_sub,smul_smul,inv_mul_cancel₀ (ne_of_gt hn),one_smul,
    ← div_eq_inv_mul] using hp'

variable (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0)
    (s : ℕ) (hs : 2≤s) (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)
include hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl

/-- Actual model instantiation, using the already verified strict-beta
certificate. R and c_h are chosen before the volume N. -/
theorem manuscript_fixed_comparison :
    ∃ (R : ℕ) (hR : s≤R) (c : ℝ),0<c ∧
      ∀ (N : ℕ) (hN : 2≤N) (hfit : R≤N),
        (periodicHamiltonian h N hN-c • canonicalPeriodicParent A s N hN (by omega)).PosSemidef := by
  obtain ⟨n,hR,h2R,kappa,Y,hkappa,_,_,hcert⟩ :=
    manuscript_exists_positive_certificate hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨hpos,hcomp⟩ := certificate_comparison A s n hs hR h h2R kappa hkappa Y hcert
  exact ⟨n+1,hR,_,hpos,hcomp⟩

#print axioms periodic_slack_exact
#print axioms certificate_comparison
#print axioms manuscript_fixed_comparison
end B22Continuation.MPSPhysicalCanonicalComparison
