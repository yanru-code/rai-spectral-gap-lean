import MPSPeriodicCoboundary

noncomputable section
open Matrix
set_option maxHeartbeats 120000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicTranslationCounts
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPeriodicCoboundary B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSManuscriptBeta B22Continuation.MPSGroundProjection
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Each local translate appears once in the OBC sum, then exactly k+1
times after summing all physical ring positions. -/
theorem periodicSum_openHamiltonian {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (hr : 0<r) (k N : ℕ) (hN : 2≤N) (hfit : r+k≤N) :
    periodicSum (openHamiltonian B k) N hN hfit=(k+1) • periodicSum B N hN (by omega) := by
  rw [openHamiltonian,periodicSum_sum]
  simp_rw [periodicSum_window B hr k _ N hN hfit]
  simp

theorem periodicSum_openAt {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (hr : 0<r) (R N : ℕ) (hR : r≤R) (hN : 2≤N) (hfit : R≤N) :
    periodicSum (openAt B R hR) N hN hfit=(R-r+1) • periodicSum B N hN (by omega) := by
  change periodicSum (castMat (show r+(R-r)=R by omega) (openHamiltonian B (R-r))) N hN hfit=_
  rw [periodicSum_cast,periodicSum_openHamiltonian B hr]

theorem periodicSum_NN (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N) :
    periodicSum h N hN hN=periodicHamiltonian h N hN := by
  unfold periodicSum periodicHamiltonian
  apply Finset.sum_congr rfl
  intro i hi
  simp only [periodicPlacement,blockWindow,window_zero,periodicBond]

theorem periodic_physical_coefficient (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (R N : ℕ) (hR : 2≤R) (hN : 2≤N) (hfit : R≤N) :
    periodicSum (openAt h R hR) N hN hfit=(R-1) • periodicHamiltonian h N hN := by
  rw [periodicSum_openAt h (by omega),periodicSum_NN]
  congr 1
  omega

variable {b : Type*} [Fintype b] [DecidableEq b]

def canonicalPeriodicParent (A : σ → Matrix b b ℂ) (s N : ℕ) (hN : 2≤N) (hs : s≤N) :=
  periodicSum (excitedProjection A s) N hN hs

/-- The canonical range remains s. No two-body replacement or omitted
overlap: the exact multiplicity is R-s+1. -/
theorem periodic_canonical_coefficient (A : σ → Matrix b b ℂ) (s n N : ℕ)
    (hs : 0<s) (hR : s≤n+1) (hN : 2≤N) (hfit : n+1≤N) :
    periodicSum (manuscriptG A s n hR) N hN hfit=
      (n+1-s+1) • canonicalPeriodicParent A s N hN (by omega) := by
  rw [manuscriptG,manuscriptQ_eq,periodicSum_openAt _ hs]
  rfl

#print axioms periodicSum_openHamiltonian
#print axioms periodicSum_openAt
#print axioms periodicSum_NN
#print axioms periodic_physical_coefficient
#print axioms periodic_canonical_coefficient
end B22Continuation.MPSPeriodicTranslationCounts
