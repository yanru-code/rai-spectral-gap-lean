import MPSManuscriptStrictBeta
import MPSCoreInterfaceEnergyLocalization

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 140000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPaddingTransport
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSManuscriptStrictBeta
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Literal cyclic placement of an r-site local matrix in the physical
Word(N) space; finite N>=r, not a formal infinite tensor product. -/
def periodicPlacement {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : r≤N) (i : Fin N) :=
  (blockWindow B N hfit 0).submatrix (rotateWord N hN i) (rotateWord N hN i)

def periodicSum {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : r≤N) := ∑ i : Fin N,periodicPlacement B N hN hfit i

theorem periodicSum_psd {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (hB : B.PosSemidef) (N : ℕ) (hN : 2≤N) (hfit : r≤N) :
    (periodicSum B N hN hfit).PosSemidef := by
  apply Matrix.posSemidef_sum Finset.univ
  intro i hi
  exact (castMat_psd _ (window_psd hB (N-r) 0)).submatrix (rotateWord N hN i)

/-- Exact physical slack decomposition. The further translation-count
identities and boundary telescoping are separate obligations. -/
theorem periodic_slack_decomposition {b : Type*} [Fintype b] [DecidableEq b]
    (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s≤n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤n+1) (kappa : ℝ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (N : ℕ) (hN : 2≤N) (hfit : n+1≤N) :
    periodicSum (manuscriptSlack A s n hR h h2R kappa Y) N hN hfit=
      periodicSum (MPSOpenAtLength.openAt h (n+1) h2R) N hN hfit-
      (kappa : ℂ) • periodicSum (manuscriptG A s n hR) N hN hfit+
      (periodicSum (embedLeft Y) N hN hfit-periodicSum (embedRight Y) N hN hfit) := by
  ext u v
  simp only [periodicSum,periodicPlacement,manuscriptSlack,blockWindow,
    ← placementHom_apply,← castHom_apply,map_add,map_sub,map_smul,
    Matrix.sum_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum]

/-- Immediately usable on the positive manuscript slack supplied by the
new strict-beta theorem. Does not claim that the boundary sum cancels. -/
theorem positive_certificate_all_periodic_volumes {b : Type*} [Fintype b] [DecidableEq b]
    (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s≤n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤n+1) (kappa : ℝ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hcert : (manuscriptSlack A s n hR h h2R kappa Y).PosSemidef) :
    ∀ (N : ℕ) (hN : 2≤N) (hfit : n+1≤N),
      (periodicSum (manuscriptSlack A s n hR h h2R kappa Y) N hN hfit).PosSemidef := by
  intro N hN hfit
  exact periodicSum_psd _ hcert N hN hfit

#print axioms periodicSum_psd
#print axioms periodic_slack_decomposition
#print axioms positive_certificate_all_periodic_volumes
end B22Continuation.MPSPeriodicCertificatePlacement
