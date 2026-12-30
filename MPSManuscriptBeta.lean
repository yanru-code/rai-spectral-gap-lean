import MPSManuscriptCoordinates

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 400000
namespace B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSOpenAtLength
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSCanonicalState
open B22Continuation.MPSNormalizedBeta B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSRawBounds
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.QFaceIsometry
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

def manuscriptQ (A : σ → Matrix b b ℂ) (n : ℕ) := 1-manuscriptProjection A n
@[simp] theorem manuscriptQ_eq (A : σ → Matrix b b ℂ) (n : ℕ) :
    manuscriptQ A n=excitedProjection A n := by rw [manuscriptQ,manuscriptProjection_eq]; rfl

def manuscriptG (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1) :=
  openAt (manuscriptQ A s) (n+1) hR

def manuscriptFeasible (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1) :
    Set (Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := { C | C.PosSemidef ∧
      C=manuscriptQ A (n+1)*C*manuscriptQ A (n+1) ∧
      (C*manuscriptG A s n hR).trace=1 ∧
      manuscriptQ A n*(traceLeft C-traceRight C)*manuscriptQ A n=0 }

def manuscriptValues (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2 ≤ n+1) : Set ℝ :=
  (fun C => (C*openAt h (n+1) h2R).trace.re) '' manuscriptFeasible A s n hR

theorem manuscript_feasible_eq (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1) :
    manuscriptFeasible A s n hR=rawFeasible A n (actualG A s n hR) := by
  simp only [manuscriptFeasible,rawFeasible,manuscriptG,manuscriptQ_eq,
    actualG,HermitianMatrix.toMatrix_ofMatrix]

theorem manuscript_values_eq (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (h2R : 2 ≤ n+1) :
    manuscriptValues A s n hR h h2R=rawObjectiveImage A n (actualG A s n hR) (actualH h hh n h2R) := by
  rw [manuscriptValues,rawObjectiveImage,manuscript_feasible_eq]
  simp only [actualH,HermitianMatrix.toMatrix_ofMatrix]

def manuscriptSlack (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2 ≤ n+1) (p : ℝ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) :=
  openAt h (n+1) h2R - (p : ℂ) • manuscriptG A s n hR + (embedLeft Y-embedRight Y)

theorem slack_coordinates (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (h2R : 2 ≤ n+1)
    (p : ℝ) (B : faceSpace (excitedProjection A n)) :
    HermitianMatrix.toMatrix _ (actualH h hh n h2R-p • actualG A s n hR+coboundaryH B.val) =
      manuscriptSlack A s n hR h h2R p (HermitianMatrix.toMatrix _ B.val) := by
  simp only [HermitianMatrix.toMatrix_add,HermitianMatrix.toMatrix_sub,HermitianMatrix.toMatrix_smul,
    actualH,actualG,coboundaryH,HermitianMatrix.toMatrix_ofMatrix,manuscriptSlack,manuscriptG,
    manuscriptQ_eq,B22Continuation.MPSGroundProjection.coboundary]

theorem boundary_matrix_exists (A : σ → Matrix b b ℂ) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian)
    (hface : Y=manuscriptQ A n*Y*manuscriptQ A n) :
    ∃ B : faceSpace (excitedProjection A n), HermitianMatrix.toMatrix _ B.val=Y := by
  let X := HermitianMatrix.ofMatrix _ Y hY
  have hX : HermitianMatrix.toMatrix _ X=Y := HermitianMatrix.toMatrix_ofMatrix _ _ _
  refine ⟨⟨X,?_⟩,hX⟩
  change HermitianMatrix.toMatrix _ X=excitedProjection A n*HermitianMatrix.toMatrix _ X*excitedProjection A n
  simpa only [hX,manuscriptQ_eq] using hface

def HasManuscriptBeta (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2 ≤ n+1) : Prop :=
  ∃ (p : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ), Y.IsHermitian ∧
    Y=manuscriptQ A n*Y*manuscriptQ A n ∧
    IsLeast (manuscriptValues A s n hR h h2R) p ∧ sInf (manuscriptValues A s n hR h h2R)=p ∧
    0 ≤ p ∧ (manuscriptSlack A s n hR h h2R p Y).PosSemidef ∧
    ∀ (k : ℝ) (Z : Matrix (Word σ n) (Word σ n) ℂ), Z.IsHermitian →
      Z=manuscriptQ A n*Z*manuscriptQ A n →
      (manuscriptSlack A s n hR h h2R k Z).PosSemidef → k ≤ p

/-- Exact port of the specified right-canonical tensor data in the original
STATEMENT_BASELINE.MPS, including its Gamma coordinates and all raw dual matrices.
No theorem about an unrepresented arbitrary abstract state is asserted. -/
theorem manuscript_beta_at_length (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hinj : ∀ m, s-1 ≤ m → Function.Injective (manuscriptMap A m))
    (hR : s ≤ n+1) (hn : Fintype.card b*Fintype.card b ≤ n)
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) (htrace : rho.trace=1)
    (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : manuscriptExpectation A 2 rho h=0) :
    HasManuscriptBeta A s n hR h (hs.trans hR) := by
  have hi : ∀ m, s-1 ≤ m → Function.Injective (boundaryMap A m) :=
    fun m hm => (manuscript_injective_iff A m).mp (hinj m hm)
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨p,B,hp,hinf,hp0,hcert⟩ := normalized_beta_value A s n hs hi hR hn rho hrho htrace hstationary h hh hne hff'
  let Y := HermitianMatrix.toMatrix _ B.val
  refine ⟨p,Y,HermitianMatrix.toMatrix_isHermitian _ B.val,?_,?_,?_,hp0,?_,?_⟩
  · have hf := B.property
    change Y=excitedProjection A n*Y*excitedProjection A n at hf
    simpa only [manuscriptQ_eq] using hf
  · rw [manuscript_values_eq A s n hR h hh]
    exact hp
  · rw [manuscript_values_eq A s n hR h hh]
    exact hinf
  · rwa [slack_coordinates] at hcert
  · intro k Z hZ hZface hk
    obtain ⟨B',hB'⟩ := boundary_matrix_exists A n Z hZ hZface
    apply dual_bound_at_attained_beta A n (actualG A s n hR) (actualH h hh n (hs.trans hR)) p hp k B'
    rw [slack_coordinates,hB']
    exact hk

theorem manuscript_beta_eventual (A : σ → Matrix b b ℂ)
    (hinj : ∃ ell, ∀ m, ell ≤ m → Function.Injective (manuscriptMap A m))
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) (htrace : rho.trace=1)
    (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : manuscriptExpectation A 2 rho h=0) :
    ∃ s n0 : ℕ, 2 ≤ s ∧ ∀ n, n0 ≤ n → ∃ (hR : s ≤ n+1) (h2R : 2 ≤ n+1),
      HasManuscriptBeta A s n hR h h2R := by
  obtain ⟨ell,hell⟩ := hinj
  let s := ell+2
  refine ⟨s,max s (Fintype.card b*Fintype.card b),by omega,?_⟩
  intro n hn
  have hR : s ≤ n+1 := by omega
  have h2R : 2 ≤ n+1 := by omega
  refine ⟨hR,h2R,?_⟩
  apply manuscript_beta_at_length A s n (by omega) (fun m hm => hell m (by omega))
    hR (by omega) rho hrho htrace hstationary h hh hne hff

#print axioms manuscriptQ_eq
#print axioms manuscript_feasible_eq
#print axioms manuscript_values_eq
#print axioms slack_coordinates
#print axioms boundary_matrix_exists
#print axioms manuscript_beta_at_length
#print axioms manuscript_beta_eventual
end B22Continuation.MPSManuscriptBeta
