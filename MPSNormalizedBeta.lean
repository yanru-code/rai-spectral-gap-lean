
import MPSCanonicalState

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 400000
namespace B22Continuation.MPSNormalizedBeta
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSCanonicalDensity B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSCanonicalState B22Continuation.MPSInjectivityEquivalence
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaStrongDual
open B22Continuation.MPSBetaOptimization B22Continuation.MPSProjectedConsistency
open B22Continuation.QFaceIsometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_mul_subsingleton [Subsingleton ι] (M N : Matrix ι ι ℂ) :
    (M*N).trace=M.trace*N.trace := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    letI := hi
    simp [Matrix.trace]
  | inr hn =>
    letI : Unique ι := { default := Classical.choice hn, uniq := fun _ => Subsingleton.elim _ _ }
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem physical_dimension_ge_two (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (htrace : rho.trace=1) (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h * localDensity A 2 rho).trace=0) : 2 ≤ Fintype.card σ := by
  by_contra hd
  letI : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have ht := hff
  rw [trace_mul_subsingleton,localDensity_trace_one A rho htrace hstationary 2,mul_one] at ht
  exact hne (hh.trace_eq_zero_iff.mp ht)

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

/-- All finite beta inputs from normalized canonical tensor data.
Explicit finite-size inequalities merely select a sufficiently large R=n+1.
Original abstract-state canonicalization and infinite-volume arguments remain separate. -/
theorem normalized_beta_value (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hinj : ∀ m, s-1 ≤ m → Function.Injective (boundaryMap A m))
    (hR : s ≤ n+1) (hn : Fintype.card b * Fintype.card b ≤ n)
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) (htrace : rho.trace=1)
    (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h * localDensity A 2 rho).trace=0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    ∃ (p : ℝ) (B : faceSpace (excitedProjection A n)),
      IsLeast (rawObjectiveImage A n G H) p ∧ sInf (rawObjectiveImage A n G H) = p ∧
      0 ≤ p ∧ (HermitianMatrix.toMatrix _ (H-p • G+coboundaryH B.val)).PosSemidef := by
  have hspan : ∀ m, s-1 ≤ m → B22Continuation.MPSWordSpan.wordSpan A m=⊤ :=
    fun m hm => wordSpan_of_boundary_injective A m (hinj m hm)
  have hrpd := stationary_posDef A (s-1) (hspan (s-1) le_rfl) rho hrho htrace hstationary
  have hd := physical_dimension_ge_two A rho htrace hstationary h hh hne hff
  apply actual_beta_value A s n hs hspan hR (eventually_dimension_inequality hd n hn)
    (virtualWeight rho) (virtualWeight_posDef rho hrpd) h hh
  rwa [← localDensity_eq_gram]

theorem normalized_beta_dichotomy (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hinj : ∀ m, s-1 ≤ m → Function.Injective (boundaryMap A m))
    (hR : s ≤ n+1) (hn : Fintype.card b * Fintype.card b ≤ n)
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) (htrace : rho.trace=1)
    (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h * localDensity A 2 rho).trace=0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    (RawPositive A n G H ∨ RawZero A n G H) ∧ ¬ (RawPositive A n G H ∧ RawZero A n G H) := by
  exact canonical_beta A s n hs hinj hR (physical_dimension_ge_two A rho htrace hstationary h hh hne hff)
    hn rho hrho htrace hstationary h hh hff

#print axioms trace_mul_subsingleton
#print axioms physical_dimension_ge_two
#print axioms normalized_beta_value
#print axioms normalized_beta_dichotomy
end B22Continuation.MPSNormalizedBeta
