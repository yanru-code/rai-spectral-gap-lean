import MPSNoUnboundedRawZero
import MPSNormalizedBeta
import MPSRawBounds

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder MatrixOrder RealInnerProductSpace Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCanonicalStrictBeta
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSNoUnboundedRawZero B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength
open B22Continuation.MPSNormalizedBeta B22Continuation.MPSRawBounds
open B22Continuation.QFaceIsometry B22Continuation.MPSGroundProjection
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ×θ)) := PiLp.innerProductSpace (𝕜:=ℝ) (fun _ : θ×θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
    Submodule.innerProductSpace (𝕜:=ℝ) (E:=EuclideanSpace ℂ (θ×θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
    Submodule.innerProductSpace (𝕜:=ℝ) (E:=HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

variable (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)

include hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl

/-- Reuses the original normalized finite dichotomy; only enlarges the
eventual threshold to its ALREADY PROVED finite-size input. -/
theorem model_eventual_strict_beta_certificate :
    ∃ a P : ℕ,∀ p : ℕ,P≤p →
      RawPositive A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
        (actualH h hh (s+(a+p)) (by omega)) := by
  obtain ⟨a,P,hP⟩ := model_eventual_no_raw_zero hc A rho hrho ht hu hf h hh hup hff s hs hspan hunique hl
  refine ⟨a,P+Fintype.card b*Fintype.card b,?_⟩
  intro p hp
  have hinj := fun m hm => boundaryMap_injective_of_wordSpan A m (hspan m hm)
  have hd := normalized_beta_dichotomy A s (s+(a+p)) hs hinj (by omega) (by omega)
    rho hrho.posSemidef ht hf h hh hne hff
  exact hd.1.resolve_right (hP p (by omega))

/-- Strict positivity of the ACTUAL real optimization value, including
attainment, not merely beta>=0 or an assumed dual certificate. -/
theorem model_eventual_numeric_beta_positive :
    ∃ a P : ℕ,∀ p : ℕ,P≤p →
      0<sInf (rawObjectiveImage A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
        (actualH h hh (s+(a+p)) (by omega))) := by
  obtain ⟨a,P,hP⟩ := model_eventual_strict_beta_certificate hc A rho hrho ht hu hf h hh hne hup hff s hs hspan hunique hl
  refine ⟨a,P+Fintype.card b*Fintype.card b,?_⟩
  intro p hp
  let n := s+(a+p)
  let G := actualG A s n (by dsimp [n]; omega)
  let H := actualH h hh n (by dsimp [n]; omega)
  have hinj := fun m hm => boundaryMap_injective_of_wordSpan A m (hspan m hm)
  obtain ⟨v,B,hmin,hvalue,hv,hcert⟩ := normalized_beta_value A s n hs hinj
    (by dsimp [n]; omega) (by dsimp [n]; omega) rho hrho.posSemidef ht hf h hh hne hff
  have hpos := hP p (by omega)
  change RawPositive A n G H at hpos
  obtain ⟨kappa,hkappa,D,hD⟩ := hpos
  obtain ⟨C,hC,hCv⟩ := hmin.1
  have hweak := raw_weak_duality A n G H kappa D hD C hC
  change (C*HermitianMatrix.toMatrix _ H).trace.re=v at hCv
  rw [hCv] at hweak
  change 0<sInf (rawObjectiveImage A n G H)
  change sInf (rawObjectiveImage A n G H)=v at hvalue
  rw [hvalue]
  exact hkappa.trans_le hweak

#print axioms model_eventual_strict_beta_certificate
#print axioms model_eventual_numeric_beta_positive
end B22Continuation.MPSCanonicalStrictBeta
