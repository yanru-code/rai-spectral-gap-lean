
import MPSOpenAtLength
import MPSBetaOptimization
import MPSProjectionSize

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 400000
namespace B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSOpenAtLength B22Continuation.MPSWordSpan
open B22Continuation.MPSFaithfulDensity B22Continuation.MPSProjectedConsistency
open B22Continuation.MPSBetaOptimization B22Continuation.MPSProjectionSize
open B22Continuation.FiniteFaceBeta B22Continuation.FaceDualReturn
open B22Continuation.QFaceIsometry B22Continuation.PSDTraceSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

def actualG (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1) : HermitianMatrix (Word σ (n+1)) :=
  HermitianMatrix.ofMatrix _ (openAt (excitedProjection A s) (n+1) hR)
    (openAt_psd _ (hermitian_idempotent_psd (excitedProjection_hermitian A s)
      (excitedProjection_idempotent A s)) (n+1) hR).isHermitian

def actualH (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hR : 2 ≤ n+1) : HermitianMatrix (Word σ (n+1)) :=
  HermitianMatrix.ofMatrix _ (openAt h (n+1) hR) (openAt_psd h hh (n+1) hR).isHermitian

def RawPositive (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∃ B : faceSpace (excitedProjection A n),
    (HermitianMatrix.toMatrix _ (H-p • G+coboundaryH B.val)).PosSemidef

def RawZero (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) : Prop :=
  ∃ C ∈ rawFeasible A n G, HermitianMatrix.toMatrix _ H * C = 0

theorem positive_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) :
    PositiveCertificate G H (coefficient A n) ↔ RawPositive A n G H := by
  constructor
  · rintro ⟨p,hp,a,ha⟩
    exact ⟨p,hp,(dual_auxiliary_equivalence A n G H p).mp ⟨a,ha⟩⟩
  · rintro ⟨p,hp,B,hB⟩
    exact ⟨p,hp,(dual_auxiliary_equivalence A n G H p).mpr ⟨B,hB⟩⟩

theorem zero_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) :
    ZeroObstruction (excitedProjection A (n+1)) G H (coefficient A n) ↔ RawZero A n G H := by
  constructor
  · rintro ⟨C,hC,hHC⟩
    exact ⟨HermitianMatrix.toMatrix _ C,(feasibility_equivalence A n G C).mp hC,hHC⟩
  · rintro ⟨C,hC,hHC⟩
    let X := HermitianMatrix.ofMatrix _ C hC.1.isHermitian
    have hX : HermitianMatrix.toMatrix _ X = C := HermitianMatrix.toMatrix_ofMatrix _ _ _
    refine ⟨X,(feasibility_equivalence A n G X).mpr ?_,?_⟩ <;> rwa [hX]

/-- Literal NN H and unweighted fixed-range canonical G, with every face/trace/
annihilation input DERIVED. The faithful weighted density representation is explicit;
the original abstract primitive-state-to-density identification is a separate obligation. -/
theorem actual_beta_dichotomy (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (hR : s ≤ n+1)
    (hsize : Fintype.card b * Fintype.card b < (Fintype.card σ)^(n+1))
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h * density A 2 W).trace = 0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    (RawPositive A n G H ∨ RawZero A n G H) ∧ ¬ (RawPositive A n G H ∧ RawZero A n G H) := by
  dsimp only
  let G := actualG A s n hR
  let H := actualH h hh n (hs.trans hR)
  have hG : HermitianMatrix.toMatrix _ G = openAt (excitedProjection A s) (n+1) hR :=
    HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hH : HermitianMatrix.toMatrix _ H = openAt h (n+1) (hs.trans hR) :=
    HermitianMatrix.toMatrix_ofMatrix _ _ _
  obtain ⟨γ,hγ,hgap⟩ := canonicalAt_lower_bound A s hs hspan (n+1) hR
  have hd := finite_face_beta_dichotomy (excitedProjection A (n+1))
    (excitedProjection_hermitian A (n+1)) (excitedProjection_idempotent A (n+1))
    (excitedProjection_nonzero A (n+1) hsize) G H (coefficient A n)
    (by rw [hG]; exact canonicalAt_on_face A s hs hspan (n+1) hR)
    (by rw [hH]; exact openAt_on_face A h hh W hW hff (n+1) (hs.trans hR))
    (by rw [hH]; exact openAt_psd h hh (n+1) (hs.trans hR)) hγ
    (by rwa [hG]) (coefficient_ground_annihilation A n) (coefficient_trace_zero A n)
  simpa only [positive_equivalence A n G H,zero_equivalence A n G H] using hd

theorem actual_primal_attainment (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (hR : s ≤ n+1)
    (hsize : Fintype.card b * Fintype.card b < (Fintype.card σ)^(n+1))
    (H : HermitianMatrix (Word σ (n+1))) :
    ∃ C ∈ rawFeasible A n (actualG A s n hR), ∀ D ∈ rawFeasible A n (actualG A s n hR),
      (C * HermitianMatrix.toMatrix _ H).trace.re ≤ (D * HermitianMatrix.toMatrix _ H).trace.re := by
  let G := actualG A s n hR
  have hG : HermitianMatrix.toMatrix _ G = openAt (excitedProjection A s) (n+1) hR :=
    HermitianMatrix.toMatrix_ofMatrix _ _ _
  obtain ⟨γ,hγ,hgap⟩ := canonicalAt_lower_bound A s hs hspan (n+1) hR
  obtain ⟨C,hC,hmin⟩ := face_primal_minimizer (excitedProjection A (n+1))
    (excitedProjection_hermitian A (n+1)) (excitedProjection_idempotent A (n+1))
    (excitedProjection_nonzero A (n+1) hsize) G H (coefficient A n)
    hγ (by rwa [hG]) (coefficient_ground_annihilation A n) (coefficient_trace_zero A n)
  refine ⟨HermitianMatrix.toMatrix _ C,(feasibility_equivalence A n G C).mp hC,?_⟩
  intro D hD
  let X := HermitianMatrix.ofMatrix _ D hD.1.isHermitian
  have hX : HermitianMatrix.toMatrix _ X = D := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hXF : X ∈ faceFeasible (excitedProjection A (n+1)) G (coefficient A n) := by
    apply (feasibility_equivalence A n G X).mpr
    rwa [hX]
  have hb := hmin X hXF
  simp only [HermitianMatrix.inner_eq_re_trace_mul,hX] at hb
  rw [Matrix.trace_mul_comm (HermitianMatrix.toMatrix _ H) (HermitianMatrix.toMatrix _ C),
    Matrix.trace_mul_comm (HermitianMatrix.toMatrix _ H) D] at hb
  exact hb

#print axioms positive_equivalence
#print axioms zero_equivalence
#print axioms actual_beta_dichotomy
#print axioms actual_primal_attainment
end B22Continuation.MPSPhysicalBeta
