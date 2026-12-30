import MPSQuasilocalState

noncomputable section
open Matrix SemidefiniteProgram UniformSpace Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSLocalStateFunctionals B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSQuasilocalState B22Continuation.MPSCenteredDensityCompactness
open B22Continuation.MPSOBCDensityFamily B22Continuation.MPSActualOBCCompactLimit
open B22Continuation.MPSOBCMarginalFF B22Continuation.MPSOpenAtLength
open B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

/-- An actual continuous normalized positive functional on the actual C* completion. -/
structure QuantumState (σ : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ] where
  functional : QuasiLocal σ →L[ℂ] ℂ
  normalized : functional 1=1
  positive : ∀ x, 0≤functional (star x*x)

def fromFamily (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) : QuantumState σ :=
  ⟨globalState F hF,globalState_normalized F hF,globalState_positive F hF⟩

def bondRadius (i : ℤ) : ℕ := i.natAbs+1

theorem bondRadius_contains (i : ℤ) : -(bondRadius i : ℤ)≤ i ∧ i+1 ≤ (bondRadius i : ℤ) := by
  have hl' : -i≤(((-i).natAbs : ℕ) : ℤ) := Int.le_natAbs
  have hl : -i≤(i.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using hl' 
  have hr : i≤(i.natAbs : ℤ) := Int.le_natAbs
  simp only [bondRadius,Nat.cast_add,Nat.cast_one]
  constructor <;> omega

/-- A literal NN bond at integer i inside its centered local interval. -/
def bondElement (h : Matrix (Word σ 2) (Word σ 2) ℂ) (i : ℤ) : QuasiLocal σ :=
  localToGlobal (bondRadius i) (physicalWindow h (bondRadius i+bondRadius i+1)
    (by have := bondRadius_contains i; omega) (bondIndex (bondRadius i) i (bondRadius_contains i)))

def IsFF (q : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) : Prop :=
  ∀ i : ℤ, q.functional (bondElement h i)=0

theorem fromFamily_FF (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : ∀ n, LocalFF h n (F n)) : IsFF (fromFamily F hF) h := by
  intro i
  exact globalState_FF F hF h hh hff (bondRadius i) i (bondRadius_contains i)

/-- The hypothesis quantifies over ALL genuine infinite-chain FF states.
No density-family uniqueness assumption is introduced. -/
theorem family_state_identification (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) (hff : ∀ n, LocalFF h n (F n)) :
    fromFamily F hF=omega := hunique _ (fromFamily_FF F hF h hh hff)

theorem local_real_evaluation (F : DensityFamily (σ:=σ)) (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    (localEvaluation F n (HermitianMatrix.toMatrix _ B)).re=inner ℝ B (F n).val := by
  rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]
  rfl

theorem family_local_identification (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) (hff : ∀ n, LocalFF h n (F n))
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    inner ℝ B (F n).val=(omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re := by
  have he := family_state_identification omega h hh hunique F hF hff
  rw [← he]
  change inner ℝ B (F n).val=(globalState F hF (localToGlobal n (HermitianMatrix.toMatrix _ B))).re
  rw [globalState_local,local_real_evaluation]

/-- Every compatible, eventually locally FF density sequence converges on each
fixed local observable, by genuine global FF uniqueness and violation-sequence compactness. -/
theorem all_local_expectations_tendsto (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (u : ℕ → DensityFamily (σ:=σ)) (hcomp : ∀ j, CenteredCompatible (u j))
    (hff : ∀ n, ∀ᶠ j in atTop, LocalFF h n (u j n))
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    Tendsto (fun j => inner ℝ B (u j n).val) atTop
      (nhds (omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re) := by
  let target := (omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re
  change Tendsto _ _ (nhds target)
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  by_contra hbad
  push_neg at hbad
  have hfreq : ∃ᶠ j in atTop, eps≤dist (inner ℝ B (u j n).val) target :=
    frequently_atTop.mpr hbad
  obtain ⟨psi,hpsi,haway⟩ := extraction_of_frequently_atTop hfreq
  let v := fun j => u (psi j)
  obtain ⟨F,phi,hphi,hlim⟩ := centered_density_subsequence v
  have hF : CenteredCompatible F := centered_compatibility_limit v F phi hphi hlim
    (fun m C => Filter.Eventually.of_forall (fun j => hcomp (psi j) m C))
  have hFF : ∀ m, LocalFF h m (F m) := fun m =>
    localFF_limit h hh v F phi hphi hlim m (hpsi.tendsto_atTop.eventually (hff m))
  have hid : inner ℝ B (F n).val=target := family_local_identification omega h hh hunique F hF hFF n B
  have hc : Continuous (fun X : LocalHermitian (σ:=σ) n => inner ℝ B X) := by fun_prop
  have ht := (hc.tendsto (F n).val).comp (hlim n)
  rw [hid] at ht
  obtain ⟨k,hk⟩ := (Metric.tendsto_atTop.mp ht) eps heps
  have hlt := hk k le_rfl
  exact (not_lt_of_ge (haway (phi k))) hlt

#print axioms bondRadius_contains
#print axioms fromFamily_FF
#print axioms family_state_identification
#print axioms family_local_identification
#print axioms all_local_expectations_tendsto
end B22Continuation.MPSQuasilocalFFUniqueness
