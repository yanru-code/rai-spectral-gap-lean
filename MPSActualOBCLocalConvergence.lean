import MPSQuasilocalFFUniqueness

noncomputable section
open Matrix SemidefiniteProgram UniformSpace Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSActualOBCLocalConvergence
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredMarginalChannels
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalState
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSParityCenteredOBC B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSActualOBCCompactLimit B22Continuation.MPSOpenAtLength
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

/-- Literal local observable in the original OBC word space. In even volume
the last site is an identity, dual to the already verified last-site trace. -/
def centeredInOBC (R : ℕ) (hR : 1≤R) (n : ℕ) (hn : n≤radius R) (B : LocalMat σ n) :
    Matrix (Word σ R) (Word σ R) ℂ :=
  if ho : R=radius R+radius R+1 then castMat ho.symm (transition n (radius R) hn B)
  else castMat (show (radius R+radius R+1)+1=R by
    rcases radius_parity R hR with he | he
    · exact False.elim (ho he)
    · omega) (embedRight (transition n (radius R) hn B))

theorem preparedFamily_top_matrix (hc : 0<Fintype.card σ) (R : ℕ) (hR : 1≤R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef) (ht : C.trace=1) :
    matrix (preparedFamily hc R hR C hC ht (radius R))=prepare R hR C := by
  unfold preparedFamily
  rw [obcFamily_top,matrix_ofMatrix]

/-- Exact finite pairing in BOTH parities; no large-volume limit is used. -/
theorem centeredInOBC_pairing (R : ℕ) (hR : 1≤R) (n : ℕ) (hn : n≤radius R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (B : LocalMat σ n) :
    (C*centeredInOBC R hR n hn B).trace=
      (prepare R hR C*transition n (radius R) hn B).trace := by
  unfold centeredInOBC prepare
  split_ifs with ho
  · exact (castMat_pairing ho.symm C _).symm
  · rw [traceRight_pairing]
    exact (castMat_pairing (show (radius R+radius R+1)+1=R by
      rcases radius_parity R hR with he | he
      · exact False.elim (ho he)
      · omega) C _).symm

theorem preparedFamily_physical_pairing (hc : 0<Fintype.card σ) (R : ℕ) (hR : 1≤R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef) (ht : C.trace=1)
    (n : ℕ) (hn : n≤radius R) (B : LocalMat σ n) :
    (C*centeredInOBC R hR n hn B).trace=localEvaluation (preparedFamily hc R hR C hC ht) n B := by
  rw [centeredInOBC_pairing]
  have he := evaluation_transition (preparedFamily hc R hR C hC ht)
    (preparedFamily_compatible hc R hR C hC ht) n (radius R) hn B
  change (matrix (preparedFamily hc R hR C hC ht (radius R))*transition n (radius R) hn B).trace=_ at he
  rwa [preparedFamily_top_matrix] at he

def observedInOBC (R : ℕ) (hR : 1≤R) (n : ℕ) (B : LocalMat σ n) : Matrix (Word σ R) (Word σ R) ℂ :=
  if hn : n≤radius R then centeredInOBC R hR n hn B else 0

/-- Actual arbitrary-parity OBC zero states, not an assumed FF density family.
Uniqueness is quantified over genuine infinite-chain C* states. -/
theorem actual_obc_local_expectations_tendsto (hc : 0<Fintype.card σ)
    (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (R : ℕ → ℕ) (hR : ∀ j, 1≤R j) (hdiv : Tendsto R atTop atTop)
    (C : ∀ j, Matrix (Word σ (R j)) (Word σ (R j)) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (ht : ∀ j, (C j).trace=1)
    (hz : ∀ j, energy h (R j)*C j=0)
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    Tendsto (fun j => (C j*observedInOBC (R j) (hR j) n (HermitianMatrix.toMatrix _ B)).trace.re)
      atTop (nhds (omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re) := by
  let u := fun j => preparedFamily hc (R j) (hR j) (C j) (hC j) (ht j)
  have hcomp := fun j => preparedFamily_compatible hc (R j) (hR j) (C j) (hC j) (ht j)
  have hff : ∀ m, ∀ᶠ j in atTop, LocalFF h m (u j m) := by
    intro m
    filter_upwards [(radius_tendsto R hdiv).eventually (eventually_ge_atTop m)] with j hj
    exact preparedFamily_FF_below hc h hh (R j) (hR j) (C j) (hC j) (ht j) (hz j) m hj
  have he := all_local_expectations_tendsto omega h hh hunique u hcomp hff n B
  apply he.congr'
  filter_upwards [(radius_tendsto R hdiv).eventually (eventually_ge_atTop n)] with j hj
  change inner ℝ B (u j n).val= _
  rw [observedInOBC,dif_pos hj,preparedFamily_physical_pairing hc _ _ _ (hC j) (ht j),local_real_evaluation]

/-- Original central Q_s offsets. Odd support has one fixed offset; even
support has two. No global parity-subsequence assumption is imposed. -/
theorem center_offset_parities (k R : ℕ) :
    (2*k+1≤R → (((R-(2*k+1))/2 : ℕ) : ℤ)-(radius R : ℤ)=-(k : ℤ)) ∧
    (0<k → 2*k≤R →
      (Odd R → (((R-2*k)/2 : ℕ) : ℤ)-(radius R : ℤ)=-(k : ℤ)) ∧
      (Even R → (((R-2*k)/2 : ℕ) : ℤ)-(radius R : ℤ)=1-(k : ℤ))) := by
  unfold radius
  constructor
  · intro h; omega
  · intro hk h
    constructor
    · rintro ⟨r,hr⟩; omega
    · rintro ⟨r,hr⟩; omega

#print axioms preparedFamily_top_matrix
#print axioms centeredInOBC_pairing
#print axioms preparedFamily_physical_pairing
#print axioms actual_obc_local_expectations_tendsto
#print axioms center_offset_parities
end B22Continuation.MPSActualOBCLocalConvergence
