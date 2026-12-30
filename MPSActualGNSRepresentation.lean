import MPSCanonicalQuasilocalState
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

noncomputable section
open Matrix UniformSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
set_option maxHeartbeats 120000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualGNSRepresentation
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSWordNesting
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSFixedPointFaithfulness
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

local instance qOrder : PartialOrder (QuasiLocal σ) := CStarAlgebra.spectralOrder _
local instance qOrdered : StarOrderedRing (QuasiLocal σ) := CStarAlgebra.spectralOrderedRing _

def statePositive (omega : QuantumState σ) : QuasiLocal σ →ₚ[ℂ] ℂ where
  __ := omega.functional.toLinearMap
  monotone' x y hxy := by
    obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hxy)
    apply sub_nonneg.mp
    change 0≤omega.functional y-omega.functional x
    have he : omega.functional y-omega.functional x=omega.functional (star z*z) :=
      (map_sub omega.functional y x).symm.trans (congrArg omega.functional hz)
    rw [he]
    exact omega.positive z

abbrev StateHilbert (omega : QuantumState σ) := (statePositive omega).GNS

def stateVector (omega : QuantumState σ) (a : QuasiLocal σ) : StateHilbert omega :=
  ((statePositive omega).toPreGNS a : (statePositive omega).GNS)

def representation (omega : QuantumState σ) := (statePositive omega).gnsStarAlgHom

theorem representation_action (omega : QuantumState σ) (a b : QuasiLocal σ) :
    representation omega a (stateVector omega b)=stateVector omega (a*b) := by
  change (statePositive omega).gnsNonUnitalStarAlgHom a
    (((statePositive omega).toPreGNS b) : (statePositive omega).GNS)=_
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  rfl

theorem stateVector_inner (omega : QuantumState σ) (a b : QuasiLocal σ) :
    ⟪stateVector omega a,stateVector omega b⟫_ℂ=omega.functional (star a*b) := by
  change ⟪(((statePositive omega).toPreGNS a) : (statePositive omega).GNS),
    (((statePositive omega).toPreGNS b) : (statePositive omega).GNS)⟫_ℂ=_
  rw [Completion.inner_coe,PositiveLinearMap.preGNS_inner_def]
  rfl

theorem stateVector_norm_sq (omega : QuantumState σ) (a : QuasiLocal σ) :
    ‖stateVector omega a‖^2=(omega.functional (star a*a)).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),stateVector_inner]
  rfl

theorem omega_overlap (omega : QuantumState σ) (a : QuasiLocal σ) :
    ⟪stateVector omega 1,stateVector omega a⟫_ℂ=omega.functional a := by
  rw [stateVector_inner,star_one,one_mul]

theorem omega_norm_one (omega : QuantumState σ) : ‖stateVector omega 1‖=1 := by
  have hh := stateVector_norm_sq omega 1
  rw [star_one,one_mul,omega.normalized,Complex.one_re] at hh
  nlinarith [norm_nonneg (stateVector omega 1)]

theorem cyclic_dense (omega : QuantumState σ) : DenseRange (stateVector omega) := by
  exact Completion.denseRange_coe.comp (statePositive omega).toPreGNS.surjective.denseRange (Completion.continuous_coe _)

variable {b : Type*} [Fintype b] [DecidableEq b]

theorem canonical_local_inner (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (B C : LocalMat σ n) :
    let omega := canonicalState A rho hr ht hf hu
    ⟪stateVector omega (localToGlobal n B),stateVector omega (localToGlobal n C)⟫_ℂ=
      (MPSCanonicalState.localDensity A (n+n+1) rho*(Bᴴ*C)).trace := by
  dsimp only
  rw [stateVector_inner,← map_star,← map_mul]
  exact canonicalState_local A rho hr ht hf hu n _

/-- The finite-local Hamiltonian quadratic form, with exact physical local expectation. -/
theorem canonical_local_first_moment (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (H O : LocalMat σ n) :
    let omega := canonicalState A rho hr ht hf hu
    ⟪stateVector omega (localToGlobal n O),
      representation omega (localToGlobal n H) (stateVector omega (localToGlobal n O))⟫_ℂ=
      (MPSCanonicalState.localDensity A (n+n+1) rho*(Oᴴ*H*O)).trace := by
  dsimp only
  rw [representation_action,← map_mul,canonical_local_inner]
  simp only [Matrix.mul_assoc]

/-- Full second moment; all noncommuting cross terms are retained inside H². -/
theorem canonical_local_second_moment (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (H O : LocalMat σ n) (hH : H.IsHermitian) :
    let omega := canonicalState A rho hr ht hf hu
    ‖representation omega (localToGlobal n H) (stateVector omega (localToGlobal n O))‖^2=
      (MPSCanonicalState.localDensity A (n+n+1) rho*(Oᴴ*(H*H)*O)).trace.re := by
  dsimp only
  rw [representation_action,← map_mul,stateVector_norm_sq,← map_star,← map_mul,
    canonicalState_local]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,hH.eq,Matrix.mul_assoc]

#print axioms representation_action
#print axioms stateVector_inner
#print axioms stateVector_norm_sq
#print axioms omega_overlap
#print axioms omega_norm_one
#print axioms cyclic_dense
#print axioms canonical_local_inner
#print axioms canonical_local_first_moment
#print axioms canonical_local_second_moment
end B22Continuation.MPSActualGNSRepresentation
