import MPSRawStrongDuality

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 200000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawNearOptimalFace
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSProjectedConsistency
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSCanonicalState
open B22Continuation.MPSBetaOptimization B22Continuation.QFaceBoundaryBounds
open B22Continuation.QFaceIsometry B22Continuation.PSDTraceSupport
open B22Continuation.FaceDualReturn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem face_trace_pairing (Q C B : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (hB : B=Q*B*Q) : (Q*C*Q*B).trace=(C*B).trace := by
  have he := B22Continuation.QFaceAlgebra.trace_pairing Q C B
  simpa only [B22Continuation.QFaceAlgebra.lift,B22Continuation.QFaceAlgebra.compress,hQ.eq,← hB] using he

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜:=ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

theorem physical_window_on_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (R : ℕ) (hR : 2≤R) (j : Fin (R-2+1)) :
    physicalWindow h R hR j=excitedProjection A R*physicalWindow h R hR j*excitedProjection A R := by
  apply supported_constraint_on_face (physicalWindow_psd h hh R hR j).isHermitian (excitedProjection_hermitian A R)
  simpa only [excitedProjection,sub_sub_cancel] using physical_local_ground_zero A rho hrho h hh hff R hR j

theorem raw_objective_on_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n) :
    cutoffJ h (n+1) (by omega)=excitedProjection A (n+1)*cutoffJ h (n+1) (by omega)*excitedProjection A (n+1) := by
  apply supported_constraint_on_face (cutoffJ_hermitian h hh hup n hn) (excitedProjection_hermitian A (n+1))
  have hz (j : Fin (n+1-2+1)) :
      physicalWindow h (n+1) (by omega) j*(1-excitedProjection A (n+1))=0 := by
    simpa only [excitedProjection,sub_sub_cancel] using physical_local_ground_zero A rho hrho h hh hff (n+1) (by omega) j
  simp only [cutoffJ,Matrix.add_mul,Matrix.sum_mul,Matrix.mul_assoc,hz,Matrix.mul_zero,
    Finset.sum_const_zero,add_zero]

/-- Projecting a full raw dual matrix onto the original MPS Q-face preserves
normalization and objective, and derives projected consistency. This does
not assert the converse lift or equality of the two SDP optima. -/
theorem full_raw_to_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ fullRawFeasible h n hn) :
    let Q := excitedProjection A (n+1)
    Q*C*Q ∈ rawFeasible A n (prefixH h hh n hn) ∧
      (Q*C*Q*cutoffJ h (n+1) (by omega)).trace=(C*cutoffJ h (n+1) (by omega)).trace := by
  let Q := excitedProjection A (n+1)
  let D := Q*C*Q
  have hQ := excitedProjection_hermitian A (n+1)
  have hQQ := excitedProjection_idempotent A (n+1)
  have hD : D.PosSemidef := face_compression_psd hC.1 hQ
  let X := HermitianMatrix.ofMatrix _ D hD.isHermitian
  have hX : HermitianMatrix.toMatrix _ X=D := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hnorm : (D*physicalWindow h (n+1) (by omega) 0).trace=1 := by
    rw [face_trace_pairing Q C _ hQ (physical_window_on_face A rho hrho h hh hff (n+1) (by omega) 0)]
    exact hC.2.1
  have hconstraints (j : BoundaryIndex A n) : inner ℝ (coefficient A n j) X=0 := by
    have hface : HermitianMatrix.toMatrix _ (coefficient A n j)=
        Q*HermitianMatrix.toMatrix _ (coefficient A n j)*Q :=
      supported_constraint_on_face (HermitianMatrix.toMatrix_isHermitian _ _) hQ
        (coefficient_ground_annihilation A n j)
    rw [HermitianMatrix.inner_eq_re_trace_mul,hX,Matrix.trace_mul_comm,
      face_trace_pairing Q C _ hQ hface]
    rw [coefficient,boundaryAdjoint_formula]
    simp only [coboundaryH,HermitianMatrix.toMatrix_ofMatrix]
    rw [← coboundary_pairing,hC.2.2,sub_self,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  have hDface : D=Q*D*Q := by
    symm
    calc
      _ = (Q*Q)*C*(Q*Q) := by simp only [D,Matrix.mul_assoc]
      _ = D := by rw [hQQ]
  have hcons : excitedProjection A n*(traceLeft D-traceRight D)*excitedProjection A n=0 := by
    have he := (projectedMap_zero_iff A n X).mp
      ((finite_constraints_iff_projected A n X).mp hconstraints)
    simpa only [hX] using he
  refine ⟨?_,?_⟩
  · refine ⟨hD,hDface,?_,hcons⟩
    change (D*physicalWindow h (n+1) (by omega) 0).trace=1
    exact hnorm
  · exact face_trace_pairing Q C _ hQ (raw_objective_on_face A rho hrho h hh hup hff n hn)

theorem original_near_optimal_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n) (zeta : ℝ) (hzeta : 0<zeta) :
    ∃ C ∈ rawFeasible A n (prefixH h hh n hn),
      (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta := by
  obtain ⟨Y,hY,hcert,hglb,hnear⟩ := original_raw_strong_duality h hh hne hup n hn
  obtain ⟨C,hC,hval⟩ := hnear zeta hzeta
  obtain ⟨hface,he⟩ := full_raw_to_face A rho hrho h hh hup hff n hn C hC
  refine ⟨_,hface,?_⟩
  rwa [he]

#print axioms face_trace_pairing
#print axioms physical_window_on_face
#print axioms raw_objective_on_face
#print axioms full_raw_to_face
#print axioms original_near_optimal_face
end B22Continuation.MPSRawNearOptimalFace
