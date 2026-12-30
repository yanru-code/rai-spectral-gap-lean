import MPSCompactInvariantFixedPoint
import MPSUnitaryGauge
import FaceSlater

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 350000
namespace B22Continuation.MPSStationaryExists
open B22Continuation.NormalizedSlater B22Continuation.NormalizedCompact
open B22Continuation.FaceSlater B22Continuation.QFaceIsometry
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSInjectivityEquivalence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def traceH : HermitianMatrix b →ₗ[ℝ] ℝ where
  toFun X := inner ℝ (identityPoint (κ := b)) X
  map_add' X Y := inner_add_right _ _ _
  map_smul' r X := real_inner_smul_right _ _ _

def densitySet : Set (HermitianMatrix b) :=
  {X | X ∈ HermitianMatrix.psdCone b ∧ traceH X=1}

theorem traceH_eq (X : HermitianMatrix b) : traceH X=(HermitianMatrix.toMatrix _ X).trace.re := by
  change inner ℝ (identityPoint (κ := b)) X=(HermitianMatrix.toMatrix _ X).trace.re
  rw [HermitianMatrix.inner_eq_re_trace_mul]
  change ((1 : Matrix b b ℂ)*HermitianMatrix.toMatrix _ X).trace.re=(HermitianMatrix.toMatrix _ X).trace.re
  rw [Matrix.one_mul]

theorem densitySet_compact : IsCompact (densitySet (b := b)) := by
  have hg : identityPoint (κ := b) ∈ interior (ProperCone.innerDual
      (HermitianMatrix.psdCone b : Set (HermitianMatrix b)) : Set (HermitianMatrix b)) := by
    rw [HermitianMatrix.innerDual_psdCone]
    apply (HermitianMatrix.mem_interior_psdCone_iff_posDef b _).mpr
    simpa only [identityPoint,HermitianMatrix.toMatrix_ofMatrix] using (Matrix.PosDef.one : (1 : Matrix b b ℂ).PosDef)
  exact compact_normalized_primal (HermitianMatrix.psdCone b) traceH identityPoint (1 : ℝ) hg (fun _ h => h)

theorem densitySet_convex : Convex ℝ (densitySet (b := b)) := by
  intro X hX Y hY a c ha hc hac
  constructor
  · exact (HermitianMatrix.psdCone b).add_mem
      ((HermitianMatrix.psdCone b).smul_mem hX.1 ha) ((HermitianMatrix.psdCone b).smul_mem hY.1 hc)
  · simp only [map_add,map_smul,hX.2,hY.2,smul_eq_mul,mul_one,hac]

theorem densitySet_nonempty [Nonempty b] : (densitySet (b := b)).Nonempty := by
  let I : HermitianMatrix b := identityPoint
  have ht : 0 < inner ℝ I (identityPoint (κ := b)) := identity_normalizer_positive I (by
    simpa only [I,identityPoint,HermitianMatrix.toMatrix_ofMatrix] using (Matrix.PosDef.one : (1 : Matrix b b ℂ).PosDef))
  let f : Fin 0 → HermitianMatrix b := Fin.elim0
  obtain ⟨X,hX,hTX⟩ := normalized_identity_strict I f ht (fun j => Fin.elim0 j)
  exact ⟨X,interior_subset hX,((constraint_equivalence I f X).mp hTX).1⟩

theorem dualTransfer_hermitian (A : σ → Matrix b b ℂ) (X : HermitianMatrix b) :
    (dualTransfer A (HermitianMatrix.toMatrix _ X)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [dualTransfer,Matrix.sum_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact (Matrix.isHermitian_conjTranspose_mul_mul (A a) (HermitianMatrix.toMatrix_isHermitian _ X)).apply i j

def dualH (A : σ → Matrix b b ℂ) : HermitianMatrix b →ₗ[ℝ] HermitianMatrix b where
  toFun X := HermitianMatrix.ofMatrix _ (dualTransfer A (HermitianMatrix.toMatrix _ X)) (dualTransfer_hermitian A X)
  map_add' X Y := by
    apply hermitian_ext
    simp only [HermitianMatrix.toMatrix_ofMatrix,HermitianMatrix.toMatrix_add,dualTransfer,
      Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' r X := by
    apply hermitian_ext
    simp only [HermitianMatrix.toMatrix_ofMatrix,HermitianMatrix.toMatrix_smul,dualTransfer,
      Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

@[simp] theorem dualH_matrix (A : σ → Matrix b b ℂ) (X : HermitianMatrix b) :
    HermitianMatrix.toMatrix _ (dualH A X)=dualTransfer A (HermitianMatrix.toMatrix _ X) :=
  HermitianMatrix.toMatrix_ofMatrix _ _ (dualTransfer_hermitian A X)

theorem dualTransfer_trace (A : σ → Matrix b b ℂ) (hunital : (∑ a, A a*(A a)ᴴ)=1)
    (X : Matrix b b ℂ) : (dualTransfer A X).trace=X.trace := by
  have he : ∀ a, ((A a)ᴴ*X*A a).trace=(X*A a*(A a)ᴴ).trace :=
    fun a => (Matrix.trace_mul_cycle X (A a) (A a)ᴴ).symm
  simp only [dualTransfer,Matrix.trace_sum,he]
  rw [← Matrix.trace_sum]
  have hs : (∑ a, X*A a*(A a)ᴴ)=X*(∑ a, A a*(A a)ᴴ) := by
    simp only [Matrix.mul_sum,Matrix.mul_assoc]
  rw [hs,hunital,Matrix.mul_one]

theorem dualH_maps_density (A : σ → Matrix b b ℂ) (hunital : (∑ a, A a*(A a)ᴴ)=1) :
    Set.MapsTo (dualH A) (densitySet (b := b)) (densitySet (b := b)) := by
  intro X hX
  constructor
  · change (HermitianMatrix.toMatrix _ (dualH A X)).PosSemidef
    rw [dualH_matrix]
    exact Matrix.posSemidef_sum Finset.univ (fun a _ => hX.1.conjTranspose_mul_mul_same (A a))
  · rw [traceH_eq,dualH_matrix,dualTransfer_trace A hunital,← traceH_eq]
    exact hX.2

/-- The stationary virtual density is constructed; none is supplied as a hypothesis. -/
theorem stationary_density_exists [Nonempty b] (A : σ → Matrix b b ℂ)
    (hunital : (∑ a, A a*(A a)ᴴ)=1) :
    ∃ rho : Matrix b b ℂ, rho.PosSemidef ∧ rho.trace=1 ∧ dualTransfer A rho=rho := by
  obtain ⟨X,hX,hfixed⟩ := MPSCompactInvariantFixedPoint.exists_fixedPoint (dualH A) densitySet
    densitySet_compact densitySet_convex densitySet_nonempty (dualH_maps_density A hunital)
  let rho := HermitianMatrix.toMatrix _ X
  have hnorm : inner ℝ (identityPoint (κ := b)) X=1 := hX.2
  refine ⟨rho,hX.1,?_,?_⟩
  · calc
      rho.trace=(HermitianMatrix.toMatrix _ (identityPoint (κ := b))*rho).trace := by
        simp only [identityPoint,HermitianMatrix.toMatrix_ofMatrix,Matrix.one_mul]
      _ = (inner ℝ (identityPoint (κ := b)) X : ℂ) := HermitianMatrix.trace_mul_eq_ofReal_inner b identityPoint X
      _ = 1 := by rw [hnorm]; rfl
  · have h := congrArg (HermitianMatrix.toMatrix b) hfixed
    rwa [dualH_matrix] at h

theorem faithful_stationary_exists [Nonempty b] (A : σ → Matrix b b ℂ)
    (hunital : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (hinj : Function.Injective (boundaryMap A n)) :
    ∃ rho : Matrix b b ℂ, rho.PosDef ∧ rho.trace=1 ∧ dualTransfer A rho=rho := by
  obtain ⟨rho,hrho,htr,hfix⟩ := stationary_density_exists A hunital
  exact ⟨rho,stationary_posDef A n (wordSpan_of_boundary_injective A n hinj) rho hrho htr hfix,htr,hfix⟩

#print axioms densitySet_compact
#print axioms densitySet_convex
#print axioms densitySet_nonempty
#print axioms dualH_matrix
#print axioms dualTransfer_trace
#print axioms dualH_maps_density
#print axioms stationary_density_exists
#print axioms faithful_stationary_exists
end B22Continuation.MPSStationaryExists
