import FaceDualReturn

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawFiniteSlater
open B22Continuation.NormalizedSlater B22Continuation.FaceDualReturn
variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
local instance ambientRealHilbert : InnerProductSpace ℝ (EuclideanSpace ℂ (ι × ι)) :=
  PiLp.innerProductSpace (𝕜:=ℝ) (fun _ : ι × ι => ℂ)
local instance hermitianRealHilbert : InnerProductSpace ℝ (HermitianMatrix ι) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=EuclideanSpace ℂ (ι × ι)) (hermitianSubmodule ι)

def matrixFeasible (G : HermitianMatrix ι) (F : η → HermitianMatrix ι) :=
  ConicProgram.primalFeasible (V:=HermitianMatrix ι) (V':=EuclideanSpace ℝ (Option η))
    (HermitianMatrix.psdCone ι) (observations (coefficients G F)) rhs
def certificateValues (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι) : Set ℝ :=
  {delta | ∃ a : η → ℝ,(HermitianMatrix.toMatrix ι (H-delta • G+∑ j,a j • F j)).PosSemidef}

theorem certificate_weak (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (delta : ℝ) (a : η → ℝ)
    (hcert : (HermitianMatrix.toMatrix ι (H-delta • G+∑ j,a j • F j)).PosSemidef)
    (X : HermitianMatrix ι) (hX : X ∈ matrixFeasible G F) : delta ≤ inner ℝ H X := by
  have hcone : H-delta • G+∑ j,a j • F j ∈
      ProperCone.innerDual (HermitianMatrix.psdCone ι : Set (HermitianMatrix ι)) := by
    rw [HermitianMatrix.innerDual_psdCone]
    exact hcert
  have hp := ProperCone.mem_innerDual.mp hcone hX.1
  have hcon := (constraint_equivalence G F X).mp hX.2
  have hg : inner ℝ X G=1 := by rw [real_inner_comm];exact hcon.1
  have hf : ∀ j,inner ℝ X (F j)=0 := by intro j;rw [real_inner_comm];exact hcon.2 j
  have hgs : inner ℝ X (delta • G)=delta := by
    rw [real_inner_smul_right X G delta,hg,mul_one]
  have hfs (j : η) : inner ℝ X (a j • F j)=0 := by
    rw [real_inner_smul_right X (F j) (a j),hf j,mul_zero]
  simp only [inner_add_right,inner_sub_right,inner_sum,hgs,hfs,Finset.sum_const_zero,add_zero] at hp
  have hc : inner ℝ X H=inner ℝ H X := real_inner_comm _ _
  linarith

theorem full_dual_feasible_iff (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (y : EuclideanSpace ℝ (Option η)) :
    y ∈ ConicProgram.dualFeasible (V:=HermitianMatrix ι) (V':=EuclideanSpace ℝ (Option η))
      (HermitianMatrix.psdCone ι) (observations (coefficients G F)) H ↔
      (HermitianMatrix.toMatrix ι (H-y none • G-∑ j,y (some j) • F j)).PosSemidef := by
  change H-_ ∈ ProperCone.innerDual (HermitianMatrix.psdCone ι : Set (HermitianMatrix ι)) ↔ _
  rw [observations_adjoint,HermitianMatrix.innerDual_psdCone]
  have he : (∑ j : Option η,y j • coefficients G F j)=y none • G+∑ j,y (some j) • F j := by
    simp [Fintype.sum_option,coefficients,add_comm]
  rw [he]
  have hs : H-(y none • G+∑ j,y (some j) • F j)=H-y none • G-∑ j,y (some j) • F j := by abel
  rw [hs]
  rfl

/-- Reuses the stable ConicProgram Slater theorem with a finite lower
bound supplied by an ACTUAL feasible certificate. G need not be positive
definite; no compactness or matrix-primal attainment is asserted. -/
theorem finite_slater_from_certificate (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (ht : 0 < inner ℝ G (identityPoint (κ:=ι)))
    (hF : ∀ j,inner ℝ (F j) (identityPoint (κ:=ι))=0)
    (delta0 : ℝ) (a0 : η → ℝ)
    (hcert : (HermitianMatrix.toMatrix ι (H-delta0 • G+∑ j,a0 j • F j)).PosSemidef) :
    ∃ (p : ℝ) (a : η → ℝ),
      IsGLB ((fun X => inner ℝ H X) '' matrixFeasible G F) p ∧
      IsGreatest (certificateValues G H F) p ∧
      (HermitianMatrix.toMatrix ι (H-p • G+∑ j,a j • F j)).PosSemidef ∧
      (∀ zeta : ℝ,0<zeta → ∃ X ∈ matrixFeasible G F,inner ℝ H X<p+zeta) ∧
      ConicProgram.primalValue (HermitianMatrix.psdCone ι) (observations (coefficients G F)) H rhs=
        ConicProgram.dualValue (HermitianMatrix.psdCone ι) (observations (coefficients G F)) H rhs := by
  have hstrict := normalized_identity_strict G F ht hF
  let S := (fun X => inner ℝ H X) '' matrixFeasible G F
  have hne : S.Nonempty := hstrict.feasible.image _
  have hb : BddBelow S := by
    refine ⟨delta0,?_⟩
    rintro v ⟨X,hX,rfl⟩
    exact certificate_weak G H F delta0 a0 hcert X hX
  have hglb : IsGLB S (sInf S) := isGLB_csInf hne hb
  obtain ⟨y,hy,hyobj⟩ := ConicProgram.exists_isDualOptimizer_of_isPrimalStrictlyFeasible_of_isGLB hstrict hglb
  have hyval : y none=sInf S := by simpa only [dual_objective_coordinate] using hyobj
  have hp := (full_dual_feasible_iff G H F y).mp hy.1
  rw [hyval] at hp
  let a : η → ℝ := fun j => -y (some j)
  have hpa : (HermitianMatrix.toMatrix ι (H-sInf S • G+∑ j,a j • F j)).PosSemidef := by
    simpa only [a,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg] using hp
  have hg : IsGreatest (certificateValues G H F) (sInf S) := by
    refine ⟨⟨a,hpa⟩,?_⟩
    rintro delta ⟨a',ha'⟩
    apply hglb.2
    rintro v ⟨X,hX,rfl⟩
    exact certificate_weak G H F delta a' ha' X hX
  refine ⟨sInf S,a,hglb,hg,hpa,?_,?_⟩
  · intro zeta hzeta
    by_contra hn
    push_neg at hn
    have hbad : sInf S+zeta≤sInf S := hglb.2 (by
      rintro v ⟨X,hX,rfl⟩
      exact hn X hX)
    linarith
  · exact ConicProgram.values_eq_of_isPrimalStrictlyFeasible_of_isGLB hstrict hglb

#print axioms certificate_weak
#print axioms full_dual_feasible_iff
#print axioms finite_slater_from_certificate
end B22Continuation.MPSRawFiniteSlater
