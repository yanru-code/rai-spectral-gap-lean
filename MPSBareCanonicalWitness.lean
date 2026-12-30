import MPSForwardPerronExists
import MPSScalarTensorGeometry
import MPSPositiveBlockInjectivity

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace B22Continuation.MPSBareCanonicalWitness
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSGaugeNormalization B22Continuation.MPSUnitaryGauge
open B22Continuation.MPSScalarTensorGeometry B22Continuation.MPSForwardPerronExists
open B22Continuation.MPSStationaryExists B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b] [Nonempty b]

/-- Canonical tensor and faithful stationary density exist from one positive
injective block. The physical support spaces at EVERY length are unchanged. -/
theorem canonical_witness_from_positive_block (B : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap B k)) :
    ∃ (r : ℝ) (S T : Matrix b b ℂ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ),
      0<r ∧ S*T=1 ∧ T*S=1 ∧
      A=gauge (fun i => (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • B i) S T ∧
      (∑ i,A i*(A i)ᴴ)=1 ∧ rho.PosDef ∧ rho.trace=1 ∧ dualTransfer A rho=rho ∧
      Function.Injective (boundaryMap A k) ∧ ∀ n,groundSpace A n=groundSpace B n := by
  obtain ⟨R,r,hR,htR,hr,he⟩ := forward_perron_exists B k hk hinj
  let q : ℝ := (Real.sqrt r)⁻¹
  have hq : q≠0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hr))
  have hqC : (q : ℂ)≠0 := by exact_mod_cast hq
  have hqr : (q : ℂ)^2*(r : ℂ)=1 := by
    have hre : q^2*r=1 := by
      dsimp [q]
      calc
        _ = (Real.sqrt r)⁻¹^2*(Real.sqrt r)^2 :=
          congrArg (fun x : ℝ => (Real.sqrt r)⁻¹^2*x) (Real.sq_sqrt hr.le).symm
        _ = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr hr)))]
    exact_mod_cast hre
  let C : σ → Matrix b b ℂ := fun i => (q : ℂ) • B i
  have hterm : ∀ i,C i*R*(C i)ᴴ=(q : ℂ)^2 • (B i*R*(B i)ᴴ) := by
    intro i
    change ((q : ℂ) • B i)*R*((q : ℂ) • B i)ᴴ=_
    have hs : star (q : ℂ)=(q : ℂ) := by simp
    simp only [Matrix.conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have hfixed : (∑ i,C i*R*(C i)ᴴ)=R := by
    simp only [hterm,← Finset.smul_sum]
    rw [he]
    ext i j
    change (q : ℂ)^2*((r : ℂ)*R i j)=R i j
    rw [← mul_assoc,hqr,one_mul]
  obtain ⟨S,T,hST,hTS,hfac⟩ := positive_factor_inverse R hR
  let A := gauge C S T
  have hu : (∑ i,A i*(A i)ᴴ)=1 := gauge_unital C S T hTS (by rwa [← hfac])
  have hinjA : Function.Injective (boundaryMap A k) :=
    injectivity_gauge C S T hST hTS k (injectivity_smul B q hqC k hinj)
  obtain ⟨rho,hrho,ht,hstat⟩ := faithful_stationary_exists A hu k hinjA
  refine ⟨r,S,T,A,rho,hr,hST,hTS,rfl,hu,hrho,ht,hstat,hinjA,?_⟩
  intro n
  exact (groundSpace_gauge C S T hST hTS n).trans (groundSpace_smul B q hqC n)

set_option pp.fullNames true in
#print axioms canonical_witness_from_positive_block
end B22Continuation.MPSBareCanonicalWitness
