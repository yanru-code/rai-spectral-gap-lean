
import MPSCanonicalKernel
import NormalizedConic
import QFaceHermitianCone

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 300000
namespace B22Continuation.MPSCanonicalLowerBound
open B22Continuation.NormalizedSlater B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSWordSpan
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem pd_lower_bound (B : Matrix ι ι ℂ) (hB : B.PosDef) :
    ∃ γ : ℝ, 0 < γ ∧ (B - γ • (1 : Matrix ι ι ℂ)).PosSemidef := by
  let g := HermitianMatrix.ofMatrix ι B hB.isHermitian
  let e := HermitianMatrix.ofMatrix ι (1 : Matrix ι ι ℂ) Matrix.isHermitian_one
  have hg : g ∈ interior (HermitianMatrix.psdCone ι : Set (HermitianMatrix ι)) := by
    apply (HermitianMatrix.mem_interior_psdCone_iff_posDef ι g).mpr
    exact hB
  obtain ⟨r,hr,hshift⟩ := exists_positive_shift (V := HermitianMatrix ι)
    (HermitianMatrix.psdCone ι) hg (0-e)
  have hrs : (r : ℂ) • B = r • B := by
    ext i j
    exact Complex.real_smul.symm
  have hm : (-(1 : Matrix ι ι ℂ) + r • B).PosSemidef := by
    change (HermitianMatrix.toMatrix ι ((0-e)+r • g)).PosSemidef at hshift
    rw [HermitianMatrix.toMatrix_add,HermitianMatrix.toMatrix_sub,
      HermitianMatrix.toMatrix_zero,HermitianMatrix.toMatrix_smul] at hshift
    simpa only [e,g,HermitianMatrix.toMatrix_ofMatrix,zero_sub,hrs] using hshift
  have hscaled := hm.smul (a := r⁻¹) (inv_nonneg.mpr hr.le)
  rw [smul_add,smul_neg,smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hscaled
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  simpa only [sub_eq_add_neg,add_comm] using hscaled

theorem positive_add_of_joint_kernel (G P : Matrix ι ι ℂ)
    (hG : G.PosSemidef) (hP : P.PosSemidef)
    (hker : ∀ v : ι → ℂ, G *ᵥ v = 0 → P *ᵥ v = 0 → v = 0) : (G+P).PosDef := by
  have hsum := hG.add hP
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsum.isHermitian
  intro v hv
  have hne : star v ⬝ᵥ ((G+P) *ᵥ v) ≠ 0 := by
    intro hz
    have hsumv := hsum.dotProduct_mulVec_zero_iff.mp hz
    let B : Bool → Matrix ι ι ℂ := fun b => cond b P G
    have hb : ∀ b, (B b).PosSemidef := by intro b; cases b <;> assumption
    have hBsum : ∑ b, B b = G+P := by simp [B,add_comm]
    have hboth := (psd_sum_kernel_iff B hb v).mp (by rw [hBsum]; exact hsumv)
    exact hv (hker v (hboth false) (hboth true))
  exact lt_of_le_of_ne (hsum.dotProduct_mulVec_nonneg v) hne.symm

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- A genuine positive lower bound for each actual canonical G_R is derived.
The constant may depend on R. This does NOT claim a uniform-in-R gap. -/
theorem canonicalParent_lower_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (k : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ (canonicalParent A s k - γ • excitedProjection A (s+k)).PosSemidef := by
  let G := canonicalParent A s k
  let P := groundProjection A (s+k)
  let Q := excitedProjection A (s+k)
  have hG : G.PosSemidef := canonicalParent_psd A s k
  have hP : P.PosSemidef := B22Continuation.PSDTraceSupport.hermitian_idempotent_psd
    (groundProjection_hermitian A (s+k)) (groundProjection_idempotent A (s+k))
  have hGP : (G+P).PosDef := positive_add_of_joint_kernel G P hG hP (by
    intro v hGv hPv
    have hv : WithLp.toLp 2 v ∈ groundSpace A (s+k) :=
      (canonicalParent_kernel A s hs hspan k (WithLp.toLp 2 v)).mp hGv
    have hfix := groundProjection_fixes A (s+k) hv
    exact hfix.symm.trans hPv)
  obtain ⟨γ,hγ,hbound⟩ := pd_lower_bound (G+P) hGP
  have hc := hbound.mul_mul_conjTranspose_same Q
  have hQ : Q.IsHermitian := excitedProjection_hermitian A (s+k)
  have hQQ : Q*Q=Q := excitedProjection_idempotent A (s+k)
  have hQP : Q*P=0 := excited_ground_zero A (s+k)
  have hGface : G=Q*G*Q := canonicalParent_on_face A s hs hspan k
  rw [hQ.eq] at hc
  have heq : Q * (G+P-γ • (1 : Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ)) * Q = G-γ • Q := by
    rw [Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQQ,hQP,Matrix.zero_mul,add_zero,← hGface]
  rw [heq] at hc
  exact ⟨γ,hγ,hc⟩

#print axioms pd_lower_bound
#print axioms positive_add_of_joint_kernel
#print axioms canonicalParent_lower_bound
end B22Continuation.MPSCanonicalLowerBound
