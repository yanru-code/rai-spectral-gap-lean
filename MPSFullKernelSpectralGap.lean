import MPSPeriodicPhysicalOperator
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace
set_option maxHeartbeats 150000
set_option autoImplicit false
namespace B22Continuation.MPSFullKernelSpectralGap
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSWordNesting
variable {i : Type*} [Fintype i] [DecidableEq i]

/-- Precise finite spectral implication. The gap ranges over the ENTIRE
nonzero spectrum, while P fixes the ENTIRE kernel. -/
theorem full_kernel_gap_order (H P : Matrix i i ℂ) (hH : H.IsHermitian)
    (hP : P.IsHermitian) (hPP : P*P=P) (hHP : H*P=0)
    (hfix : ∀ v : i → ℂ, H*ᵥv=0 → P*ᵥv=v) (gamma : ℝ)
    (hgap : ∀ (mu : ℝ) (v : i → ℂ), mu≠0 → v≠0 → H*ᵥv=mu • v → gamma≤mu) :
    (H-gamma • (1-P)).PosSemidef := by
  let B := H-gamma • (1-P)
  have hB : B.IsHermitian := hH.sub ((Matrix.isHermitian_one.sub hP).smul
    (show IsSelfAdjoint gamma from isSelfAdjoint_iff.mpr rfl))
  apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  by_contra hneg
  have hmu : hB.eigenvalues j<0 := lt_of_not_ge hneg
  let mu := hB.eigenvalues j
  let v := hB.eigenvectorBasis j
  have hv : v.ofLp≠0 := by
    intro hz
    have hv0 : v=0 := by apply PiLp.ext; intro k; exact congrFun hz k
    exact hB.eigenvectorBasis.orthonormal.ne_zero j hv0
  have heig : B*ᵥv.ofLp=mu • v.ofLp := hB.mulVec_eigenvectorBasis j
  have hPH : P*H=0 := by
    simpa only [Matrix.conjTranspose_mul,hH.eq,hP.eq,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hHP
  have hPB : P*B=0 := by
    dsimp [B]
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,hPP,hPH,
      sub_self,smul_zero,sub_zero]
  have hPmu : mu • (P*ᵥv.ofLp)=0 := by
    rw [← Matrix.mulVec_smul,← heig,Matrix.mulVec_mulVec,hPB,Matrix.zero_mulVec]
  have hPv : P*ᵥv.ofLp=0 := (smul_eq_zero.mp hPmu).resolve_left (ne_of_lt hmu)
  have hHmu : H*ᵥv.ofLp=(mu+gamma) • v.ofLp := by
    have hh := heig
    dsimp only [B] at hh
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hPv,sub_zero] at hh
    calc
      _ = (H*ᵥv.ofLp-gamma • v.ofLp)+gamma • v.ofLp := (sub_add_cancel _ _).symm
      _ = mu • v.ofLp+gamma • v.ofLp := congrArg (fun z => z+gamma • v.ofLp) hh
      _ = (mu+gamma) • v.ofLp := (add_smul _ _ _).symm
  have hmu0 : mu+gamma≠0 := by
    intro hz
    have hHv : H*ᵥv.ofLp=0 := by simpa only [hz,zero_smul] using hHmu
    have hh := hfix _ hHv
    rw [hPv] at hh
    exact hv hh.symm
  have hg := hgap (mu+gamma) v.ofLp hmu0 hv hHmu
  linarith

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem periodicZeroProjection_fixes (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (v : Word σ N → ℂ)
    (hz : periodicHamiltonian h N hN*ᵥv=0) : periodicZeroProjection h N hN*ᵥv=v := by
  let u : EuclideanSpace ℂ (Word σ N) := WithLp.toLp 2 v
  have hu : u∈periodicZeroSpace h N hN := by
    apply PiLp.ext
    intro k
    exact congrFun hz k
  have hp := (periodicZeroSpace h N hN).starProjection_eq_self_iff.mpr hu
  change (periodicZeroSpace h N hN).starProjection.toLinearMap u=u at hp
  rw [← periodicZeroProjection_linear] at hp
  exact congrArg WithLp.ofLp hp

theorem actual_periodic_gap_order (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (N : ℕ) (hN : 2≤N) (gamma : ℝ)
    (hgap : ∀ (mu : ℝ) (v : Word σ N → ℂ), mu≠0 → v≠0 →
      periodicHamiltonian h N hN*ᵥv=mu • v → gamma≤mu) :
    (periodicHamiltonian h N hN-gamma • (1-periodicZeroProjection h N hN)).PosSemidef :=
  full_kernel_gap_order _ _ (periodicHamiltonian_psd h hh N hN).isHermitian
    (periodicZeroProjection_hermitian h N hN) (periodicZeroProjection_idempotent h N hN)
    (periodic_H_zeroProjection h N hN) (periodicZeroProjection_fixes h N hN) gamma hgap

#print axioms full_kernel_gap_order
#print axioms periodicZeroProjection_fixes
#print axioms actual_periodic_gap_order
end B22Continuation.MPSFullKernelSpectralGap
