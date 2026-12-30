import MPSRawNearOptimalFace

noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicPositiveEnergyRatio
open B22Continuation.MPSPositiveSpectralGap B22Continuation.PSDTraceSupport
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicLiminfGap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complete positive spectrum, not a selected ground vector,
controls the second-over-first energy moment. -/
theorem positive_gap_polynomial_psd (H : Matrix ι ι ℂ) (hH : H.PosSemidef) :
    (H*H-positiveGap H • H).PosSemidef := by
  let lam := hH.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (lam i : ℂ))
  let E := Matrix.diagonal (fun i => ((lam i*lam i-positiveGap H*lam i : ℝ) : ℂ))
  have hE : E.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    have hl : 0≤lam i := hH.eigenvalues_nonneg i
    have hp : 0≤lam i*lam i-positiveGap H*lam i := by
      by_cases hz : lam i=0
      · rw [hz];simp
      · have hv : (hH.isHermitian.eigenvectorBasis i).ofLp≠0 := by
          intro hv0
          apply hH.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
          apply PiLp.ext
          intro j
          exact congrFun hv0 j
        have hg := positiveGap_le_eigenvalue H hH (lam i) _ hz hv
          (hH.isHermitian.mulVec_eigenvectorBasis i)
        nlinarith [mul_nonneg hl (sub_nonneg.mpr hg)]
    exact Complex.zero_le_real.mpr hp
  let phi := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.isHermitian.eigenvectorUnitary
  have hspec : H=phi D := hH.isHermitian.spectral_theorem
  have hpoly : D*D-(positiveGap H : ℂ) • D=E := by
    ext i j
    by_cases hij : i=j <;> simp [D,E,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,
      hij,Complex.ofReal_sub,Complex.ofReal_mul]
  have hp := hE.mul_mul_conjTranspose_same (hH.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have he : phi E=H*H-(positiveGap H : ℂ) • H := by
    rw [← hpoly,map_sub,map_mul,map_smul,← hspec]
  change (phi E).PosSemidef at hp
  rw [he] at hp
  exact hp

theorem gap_le_positive_energy_ratio (H C : Matrix ι ι ℂ) (hH : H.PosSemidef)
    (hC : C.PosSemidef) (hE : 0<(C*H).trace.re) :
    positiveGap H≤(C*(H*H)).trace.re/(C*H).trace.re := by
  have hp := trace_pairing_re_nonneg hC (positive_gap_polynomial_psd H hH)
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  apply (le_div_iff₀ hE).mpr
  linarith

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
theorem actual_periodic_gap_le_ratio (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (hN : 2≤N) (C : Matrix (Word σ N) (Word σ N) ℂ) (hC : C.PosSemidef)
    (hE : 0<(C*periodicHamiltonian h N hN).trace.re) :
    periodicGap h N≤(C*(periodicHamiltonian h N hN*periodicHamiltonian h N hN)).trace.re/
      (C*periodicHamiltonian h N hN).trace.re := by
  rw [periodicGap,dif_pos hN]
  exact gap_le_positive_energy_ratio _ C (periodicHamiltonian_psd h hh N hN) hC hE

#print axioms positive_gap_polynomial_psd
#print axioms gap_le_positive_energy_ratio
#print axioms actual_periodic_gap_le_ratio
end B22Continuation.MPSPeriodicPositiveEnergyRatio
