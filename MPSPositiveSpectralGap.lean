import MPSFullKernelSpectralGap

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 35000
set_option autoImplicit false
namespace B22Continuation.MPSPositiveSpectralGap
open B22Continuation.MPSFullKernelSpectralGap B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSWordNesting
variable {i : Type*} [Fintype i] [DecidableEq i]

def positiveEigenvalues (H : Matrix i i ℂ) : Set ℝ :=
  {mu | 0<mu ∧ ∃ v : i → ℂ, v≠0 ∧ H*ᵥv=mu • v}

def positiveGap (H : Matrix i i ℂ) : ℝ := sInf (positiveEigenvalues H)

theorem eigenvalue_nonneg (H : Matrix i i ℂ) (hH : H.PosSemidef)
    (mu : ℝ) (v : i → ℂ) (hv : v≠0) (he : H*ᵥv=mu • v) : 0≤mu := by
  have hp := (Matrix.PosDef.one : (1 : Matrix i i ℂ).PosDef).dotProduct_mulVec_pos hv
  simp only [Matrix.one_mulVec] at hp
  have ht : 0<(star v ⬝ᵥ v).re := (Complex.pos_iff.mp hp).1
  have hh := hH.re_dotProduct_nonneg v
  rw [he,dotProduct_smul] at hh
  change 0≤((mu : ℂ)*(star v ⬝ᵥ v)).re at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hh
  by_contra hm
  exact not_lt_of_ge hh (mul_neg_of_neg_of_pos (lt_of_not_ge hm) ht)

theorem positiveGap_nonneg (H : Matrix i i ℂ) : 0≤positiveGap H := by
  by_cases he : (positiveEigenvalues H).Nonempty
  · exact le_csInf he (fun mu hm => hm.1.le)
  · simp [positiveGap,Set.not_nonempty_iff_eq_empty.mp he]

theorem positiveGap_le_eigenvalue (H : Matrix i i ℂ) (hH : H.PosSemidef)
    (mu : ℝ) (v : i → ℂ) (hmu : mu≠0) (hv : v≠0) (he : H*ᵥv=mu • v) :
    positiveGap H≤mu := by
  apply csInf_le (show BddBelow (positiveEigenvalues H) from ⟨0,fun x hx => hx.1.le⟩)
  exact ⟨lt_of_le_of_ne (eigenvalue_nonneg H hH mu v hv he) hmu.symm,v,hv,he⟩


#print axioms eigenvalue_nonneg
#print axioms positiveGap_nonneg
#print axioms positiveGap_le_eigenvalue
end B22Continuation.MPSPositiveSpectralGap
