import MPSRawWeightedBoundary

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 130000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawExplicitFeasibility
open B22Continuation.MPSWordNesting B22Continuation.MPSRawWeightedBoundary
open B22Continuation.MPSRawPrimalPositivity B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSOpenAtLength
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPaddingTransport
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem explicit_slack_identity (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :
    conservativeSlack h n hn (-(n-1 : ℕ)) (rawBoundary h n hn)=
      cutoffJ h n hn+openAt h n (by omega) := by
  unfold conservativeSlack
  rw [rawBoundary_identity]
  have he : (((-(n-1 : ℕ) : ℝ)) : ℂ)=-(n-1 : ℕ) := by simp
  rw [he,neg_smul,sub_neg_eq_add,Nat.cast_smul_eq_nsmul ℂ (n-1)]
  abel

/-- Every original conservative raw level is feasible, with a literal
Hermitian n-1-site boundary and delta=-(n-1). -/
theorem raw_values_nonempty (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 4≤n) :
    (conservativeValues h n hn).Nonempty := by
  refine ⟨-(n-1 : ℕ),rawBoundary h n hn,?_,?_⟩
  · exact (castMat_psd _ (weightedBoundary_psd h hh (n-3))).isHermitian
  · rw [explicit_slack_identity]
    exact cutoff_plus_open_psd h hh hup n hn

theorem raw_values_bounded_above (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hne : h≠0) (n : ℕ) (hn : 4≤n) : BddAbove (conservativeValues h n hn) := by
  refine ⟨B22Continuation.MPSPeriodicLiminfGap.periodicGap h (2*n),?_⟩
  rintro delta ⟨Y,hY,hcert⟩
  exact feasible_gap_bound h hh hne n hn delta Y hcert (2*n) le_rfl

theorem raw_optimum_isLUB (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 4≤n) :
    IsLUB (conservativeValues h n hn) (conservativeOptimum h n hn) :=
  isLUB_csSup (raw_values_nonempty h hh hup n hn) (raw_values_bounded_above h hh hne n hn)

#print axioms explicit_slack_identity
#print axioms raw_values_nonempty
#print axioms raw_values_bounded_above
#print axioms raw_optimum_isLUB
end B22Continuation.MPSRawExplicitFeasibility
