import MPSConservativePeriodicSDP

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPeriodicCertificatePlacement B22Continuation.MPSPeriodicCoboundary
open B22Continuation.MPSPeriodicTranslationCounts B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSOriginalPeriodicGap B22Continuation.MPSPositiveSpectralGap
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

def conservativeSlack (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n)
    (delta : ℝ) (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ) :=
  cutoffJ h n hn-(delta : ℂ) • physicalWindow h n (by omega) 0+
    B22Continuation.MPSPaddingTransport.castMat (show (n-1)+1=n by omega)
      (embedLeft Y-embedRight Y)

theorem conservative_slack_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 4≤n) (delta : ℝ)
    (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ)
    (N : ℕ) (hvol : 2*n≤N) :
    periodicSum (conservativeSlack h n hn delta Y) N (by omega) (by omega)=
      periodicSum (cutoffJ h n hn) N (by omega) (by omega)-
        delta • periodicHamiltonian h N (by omega) := by
  letI : NeZero N := ⟨by omega⟩
  have he : periodicSum (conservativeSlack h n hn delta Y) N (by omega) (by omega)=
      periodicSum (cutoffJ h n hn) N (by omega) (by omega)-
        (delta : ℂ) • periodicSum (physicalWindow h n (by omega) 0) N (by omega) (by omega)+
        periodicSum (B22Continuation.MPSPaddingTransport.castMat (show (n-1)+1=n by omega)
          (embedLeft Y-embedRight Y)) N (by omega) (by omega) := by
    ext u v
    simp only [conservativeSlack,periodicSum,periodicPlacement,blockWindow,
      ← placementHom_apply,← castHom_apply,map_add,map_sub,map_smul,
      Matrix.sum_apply,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum]
  rw [he,periodicSum_cast,periodic_coboundary_zero Y (by omega),add_zero]
  have hp : periodicSum (physicalWindow h n (by omega) 0) N (by omega) (by omega)=
      periodicHamiltonian h N (by omega) := by
    unfold periodicSum periodicHamiltonian
    apply Finset.sum_congr rfl
    intro i hi
    rw [periodic_physicalWindow]
    simp only [Fin.val_zero,show (⟨0,by omega⟩ : Fin N)=0 from rfl,add_zero]
  rw [hp]
  rfl

/-- Original NN conservative certificate soundness, N>=2n, with the
entire omitted-pair remainder proved PSD. No MPS or uniqueness input. -/
theorem feasible_square_order (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (n : ℕ) (hn : 4≤n) (delta : ℝ)
    (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ)
    (hcert : (conservativeSlack h n hn delta Y).PosSemidef)
    (N : ℕ) (hvol : 2*n≤N) :
    (periodicHamiltonian h N (by omega)*periodicHamiltonian h N (by omega)-
      delta • periodicHamiltonian h N (by omega)).PosSemidef := by
  have hp := periodicSum_psd _ hcert N (by omega) (by omega)
  rw [conservative_slack_sum h n hn delta Y N hvol] at hp
  have hq := cutoff_complement_psd h hh n hn N hvol
  have he := hq.add hp
  convert he using 1 <;> abel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem polynomial_eigenvalue_bound (H : Matrix ι ι ℂ) (delta : ℝ)
    (hp : (H*H-delta • H).PosSemidef) (mu : ℝ) (hmu : 0<mu)
    (v : ι → ℂ) (hv : v≠0) (he : H*ᵥv=mu • v) : delta≤mu := by
  have hep : (H*H-delta • H)*ᵥv=(mu*mu-delta*mu) • v := by
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
      he,Matrix.mulVec_smul,smul_smul,← sub_smul]
  have hn := eigenvalue_nonneg _ hp _ v hv hep
  nlinarith

theorem feasible_gap_bound (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (n : ℕ) (hn : 4≤n) (delta : ℝ)
    (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ)
    (hcert : (conservativeSlack h n hn delta Y).PosSemidef)
    (N : ℕ) (hvol : 2*n≤N) : delta≤periodicGap h N := by
  obtain ⟨hpos,v,hv,he⟩ := (actual_gap_is_smallest_positive h hh hne N (by omega)).1
  exact polynomial_eigenvalue_bound _ delta (feasible_square_order h hh n hn delta Y hcert N hvol)
    _ hpos v hv he

def conservativeValues (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) : Set ℝ :=
  {delta | ∃ Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ,
    Y.IsHermitian ∧ (conservativeSlack h n hn delta Y).PosSemidef}
def conservativeOptimum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :=
  sSup (conservativeValues h n hn)

/-- Soundness for the actual supremum, without assuming attainment or
relative compactness of the original energy-normalized dual feasible set. -/
theorem conservative_optimum_gap_bound (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (n : ℕ) (hn : 4≤n)
    (N : ℕ) (hvol : 2*n≤N) : conservativeOptimum h n hn≤periodicGap h N := by
  by_cases hs : (conservativeValues h n hn).Nonempty
  · apply csSup_le hs
    rintro delta ⟨Y,hY,hcert⟩
    exact feasible_gap_bound h hh hne n hn delta Y hcert N hvol
  · have he : conservativeValues h n hn=∅ := Set.not_nonempty_iff_eq_empty.mp hs
    simpa only [conservativeOptimum,he,Real.sSup_empty] using periodicGap_nonneg h N

#print axioms conservative_slack_sum
#print axioms feasible_square_order
#print axioms polynomial_eigenvalue_bound
#print axioms feasible_gap_bound
#print axioms conservative_optimum_gap_bound
end B22Continuation.MPSConservativeSoundness
