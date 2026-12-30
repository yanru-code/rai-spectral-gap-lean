import MPSSecondMomentScalar

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 190000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawSecondMomentBound
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSRawPairPlacement B22Continuation.MPSRawCorrelationMoments
open B22Continuation.MPSRawPrimalPositivity B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSSecondMomentScalar
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSPeriodicPolynomialGeometry B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicOBCRestriction B22Continuation.PSDTraceSupport
open B22Continuation.MPSOpenAtLength B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSRawNearOptimalFace B22Continuation.MPSGroundProjection
open B22Continuation.MPSRawSDPLinearCoordinates B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSCanonicalState B22Continuation.MPSBetaOptimization
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem physical_far_product_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (t : ℕ) (ht : 2≤t) (hfit : t<n) :
    (physicalWindow h (n+1) (by omega) 0*physicalWindow h (n+1) (by omega) ⟨t,by omega⟩).PosSemidef := by
  letI : NeZero (n+1) := ⟨by omega⟩
  have hp := separated_periodic_product_psd h hh (n+1) (by omega) t ht (by omega) 0
  have hz := periodicBond_eq_window h (n+1) (by omega) (0 : Fin (n+1-2+1))
  simp only [Fin.val_zero,show (⟨0,by omega⟩ : Fin (n+1))=0 from rfl] at hz
  rw [zero_add,hz,periodicBond_eq_window h (n+1) (by omega) ⟨t,by omega⟩] at hp
  exact hp

theorem far_correlation_bounds (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C ∈ fullRawFeasible h n hn) (t : ℕ) (ht : 2≤t) (hfit : t<n) :
    0≤rawCorrelation h n hn C t ∧ rawCorrelation h n hn C t≤1 := by
  let A := physicalWindow h (n+1) (by omega) 0
  let B := physicalWindow h (n+1) (by omega) ⟨t,by omega⟩
  have hp := physical_far_product_psd h hh n hn t ht hfit
  have hlo := trace_pairing_re_nonneg hC.1 hp
  have hBA : B*A=A*B := by
    have he := hp.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul,
      (physicalWindow_psd h hh (n+1) (by omega) 0).isHermitian.eq,
      (physicalWindow_psd h hh (n+1) (by omega) ⟨t,by omega⟩).isHermitian.eq] using he
  have hc : Commute A (1-B) := by
    change _=_
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    rw [hBA]
  have hprod := Matrix.nonneg_iff_posSemidef.mp (hc.mul_nonneg
    (physicalWindow_psd h hh (n+1) (by omega) 0).nonneg
    (physicalWindow_upper h hup (n+1) (by omega) ⟨t,by omega⟩).nonneg)
  have hhi := trace_pairing_re_nonneg hC.1 hprod
  have hnorm : (C*A).trace.re=1 := by simpa only [Complex.one_re] using congrArg Complex.re hC.2.1
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re] at hhi
  rw [hnorm] at hhi
  rw [rawCorrelation,dif_pos hfit]
  exact ⟨hlo,by linarith⟩

theorem adjacent_correlation_lower (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C ∈ fullRawFeasible h n hn) : -1≤rawCorrelation h n hn C 1 := by
  let B := physicalWindow h (n+1) (by omega)
  let j : Fin (n+1-2+1) := ⟨1,by omega⟩
  have hb (i : Fin (n+1-2+1)) : (B i).IsHermitian := (physicalWindow_psd h hh (n+1) (by omega) i).isHermitian
  have hmul (i : Fin (n+1-2+1)) : physicalWindow (h*h) (n+1) (by omega) i=B i*B i :=
    B22Continuation.MPSCoreInterfaceEnergyLocalization.blockWindow_mul h h (by omega) i
  have he := physical_pairing_constant (h*h) n hn C hC.2.2 j
  simp_rw [hmul] at he
  have he' := congrArg Complex.re he
  have ha := trace_pairing_re_nonneg hC.1
    (contraction_minus_square (B 0) (physicalWindow_psd h hh (n+1) (by omega) 0)
      (physicalWindow_upper h hup (n+1) (by omega) 0))
  have hnorm : (C*B 0).trace.re=1 := by simpa only [Complex.one_re] using congrArg Complex.re hC.2.1
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,hnorm] at ha
  have hp := trace_pairing_re_nonneg hC.1 (Matrix.posSemidef_conjTranspose_mul_self (B 0+B j))
  have hs : (B 0+B j)ᴴ*(B 0+B j)=B 0*B 0+B j*B j+(B 0*B j+B j*B 0) := by
    rw [Matrix.conjTranspose_add,(hb 0).eq,(hb j).eq]
    noncomm_ring
  rw [hs] at hp
  simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re] at hp
  have hdir : (C*(B 0*B j)).trace.re=rawCorrelation h n hn C 1 := by
    rw [rawCorrelation,dif_pos (show 1<n by omega)]
  have hrev : (C*(B j*B 0)).trace.re=rawCorrelation h n hn C 1 := by
    rw [real_trace_swap C _ _ hC.1.isHermitian (hb j) (hb 0),hdir]
  rw [he',hdir,hrev] at hp
  linarith

/-- Actual original raw second-moment bound with the exact constant four,
all cross terms and the conservative endpoint convention. -/
theorem full_raw_second_moment_bound (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C ∈ fullRawFeasible h n hn) :
    (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
      (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4 := by
  rw [actual_second_moment_count h hh n hn C hC.1.isHermitian hC.2.2,
    actual_cutoff_objective h hh n hn C hC.1.isHermitian]
  apply full_scalar_second_bound _ n hn (adjacent_correlation_lower h hh hup n hn C hC)
  · intro t ht htn
    exact (far_correlation_bounds h hh hup n hn C hC t ht (by omega)).1
  · exact (far_correlation_bounds h hh hup n hn C hC (n-1) (by omega) (by omega)).2

variable {b : Type*} [Fintype b] [DecidableEq b]
theorem actual_near_optimal_second_moments (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n) (zeta : ℝ) (hzeta : 0<zeta) :
    ∃ C ∈ rawFeasible A n (prefixH h hh n hn),
      (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta ∧
      (C*openAt h (n+1) (by omega)).trace=(n : ℂ) ∧
      (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
        (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4 := by
  obtain ⟨Y,hY,hcert,hglb,hnear⟩ := original_raw_strong_duality h hh hne hup n hn
  obtain ⟨C,hC,hval⟩ := hnear zeta hzeta
  obtain ⟨hface,hobj⟩ := full_raw_to_face A rho hrho h hh hup hff n hn C hC
  obtain ⟨hE,hM⟩ := face_preserves_first_second_moments A rho hrho h hh hff n hn C
  refine ⟨_,hface,?_,?_,?_⟩
  · rwa [hobj]
  · rw [hE]
    exact full_raw_first_moment h n hn C hC
  · rw [hM,hobj]
    exact full_raw_second_moment_bound h hh hup n hn C hC

#print axioms physical_far_product_psd
#print axioms far_correlation_bounds
#print axioms adjacent_correlation_lower
#print axioms full_raw_second_moment_bound
#print axioms actual_near_optimal_second_moments
end B22Continuation.MPSRawSecondMomentBound
