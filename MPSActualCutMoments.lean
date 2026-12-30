import MPSPhysicalCoreCommutation

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 600000
set_option autoImplicit false
namespace B22Continuation.MPSActualCutMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSActualBufferGeometry B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSPhysicalCoreCommutation
open B22Continuation.MPSCutProjectionAlgebra B22Continuation.MPSCutMomentBounds
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSCanonicalState
open B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- GEO-02: all cut-geometry premises are derived from literal physical terms,
local FF canonical tensor data, and disjoint lengths. No OBC kernel matching,
commutation, annihilation or energy-moment bound is assumed. -/
theorem actual_first_second_moments (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (s a p : ℕ) (hell : 2 ≤ s+a) (hsep : 2*(s+a)+2 ≤ s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)))
    (hzero : openAt h (s+(a+p)+1) (by omega)*C=0) :
    let rho := normalizedDensity C
    let F := bufferFilter A s a p
    let H := openAt h (s+(a+p)+1) (by omega)
    (F*rho*F*H).trace.re ≤ 2*(rho*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re ∧
    (F*rho*F*(H*H)).trace.re ≤ 4*(rho*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re := by
  let rho := normalizedDensity C
  let F := bufferFilter A s a p
  let H := openAt h (s+(a+p)+1) (by omega)
  let L := KL h (s+a) (s+(a+p)+1) (by omega)
  let K := K0 h (s+a) (s+(a+p)+1) (by omega)
  let T := KR h (s+a) (s+(a+p)+1) (by omega)
  let X := BL h (s+a) (s+(a+p)+1) hell hsep
  let Y := BR h (s+a) (s+(a+p)+1) hell hsep
  have ht := raw_trace_positive A (s+(a+p)) _ C hC
  have hrho := (normalized_psd_trace C hC.1 (fun hz => by simpa [hz] using ht)).1
  have hdis : 2*(s+a) ≤ s+(a+p)+1 := by omega
  have hp := actual_bufferFilter_projection A s a p hdis
  have hregions := physical_regions_psd h hh (s+a) (s+(a+p)+1) (by omega)
  have hcuts := physical_cuts_bounds h hh hup (s+a) (s+(a+p)+1) hell hsep
  have hcon := sum_of_two_contractions X Y hcuts.1 hcuts.2.1 hcuts.2.2.1 hcuts.2.2.2
  have habs := actual_buffer_regions_filter_zero A rho0 hrho0 h hh hff s a p hell hdis
  have hcomm := actual_core_filter_commute A h s a p hell hsep
  have hdecomp : H=L+K+T+(X+Y) := physical_cut_decomposition h (s+a) (s+(a+p)+1) hell hsep
  have hnormzero : H*rho=0 := by
    simp only [H,rho,normalizedDensity,Matrix.mul_smul,hzero,smul_zero]
  have hz : (X+Y)*rho=0 ∧ (L+K+T)*F*rho=0 := by
    apply cut_decomposition_zero rho L K T X Y F hrho hregions.1 hregions.2.1
      hregions.2.2 hcuts.1 hcuts.2.1
    · rw [← hdecomp]; exact hnormzero
    · exact habs.1
    · exact habs.2
    · exact hcomm
  have hHP : H*F*rho=(X+Y)*F*rho := by
    rw [hdecomp,Matrix.add_mul,Matrix.add_mul,hz.2,zero_add]
  have hm := cut_first_second_moments rho H (X+Y) F hrho
    (openAt_psd h hh (s+(a+p)+1) (by omega)).isHermitian hcon.1 hp.1 hp.2 hz.1 hHP hcon.2
  have hmass := actual_joint_mass A s a p hdis rho hrho
  have htrace := congrArg Complex.re (projection_trace_decomposition rho F hp.2)
  rw [Complex.sub_re] at htrace
  have hw : (rho*(1-F)).trace.re ≤ (rho*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re := by
    linarith
  exact ⟨le_trans hm.1 (mul_le_mul_of_nonneg_left hw (by norm_num)),
    le_trans hm.2 (mul_le_mul_of_nonneg_left hw (by norm_num))⟩

#print axioms actual_first_second_moments
end B22Continuation.MPSActualCutMoments
