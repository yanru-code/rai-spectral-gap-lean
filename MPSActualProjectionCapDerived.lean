import MPSActualRetainedProjection

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualProjectionCapDerived
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSOpenAtLength B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSProjectionHilbertSchmidt B22Continuation.MPSPurificationNorms
open B22Continuation.MPSActualRetainedProjection B22Continuation.PSDTraceSupport
variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]

/-- Removes the scalar helper's positive-cap premise: positivity follows
from the SAME selected positive energy and retained budget. Also derives
pen>=0 from the original threshold, rather than adding it as an assumption. -/
theorem actual_retained_projection_original_thresholds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (U : Matrix (Word σ (s+(a+p)+1)) κ ℂ) (pen Rcal Bcap : ℝ)
    (hRcap : Rcal≤Bcap) (hpen16 : 16*Bcap^2≤pen) (hpen72 : 72≤pen)
    (hpos : 0<energy (openAt h (s+(a+p)+1) (by omega)) U)
    (hbudget : energy (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega)) U+
      pen*energy (rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep) U≤
      Rcal*energy (openAt h (s+(a+p)+1) (by omega)) U) :
    let H := openAt h (s+(a+p)+1) (by omega)
    let F := bufferFilter A s a p
    energy H U/2≤energy H (F*U) ∧ 0<energy H (F*U) ∧
      energy (H*H) (F*U)/energy H (F*U)≤Rcal+4*Bcap*(6+Bcap)^2/pen := by
  let H := openAt h (s+(a+p)+1) (by omega)
  have hH := (openAt_psd h hh (s+(a+p)+1) (by omega)).isHermitian
  have hc := re_inner_le_norm (𝕜:=ℂ) (vectorize U) (vectorize (H*U))
  change (⟪vectorize U,vectorize (H*U)⟫_ℂ).re≤‖vectorize U‖*‖vectorize (H*U)‖ at hc
  rw [inner_energy] at hc
  have hnormpos : 0<‖vectorize (H*U)‖ := by
    by_contra hn
    have hz : ‖vectorize (H*U)‖=0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [hz,mul_zero] at hc
    exact (not_le_of_gt hpos) hc
  have hM := norm_action_sq H U
  rw [hH.eq] at hM
  have hMpos : 0<energy (H*H) U := by rw [← hM];exact sq_pos_of_pos hnormpos
  have hW := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U)
    (rawBufferPenalty_psd A (s+a) h hh (s+(a+p)+1) hell hsep)
  change 0≤energy (rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep) U at hW
  have hp : 0≤pen := by linarith
  have hRpos : 0<Rcal := by
    have hpw := mul_nonneg hp hW
    change energy (H*H) U+_≤Rcal*energy H U at hbudget
    nlinarith only [hMpos,hpw,hbudget,hpos]
  have hcap : 0<Bcap := lt_of_lt_of_le hRpos hRcap
  exact actual_retained_projection A rho hrho h hh hup hff s a p hell hsep U pen Rcal Bcap hp hcap
    hRcap hpen16 hpen72 hpos hbudget

#print axioms actual_retained_projection_original_thresholds
end B22Continuation.MPSActualProjectionCapDerived
