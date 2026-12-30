import MPSPeriodicPositiveEnergyRatio

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSGroundProjection
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawNearOptimalFace
open B22Continuation.MPSRawSDPLinearCoordinates B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSPhysicalWindowLocalization B22Continuation.MPSRightBufferBound
open B22Continuation.MPSOpenAtLength B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalDensity B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSPhysicalBufferAnnihilation
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem full_window_pairing_constant {s k : ℕ} (B : Matrix (Word σ s) (Word σ s) ℂ)
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ)
    (hcons : traceLeft C=traceRight C) (i : Fin (k+2)) :
    (C*window B (k+1) i).trace=(C*window B (k+1) 0).trace := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hp : (C*(embedLeft (window B k j)-embedRight (window B k j))).trace=0 := by
      change (C*coboundary (window B k j)).trace=0
      rw [← B22Continuation.MPSProjectedConsistency.coboundary_pairing C (window B k j),hcons,sub_self,
        Matrix.zero_mul,Matrix.trace_zero]
    rw [Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero] at hp
    rw [window_succ,hp,embedRight_window]
    exact ih

theorem physical_pairing_constant (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hcons : traceLeft C=traceRight C) (i : Fin (n+1-2+1)) :
    (C*physicalWindow h (n+1) (by omega) i).trace=
      (C*physicalWindow h (n+1) (by omega) 0).trace := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    let t : Fin (n-2+1) := ⟨j.val,by have:=j.isLt; omega⟩
    let B := physicalWindow h n (by omega) t
    have hp : (C*(embedLeft B-embedRight B)).trace=0 := by
      change (C*coboundary B).trace=0
      rw [← B22Continuation.MPSProjectedConsistency.coboundary_pairing C B,hcons,sub_self,
        Matrix.zero_mul,Matrix.trace_zero]
    rw [Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero] at hp
    have hL : embedLeft B=physicalWindow h (n+1) (by omega) ⟨j.val+1,by omega⟩ :=
      physicalWindow_suffix_pad h n 1 (by omega) t
    have hR : embedRight B=physicalWindow h (n+1) (by omega) ⟨j.val,by omega⟩ :=
      physicalWindow_prefix_pad h n 1 (by omega) t
    rw [hL,hR] at hp
    exact hp.trans ih

/-- Literal full first moment of an energy-normalized original raw dual
matrix; C is not trace-normalized. There are exactly n bonds. -/
theorem full_raw_first_moment (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hC : C ∈ fullRawFeasible h n hn) : (C*openAt h (n+1) (by omega)).trace=(n : ℂ) := by
  rw [openAt_window_sum,Matrix.mul_sum,Matrix.trace_sum]
  simp_rw [physical_pairing_constant h n hn C hC.2.2,hC.2.1]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
  congr 1
  omega

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- Both full energy moments are preserved exactly under Q-face
compression. H*H contains all cross terms; no first-moment square occurs. -/
theorem face_preserves_first_second_moments (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (n : ℕ) (hn : 3≤n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    let Q := excitedProjection A (n+1)
    let H := openAt h (n+1) (by omega)
    (Q*C*Q*H).trace=(C*H).trace ∧ (Q*C*Q*(H*H)).trace=(C*(H*H)).trace := by
  let Q := excitedProjection A (n+1)
  let H := openAt h (n+1) (by omega)
  have hH : H=Q*H*Q := by
    have hff' : (h*density A 2 (virtualWeight rho)).trace=0 := by rwa [← localDensity_eq_gram]
    exact openAt_on_face A h hh (virtualWeight rho)
      (B22Continuation.MPSCanonicalDensity.virtualWeight_posDef rho hrho) hff' (n+1) (by omega)
  have hQQ := excitedProjection_idempotent A (n+1)
  obtain ⟨hQH,hHQ⟩ := B22Continuation.PSDTraceSupport.face_left_right hQQ hH
  have hHH : H*H=Q*(H*H)*Q := by
    rw [← Matrix.mul_assoc, hQH,Matrix.mul_assoc,hHQ]
  exact ⟨face_trace_pairing Q C H (excitedProjection_hermitian A (n+1)) hH,
    face_trace_pairing Q C (H*H) (excitedProjection_hermitian A (n+1)) hHH⟩

#print axioms full_window_pairing_constant
#print axioms physical_pairing_constant
#print axioms full_raw_first_moment
#print axioms face_preserves_first_second_moments
end B22Continuation.MPSRawMomentTransport
