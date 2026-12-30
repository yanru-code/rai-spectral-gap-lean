import MPSRawSecondMomentBound

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 170000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawFixedCertificate
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSRawPairPlacement B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawSecondMomentBound
open B22Continuation.MPSLocalParent B22Continuation.MPSOpenAtLength
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSPaddingTransport
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSManuscriptBeta B22Continuation.PSDTraceSupport
open B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem block_trace_openAt {s : ℕ} (B : Matrix (Word σ s) (Word σ s) ℂ)
    (R : ℕ) (hR : s≤R) (n : ℕ) (hfit : R≤n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hc : traceLeft C=traceRight C) :
    (C*blockWindow (openAt B R hR) (n+1) hfit 0).trace=
      (R-s+1 : ℕ)*(C*blockWindow B (n+1) (by omega) 0).trace := by
  change (C*blockWindow (castMat (show s+(R-s)=R by omega) (openHamiltonian B (R-s))) (n+1) hfit 0).trace=_
  rw [block_base_cast,openHamiltonian,blockWindow_sum,Matrix.mul_sum,Matrix.trace_sum]
  have hw (j : Fin (R-s+1)) :
      blockWindow (window B (R-s) j) (n+1) (by omega) ⟨0,by omega⟩=
        blockWindow B (n+1) (by omega) ⟨j.val,by have:=j.isLt;omega⟩ := by
    rw [block_window_nested]
    simp only [Fin.val_mk,Nat.add_zero]
  change (∑ j : Fin (R-s+1),
    (C*blockWindow (window B (R-s) j) (n+1) (by omega) ⟨0,by omega⟩).trace)=_
  trans ∑ _j : Fin (R-s+1),(C*blockWindow B (n+1) (by omega) 0).trace
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hw]
    exact block_pairing_constant B n (by omega) C hc _
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem block_trace_coboundary_zero {r : ℕ} (Y : Matrix (Word σ r) (Word σ r) ℂ)
    (n : ℕ) (hfit : r+1≤n+1) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (hc : traceLeft C=traceRight C) :
    (C*blockWindow (embedLeft Y-embedRight Y) (n+1) hfit 0).trace=0 := by
  have he : blockWindow (embedLeft Y-embedRight Y) (n+1) hfit 0=
      blockWindow (embedLeft Y) (n+1) hfit 0-blockWindow (embedRight Y) (n+1) hfit 0 := by
    simp only [blockWindow,← placementHom_apply,← castHom_apply,map_sub]
  rw [he,Matrix.mul_sub,Matrix.trace_sub]
  have hL : embedLeft Y=window Y 1 (1 : Fin 2) := rfl
  have hR : embedRight Y=window Y 1 (0 : Fin 2) := rfl
  rw [hL,hR,block_window_nested,block_window_nested]
  apply sub_eq_zero.mpr
  exact (block_pairing_constant Y n (by omega) C hc _).trans
    (block_pairing_constant Y n (by omega) C hc _).symm

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- One fixed original finite certificate bounds the canonical local
defect of every larger full raw dual matrix. The bound is independent of
the larger block and Tr(C); no uniform-in-R beta lower bound is used. -/
theorem fixed_certificate_density_bound (A : σ → Matrix b b ℂ) (s r : ℕ) (hR : s≤r+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤r+1)
    (kappa : ℝ) (hkappa : 0<kappa) (Y : Matrix (Word σ r) (Word σ r) ℂ)
    (hcert : (manuscriptSlack A s r hR h h2R kappa Y).PosSemidef)
    (n : ℕ) (hn : 3≤n) (hfit : r+1≤n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ fullRawFeasible h n hn) :
    (C*blockWindow (manuscriptQ A s) (n+1) (by omega) 0).trace.re≤
      (r : ℝ)/(kappa*(r+1-s+1 : ℕ)) := by
  have hplace : (blockWindow (manuscriptSlack A s r hR h h2R kappa Y) (n+1) hfit 0).PosSemidef :=
    castMat_psd _ (window_psd hcert ((n+1)-(r+1)) 0)
  have hp := trace_pairing_re_nonneg hC.1 hplace
  have he : (C*blockWindow (manuscriptSlack A s r hR h h2R kappa Y) (n+1) hfit 0).trace=
      (C*blockWindow (openAt h (r+1) h2R) (n+1) hfit 0).trace-
      (kappa : ℂ)*(C*blockWindow (manuscriptG A s r hR) (n+1) hfit 0).trace+
      (C*blockWindow (embedLeft Y-embedRight Y) (n+1) hfit 0).trace := by
    simp only [manuscriptSlack,blockWindow,← placementHom_apply,← castHom_apply,
      map_add,map_sub,map_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  have hH : (C*blockWindow (openAt h (r+1) h2R) (n+1) hfit 0).trace=(r : ℂ) := by
    rw [block_trace_openAt h (r+1) h2R n hfit C hC.2.2]
    have hnorm : (C*blockWindow h (n+1) (by omega) 0).trace=1 := hC.2.1
    rw [hnorm,mul_one]
    congr 1
    omega
  have hG := block_trace_openAt (manuscriptQ A s) (r+1) hR n hfit C hC.2.2
  change (C*blockWindow (manuscriptG A s r hR) (n+1) hfit 0).trace=_ at hG
  rw [he,hH,hG,block_trace_coboundary_zero Y n hfit C hC.2.2] at hp
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.zero_re,
    mul_zero,zero_mul,sub_zero,add_zero] at hp
  have hden : (0 : ℝ)<kappa*(r+1-s+1 : ℕ) := mul_pos hkappa (by positivity)
  apply (le_div_iff₀ hden).mpr
  nlinarith

#print axioms block_trace_openAt
#print axioms block_trace_coboundary_zero
#print axioms fixed_certificate_density_bound
end B22Continuation.MPSRawFixedCertificate
