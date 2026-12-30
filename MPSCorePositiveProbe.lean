import MPSActualPeriodicGluing
import MPSLocalExcitationPreparation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCorePositiveProbe
open B22Continuation.MPSWordNesting B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSOpenAtLength
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSWhitenedGroundProjection
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSNormalizedBuffer
open B22Continuation.PSDTraceSupport B22Continuation.MPSPhysicalEndpointCompression
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSTensorBlockPlacement
open B22Continuation.MPSPeriodicWindowGeometry
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def coreProbe (ell k : ℕ) (B : Matrix (Word σ k) (Word σ k) ℂ) :=
  (((1 : Matrix (Word σ ell) (Word σ ell) ℂ) ⊗ₖ B) ⊗ₖ
    (1 : Matrix (Word σ ell) (Word σ ell) ℂ)).submatrix (tripleSplit ell k) (tripleSplit ell k)

theorem core_probe_block (ell k : ℕ) (B : Matrix (Word σ k) (Word σ k) ℂ) :
    coreProbe ell k B=blockWindow B (ell+(k+ell)) (by omega) ⟨ell,by omega⟩ := by
  have hm (u : Word σ (ell+(k+ell))) :
      (tripleSplit ell k u).1.2=segmentWord ell k (by omega) u := rfl
  have hrcoord (u : Word σ (ell+(k+ell))) (i : Fin ell) :
      (tripleSplit ell k u).2 i=u ⟨ell+k+i.val,by have:=i.isLt;omega⟩ := by
    apply congrArg u
    apply Fin.ext
    simp [tripleSplit,Fin.appendEquiv]
    <;> omega
  have ho (u v : Word σ (ell+(k+ell))) :
      OutsideEqual k ell u v ↔
        (tripleSplit ell k u).1.1=(tripleSplit ell k v).1.1 ∧
        (tripleSplit ell k u).2=(tripleSplit ell k v).2 := by
    constructor
    · intro h
      constructor
      · funext i
        exact h ⟨i.val,by have:=i.isLt;omega⟩ (Or.inl i.isLt)
      · funext i
        rw [hrcoord,hrcoord]
        exact h ⟨ell+k+i.val,by have:=i.isLt;omega⟩ (Or.inr (by change ell+k≤ell+k+i.val;omega))
    · rintro ⟨hl,hr⟩ i (hi | hi)
      · exact congrFun hl ⟨i.val,hi⟩
      · have hv := congrFun hr ⟨i.val-(ell+k),by have:=i.isLt;omega⟩
        rw [hrcoord,hrcoord] at hv
        simpa only [Nat.add_sub_of_le hi] using hv
  ext u v
  rw [blockWindow_entry]
  simp only [coreProbe,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hm,ho,Fin.val_mk]
  split_ifs <;> simp_all [Matrix.one_apply]

theorem old_core_probe_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ell k : ℕ) (B : Matrix (Word σ k) (Word σ k) ℂ) :
    (oldU A rho ell k)ᴴ*coreProbe ell k B*oldU A rho ell k=
      (((actualU A rho ell)ᴴ*actualU A rho ell) ⊗ₖ B) ⊗ₖ
        ((actualU A rho ell)ᴴ*actualU A rho ell) := by
  rw [coreProbe,reindexed_compression]
  have he : (oldU A rho ell k).submatrix (tripleSplit ell k).symm id=
      (actualU A rho ell ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ actualU A rho ell := by
    ext z a
    simp only [oldU,Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
  rw [he]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem obc_minus_bond_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (hN : 2≤N) (i : Fin (N-2+1)) :
    (openAt h N hN-physicalWindow h N hN i).PosSemidef := by
  have he : openAt h N hN-physicalWindow h N hN i=
      ∑ t ∈ Finset.univ.erase i,physicalWindow h N hN t := by
    rw [openAt_window_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    abel
  rw [he]
  exact Matrix.posSemidef_sum _ (fun t ht => physicalWindow_psd h hh N hN t)

/-- A fixed positive-energy probe is derived from the nonzero local h and
the injective buffers; it is not an additional physical assumption. -/
theorem old_identity_energy_pos [Nonempty b] (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ell : ℕ)
    (hs : B22Continuation.MPSWordSpan.wordSpan A ell=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0) :
    0<(oldU A rho ell 2*(oldU A rho ell 2)ᴴ*
      openAt h (ell+(2+ell)) (by omega)).trace.re := by
  let U := oldU A rho ell 2
  let G := (actualU A rho ell)ᴴ*actualU A rho ell
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hGne : G≠0 := (full_column_gram_isUnit _ (actualU_injective A rho hrho ell hs)).ne_zero
  have hGt := psd_trace_re_pos G hG hGne
  have hht := psd_trace_re_pos h hh hne
  have hGi : G.trace.im=0 := (Complex.nonneg_iff.mp hG.trace_nonneg).2.symm
  have hhi : h.trace.im=0 := (Complex.nonneg_iff.mp hh.trace_nonneg).2.symm
  have hp : 0<(((G ⊗ₖ h) ⊗ₖ G).trace).re := by
    rw [Matrix.trace_kronecker,Matrix.trace_kronecker]
    simp only [Complex.mul_re,Complex.mul_im,hGi,hhi,mul_zero,zero_mul,sub_zero,zero_add]
    exact mul_pos (mul_pos hGt hht) hGt
  have hc : (U*Uᴴ*coreProbe ell 2 h).trace.re=(((G ⊗ₖ h) ⊗ₖ G).trace).re := by
    have ht := Matrix.trace_mul_comm U (Uᴴ*coreProbe ell 2 h)
    have he := old_core_probe_compression A rho ell 2 h
    simpa only [U,G,Matrix.mul_assoc,he] using congrArg Complex.re ht
  have hb : (coreProbe ell 2 h)=physicalWindow h (ell+(2+ell)) (by omega) ⟨ell,by omega⟩ := by
    rw [core_probe_block]
    rfl
  have hl := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U)
    (obc_minus_bond_psd h hh (ell+(2+ell)) (by omega) ⟨ell,by omega⟩)
  rw [← hb] at hl
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at hl
  change 0<(U*Uᴴ*openAt h (ell+(2+ell)) (by omega)).trace.re
  linarith

#print axioms core_probe_block
#print axioms old_core_probe_compression
#print axioms obc_minus_bond_psd
#print axioms old_identity_energy_pos
end B22Continuation.MPSCorePositiveProbe
