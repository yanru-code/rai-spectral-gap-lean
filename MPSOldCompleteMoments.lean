import MPSGeneralBufferEffectiveMoments
import MPSFullHamiltonianCPCompression
import MPSCoreInterfaceEnergyLocalization

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSOldCompleteMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFullHamiltonianCPCompression B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSArbitraryCoreCPCompression B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSTwoBufferWhitening B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSPhysicalWindowLocalization B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSPaddingTransport
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSActualOuterTrace
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem old_effective_action (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : B22Continuation.MPSWordSpan.wordSpan A (j+1)=⊤) :
    openAt h ((j+1)+(k+(j+1))) (by omega)*oldU A rho (j+1) k=
      physicalExtension j k (effectiveInput h k)*oldU A rho (j+1) k := by
  let N := (j+1)+(k+(j+1))
  let U := oldU A rho (j+1) k
  let f : Fin (k+1) → Fin (N-2+1) := fun i => ⟨i.val+j,by have:=i.isLt;dsimp [N];omega⟩
  let term := fun i : Fin (N-2+1) => physicalWindow h N (by dsimp [N];omega) i*U
  have hout : ∀ i : Fin (N-2+1),i∉Finset.univ.image f → term i=0 := by
    intro i hi
    have ho : (i.val < j) ∨ (j+k < i.val) := by
      by_contra hn
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val-j,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext;dsimp [f];omega
    exact outside_oldU_zero A rho hrho h hh hff j k hj hs i ho
  have hsum : (∑ i,term i)=∑ t,term (f t) := by
    calc
      _ = ∑ i ∈ Finset.univ.image f,term i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hnot
        exact hout i hnot
      _ = _ := Finset.sum_image (by
        intro i hi t ht he
        apply Fin.ext
        have hv := congrArg Fin.val he
        dsimp [f] at hv
        omega)
  rw [effectiveInput_physical]
  change openAt h N (by dsimp [N];omega)*U=_
  rw [openAt_window_sum,Matrix.sum_mul]
  change (∑ i,term i)=_
  rw [hsum]
  rw [effective_window_sum,Matrix.sum_mul]

theorem old_extension_mul (j k : ℕ)
    (X Y : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    physicalExtension j k (X*Y)=physicalExtension j k X*physicalExtension j k Y := by
  rw [physicalExtension_is_contiguous_window,physicalExtension_is_contiguous_window,
    physicalExtension_is_contiguous_window]
  have he : (X*Y).submatrix (effectiveWordOrder k) (effectiveWordOrder k)=
      X.submatrix (effectiveWordOrder k) (effectiveWordOrder k)*
        Y.submatrix (effectiveWordOrder k) (effectiveWordOrder k) := by
    rw [Matrix.submatrix_mul_equiv]
  rw [he,blockWindow_mul]

theorem old_complete_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : B22Continuation.MPSWordSpan.wordSpan A (j+1)=⊤) :
    let U := oldU A rho (j+1) k
    let H := openAt h ((j+1)+(k+(j+1))) (by omega)
    Uᴴ*(H*H)*U=
      (amplify (tensorChannel (endpointMap A false j (actualW rho))
        (endpointMap A true j (actualW rho))) (effectiveInput h k*effectiveInput h k)).submatrix coreOrder coreOrder := by
  let U := oldU A rho (j+1) k
  let H := openAt h ((j+1)+(k+(j+1))) (by omega)
  let B := physicalExtension j k (effectiveInput h k)
  have ha : H*U=B*U := old_effective_action A rho hrho h hh hff j k hj hs
  have hH : H.IsHermitian := (openAt_psd h hh _ (by omega)).isHermitian
  have hB : B.IsHermitian := by
    change Bᴴ=B
    dsimp only [B]
    rw [effectiveInput_physical,← blockWindow_star,(openAt_psd h hh (k+2) (by omega)).isHermitian.eq]
  have hb : Uᴴ*H=Uᴴ*B := by
    have he := congrArg Matrix.conjTranspose ha
    simpa only [Matrix.conjTranspose_mul,hH.eq,hB.eq] using he
  calc
    _ = (Uᴴ*H)*(H*U) := by simp only [U,H,Matrix.mul_assoc]
    _ = (Uᴴ*B)*(B*U) := by rw [ha,hb]
    _ = Uᴴ*physicalExtension j k (effectiveInput h k*effectiveInput h k)*U := by
      rw [old_extension_mul]
      simp only [B,Matrix.mul_assoc]
    _ = _ := arbitrary_oldU_CP_compression A rho j k _

theorem old_state_complete_moments (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : B22Continuation.MPSWordSpan.wordSpan A (j+1)=⊤)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ) :
    let U := oldU A rho (j+1) k
    let H := openAt h ((j+1)+(k+(j+1))) (by omega)
    (U*X*Uᴴ*H).trace=(X*(amplify (tensorChannel (endpointMap A false j (actualW rho))
      (endpointMap A true j (actualW rho))) (effectiveInput h k)).submatrix coreOrder coreOrder).trace ∧
    (U*X*Uᴴ*(H*H)).trace=(X*(amplify (tensorChannel (endpointMap A false j (actualW rho))
      (endpointMap A true j (actualW rho))) (effectiveInput h k*effectiveInput h k)).submatrix coreOrder coreOrder).trace := by
  have ht (O : Matrix (Word σ ((j+1)+(k+(j+1)))) (Word σ ((j+1)+(k+(j+1)))) ℂ) :
      (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*O).trace=
        (X*((oldU A rho (j+1) k)ᴴ*O*oldU A rho (j+1) k)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (oldU A rho (j+1) k)
      (X*(oldU A rho (j+1) k)ᴴ*O)
  constructor
  · rw [ht,full_Hamiltonian_CP_compression A rho hrho h hh hff j k hj hs]
  · rw [ht,old_complete_compression A rho hrho h hh hff j k hj hs]

#print axioms old_effective_action
#print axioms old_extension_mul
#print axioms old_complete_compression
#print axioms old_state_complete_moments
end B22Continuation.MPSOldCompleteMoments
