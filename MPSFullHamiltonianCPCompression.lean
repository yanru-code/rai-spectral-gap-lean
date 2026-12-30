import MPSActualInterfaceCompression
import MPSPhysicalFilteredPullback

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSFullHamiltonianCPCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSArbitraryCoreCPCompression
open B22Continuation.MPSTwoBufferPhysicalCompression B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSLocalParent
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSOpenAtLength
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSGroundProjection
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSActualOuterTrace B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSDisjointPadding
open B22Continuation.MPSPhysicalFilteredPullback
open B22Continuation.MPSPhysicalCutDecomposition
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- The two end-ground supports are derived from the actual U/V factorization. -/
theorem oldU_end_ground_support (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ell k : ℕ) (hs : wordSpan A ell=⊤) :
    rightPad (groundProjection A ell) (k+ell)*oldU A rho ell k=oldU A rho ell k ∧
    leftPad (groundProjection A ell) (k+ell)*oldU A rho ell k=oldU A rho ell k := by
  let L := rightPad (groundProjection A ell) (k+ell)
  let R := leftPad (groundProjection A ell) (k+ell)
  let U := oldU A rho ell k
  have hL : L*L=L := by rw [← rightPad_mul,groundProjection_idempotent]
  have hR : R*R=R := by rw [← leftPad_mul,groundProjection_idempotent]
  have hc : L*R=R*L := disjoint_end_padding_commute _ _ (k+ell) (by omega)
  have hu : L*R*U=U := by
    change endFilter A ell k*oldU A rho ell k=oldU A rho ell k
    rw [← actual_endFilter_factor A rho hrho ell k hs,Matrix.mul_assoc,
      oldVU A rho hrho ell k hs,Matrix.mul_one]
  constructor
  · change L*U=U
    calc
      _ = L*(L*R*U) := congrArg (fun Z => L*Z) hu.symm
      _ = L*R*U := by simp only [← Matrix.mul_assoc,hL]
      _ = U := hu
  · change R*U=U
    calc
      _ = R*(L*R*U) := congrArg (fun Z => R*Z) hu.symm
      _ = (R*L)*R*U := by simp only [Matrix.mul_assoc]
      _ = (L*R)*R*U := by rw [← hc]
      _ = L*R*U := by simp only [Matrix.mul_assoc,hR]
      _ = U := hu

theorem outside_oldU_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : wordSpan A (j+1)=⊤)
    (i : Fin (((j+1)+(k+(j+1)))-2+1)) (hi : (i.val < j) ∨ (j+k < i.val)) :
    physicalWindow h ((j+1)+(k+(j+1))) (by omega) i*oldU A rho (j+1) k=0 := by
  have hu := oldU_end_ground_support A rho hrho (j+1) k hs
  have hp := padded_local_ground_zero A rho hrho h hh hff (j+1) (k+(j+1)) hj
  rcases hi with hi | hi
  · let t : Fin ((j+1)-2+1) := ⟨i.val,by omega⟩
    have hz := (hp t).1
    rw [show 1-rightPad (excitedProjection A (j+1)) (k+(j+1))=
      rightPad (groundProjection A (j+1)) (k+(j+1)) by
      rw [excitedProjection,rightPad_sub,rightPad_one,sub_sub_cancel]] at hz
    have hwin := physicalWindow_prefix_pad h (j+1) (k+(j+1)) hj t
    have he : (⟨t.val,by omega⟩ : Fin (((j+1)+(k+(j+1)))-2+1))=i := Fin.ext rfl
    rw [hwin,he] at hz
    calc
      _ = physicalWindow h ((j+1)+(k+(j+1))) (by omega) i*
          (rightPad (groundProjection A (j+1)) (k+(j+1))*oldU A rho (j+1) k) :=
        congrArg (fun Z => physicalWindow h ((j+1)+(k+(j+1))) (by omega) i*Z) hu.1.symm
      _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]
  · let t : Fin ((j+1)-2+1) := ⟨i.val-(k+(j+1)),by have:=i.isLt; omega⟩
    have hz := (hp t).2
    rw [show 1-leftPad (excitedProjection A (j+1)) (k+(j+1))=
      leftPad (groundProjection A (j+1)) (k+(j+1)) by
      rw [excitedProjection,leftPad_sub,leftPad_one,sub_sub_cancel]] at hz
    have hwin := physicalWindow_suffix_pad h (j+1) (k+(j+1)) hj t
    have he : (⟨t.val+(k+(j+1)),by omega⟩ : Fin (((j+1)+(k+(j+1)))-2+1))=i := by
      apply Fin.ext; dsimp [t]; omega
    rw [hwin,he] at hz
    calc
      _ = physicalWindow h ((j+1)+(k+(j+1))) (by omega) i*
          (leftPad (groundProjection A (j+1)) (k+(j+1))*oldU A rho (j+1) k) :=
        congrArg (fun Z => physicalWindow h ((j+1)+(k+(j+1))) (by omega) i*Z) hu.2.symm
      _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem effective_window_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    blockWindow (openAt h (k+2) (by omega)) ((j+1)+(k+(j+1))) (by omega) ⟨j,by omega⟩=
      ∑ i : Fin (k+1),physicalWindow h ((j+1)+(k+(j+1))) (by omega) ⟨i.val+j,by omega⟩ := by
  rw [openAt_window_sum,blockWindow_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact block_physicalWindow h (k+2) ((j+1)+(k+(j+1))) (by omega) (by omega) i ⟨j,by omega⟩

/-- Compression of the FULL original OBC Hamiltonian equals the finite
two-interface CP input. No energy estimate or support condition is assumed. -/
theorem full_Hamiltonian_CP_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) (hj : 2≤j+1)
    (hs : wordSpan A (j+1)=⊤) :
    (oldU A rho (j+1) k)ᴴ*openAt h ((j+1)+(k+(j+1))) (by omega)*oldU A rho (j+1) k=
      (amplify (tensorChannel (endpointMap A false j (actualW rho))
        (endpointMap A true j (actualW rho))) (effectiveInput h k)).submatrix coreOrder coreOrder := by
  let N := (j+1)+(k+(j+1))
  let U := oldU A rho (j+1) k
  let f : Fin (k+1) → Fin (N-2+1) := fun i => ⟨i.val+j,by have:=i.isLt; dsimp [N]; omega⟩
  let term : Fin (N-2+1) → Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ :=
    fun i => Uᴴ*physicalWindow h N (by dsimp [N]; omega) i*U
  have hout : ∀ i : Fin (N-2+1), i∉Finset.univ.image f → term i=0 := by
    intro i hi
    have ho : (i.val < j) ∨ (j+k < i.val) := by
      by_contra hn
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val-j,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext; dsimp [f]; omega
    have hz := outside_oldU_zero A rho hrho h hh hff j k hj hs i ho
    dsimp [term,U]
    rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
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
  calc
    _ = ∑ i,term i := by rw [openAt_window_sum,Matrix.mul_sum,Matrix.sum_mul]
    _ = ∑ t,term (f t) := hsum
    _ = Uᴴ*blockWindow (openAt h (k+2) (by omega)) N (by dsimp [N]; omega) ⟨j,by dsimp [N]; omega⟩*U := by
      rw [effective_window_sum,Matrix.mul_sum,Matrix.sum_mul]
    _ = _ := effective_window_CP_compression A rho h j k

#print axioms oldU_end_ground_support
#print axioms outside_oldU_zero
#print axioms effective_window_sum
#print axioms full_Hamiltonian_CP_compression
end B22Continuation.MPSFullHamiltonianCPCompression
