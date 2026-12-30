import MPSRawPrimalPositivity

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawWeightedBoundary
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor B22Continuation.MPSLocalParent
open B22Continuation.MPSRawPrimalPositivity B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSPaddingTransport B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSOpenAtLength
open B22Continuation.MPSRightBufferBound B22Continuation.MPSDisjointPadding
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

private theorem el_add {m : ℕ} (B C : Matrix (Word σ m) (Word σ m) ℂ) :
    embedLeft (B+C)=embedLeft B+embedLeft C := map_add (leftHom m) B C
private theorem er_add {m : ℕ} (B C : Matrix (Word σ m) (Word σ m) ℂ) :
    embedRight (B+C)=embedRight B+embedRight C := map_add (rightHom m) B C
private theorem el_sub {m : ℕ} (B C : Matrix (Word σ m) (Word σ m) ℂ) :
    embedLeft (B-C)=embedLeft B-embedLeft C := map_sub (leftHom m) B C
private theorem el_nsmul {m : ℕ} (r : ℕ) (B : Matrix (Word σ m) (Word σ m) ℂ) :
    embedLeft (r • B)=r • embedLeft B := map_nsmul (leftHom m) r B
private theorem er_nsmul {m : ℕ} (r : ℕ) (B : Matrix (Word σ m) (Word σ m) ℂ) :
    embedRight (r • B)=r • embedRight B := map_nsmul (rightHom m) r B

/-- Weights k+1,k,...,1 on the k+1 physical bonds. -/
def weightedBoundary (h : Matrix (Word σ 2) (Word σ 2) ℂ) :
    (k : ℕ) → Matrix (Word σ (2+k)) (Word σ (2+k)) ℂ
  | 0 => h
  | k+1 => (k+2) • rightPad h (k+1)+embedLeft (weightedBoundary h k)

theorem weightedBoundary_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) :
    ∀ k,(weightedBoundary h k).PosSemidef := by
  intro k
  induction k with
  | zero => exact hh
  | succ k ih =>
    have hp := (rightPad_psd hh (k+1)).smul (show (0 : ℝ)≤(k+2 : ℕ) by positivity)
    rw [Nat.cast_smul_eq_nsmul] at hp
    exact hp.add (embedLeft_psd ih)

theorem weighted_coboundary (h : Matrix (Word σ 2) (Word σ 2) ℂ) :
    ∀ k,embedLeft (weightedBoundary h k)-embedRight (weightedBoundary h k)=
      openHamiltonian h (k+1)-(k+2) • rightPad h (k+1) := by
  intro k
  induction k with
  | zero =>
    change embedLeft h-embedRight h=openHamiltonian h 1-2 • rightPad h 1
    rw [openHamiltonian_succ]
    have hzero : openHamiltonian h 0=h := by simp [openHamiltonian,window]
    rw [hzero]
    change embedLeft h-embedRight h=embedRight h+embedLeft h-2 • embedRight h
    rw [two_nsmul]
    abel
  | succ k ih =>
    have hi := congrArg (fun B => embedLeft B) ih
    simp only [el_sub,el_nsmul] at hi
    change embedLeft ((k+2) • rightPad h (k+1)+embedLeft (weightedBoundary h k))-
      embedRight ((k+2) • rightPad h (k+1)+embedLeft (weightedBoundary h k))=
      openHamiltonian h (k+1+1)-(k+1+2) • rightPad h (k+1+1)
    rw [el_add,er_add,el_nsmul,er_nsmul,← embed_commute,openHamiltonian_succ]
    change (k+2) • embedLeft (rightPad h (k+1))+embedLeft (embedLeft (weightedBoundary h k))-
      ((k+2) • rightPad h (k+1+1)+embedLeft (embedRight (weightedBoundary h k)))=
      rightPad h (k+1+1)+embedLeft (openHamiltonian h (k+1))-(k+1+2) • rightPad h (k+1+1)
    have hnum : k+1+2=(k+2)+1 := by omega
    have hs : (k+2+1) • rightPad h (k+1+1)=
        (k+2) • rightPad h (k+1+1)+rightPad h (k+1+1) := by
      simp only [add_nsmul,one_nsmul]
    rw [hnum,hs]
    rw [sub_eq_iff_eq_add] at hi
    rw [hi]
    abel

/-- Original n-site boundary variable, with its exact n-1-site dimension. -/
def rawBoundary (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :=
  castMat (show 2+(n-3)=n-1 by omega) (weightedBoundary h (n-3))

theorem rawBoundary_identity (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :
    castMat (show (n-1)+1=n by omega) (embedLeft (rawBoundary h n hn)-embedRight (rawBoundary h n hn))=
      openAt h n (by omega)-(n-1) • physicalWindow h n (by omega) 0 := by
  let e0 : 2+(n-3)=n-1 := by omega
  let e1 : (n-1)+1=n := by omega
  let e : 2+(n-3)+1=n := by omega
  have he : castMat e1 (embedLeft (rawBoundary h n hn)-embedRight (rawBoundary h n hn))=
      castMat e (embedLeft (weightedBoundary h (n-3))-embedRight (weightedBoundary h (n-3))) := by
    rw [rawBoundary,← castMat_embedLeft e0,← castMat_embedRight e0,← castMat_sub,castMat_trans]
  rw [he,weighted_coboundary]
  have heq : n-3+1=n-2 := by omega
  have hnum : n-3+2=n-1 := by omega
  have hop : castMat e (openHamiltonian h (n-3+1))=openAt h n (by omega) := by
    rw [← openAt_add h (n-3+1) (by omega)]
    exact B22Continuation.MPSRawTauEnergyUpper.cast_openAt h (show 2+(n-3+1)=n by omega) (by omega)
  rw [castMat_sub]
  have hpad : castMat e ((n-3+2) • rightPad h (n-3+1))=
      (n-1) • physicalWindow h n (by omega) 0 := by
    rw [hnum,← Nat.cast_smul_eq_nsmul ℝ (n-1),castMat_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ (n-1)]
    congr 1
    have hw := MPSPhysicalWindowLocalization.physical_cast_window h n (n-3+1)
      (show 2+(n-3+1)=n by omega) (0 : Fin (n-3+1+1))
    simpa only [window_zero,Fin.val_zero,
      show (⟨0,by omega⟩ : Fin (n-2+1))=0 from rfl] using hw
  rw [hop,hpad]

#print axioms weightedBoundary_psd
#print axioms weighted_coboundary
#print axioms rawBoundary_identity
end B22Continuation.MPSRawWeightedBoundary
