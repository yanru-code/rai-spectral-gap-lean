import MPSActualBufferGeometry

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSOpenAtLength
open B22Continuation.MPSCutMomentBounds
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem castMat_one {a c : ℕ} (h : a=c) :
    castMat h (1 : Matrix (Word σ a) (Word σ a) ℂ)=1 := by cases h; rfl

theorem rightPad_one (n : ℕ) : ∀ p, rightPad (1 : Matrix (Word σ n) (Word σ n) ℂ) p=1 := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [rightPad,ih,embedRight_one]

theorem window_one (n : ℕ) : ∀ k i, window (1 : Matrix (Word σ n) (Word σ n) ℂ) k i=1 := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [window_zero,rightPad_one]
    · rw [window_succ,ih,embedLeft_one]

theorem window_sub {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ k i, window (B-C) k i=window B k i-window C k i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [window_zero,window_zero,window_zero,rightPad_sub]
    · rw [window_succ,window_succ,window_succ,ih,embedLeft_sub]

theorem physicalWindow_upper (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (R : ℕ) (hR : 2 ≤ R) (i : Fin (R-2+1)) :
    ((1 : Matrix (Word σ R) (Word σ R) ℂ)-physicalWindow h R hR i).PosSemidef := by
  have hp := physicalWindow_psd (1-h) hup R hR i
  simpa only [physicalWindow,window_sub,window_one,castMat_sub,castMat_one] using hp

def leftCutIndex (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) : Fin (R-2+1) :=
  ⟨ell-1,by omega⟩
def rightCutIndex (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) : Fin (R-2+1) :=
  ⟨R-ell-1,by omega⟩

def KL (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R : ℕ) (hR : 2 ≤ R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (R-2+1) => i.val<ell-1), physicalWindow h R hR i
def K0 (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R : ℕ) (hR : 2 ≤ R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (R-2+1) => ell ≤ i.val ∧ i.val<R-ell-1), physicalWindow h R hR i
def KR (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R : ℕ) (hR : 2 ≤ R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (R-2+1) => R-ell ≤ i.val), physicalWindow h R hR i

def BL (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) :=
  physicalWindow h R (by omega) (leftCutIndex ell R hell hsep)
def BR (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) :=
  physicalWindow h R (by omega) (rightCutIndex ell R hell hsep)

theorem physical_cut_decomposition (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) :
    openAt h R (by omega)=KL h ell R (by omega)+K0 h ell R (by omega)+KR h ell R (by omega)+
      (BL h ell R hell hsep+BR h ell R hell hsep) := by
  let f : Fin (R-2+1) → Matrix (Word σ R) (Word σ R) ℂ := physicalWindow h R (by omega)
  have hL : (∑ i : Fin (R-2+1), if i.val=ell-1 then f i else 0)=BL h ell R hell hsep := by
    have hc : ∀ i : Fin (R-2+1), i.val=ell-1 ↔ i=leftCutIndex ell R hell hsep := by
      intro i; rw [Fin.ext_iff]; rfl
    simp only [hc,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  have hR : (∑ i : Fin (R-2+1), if i.val=R-ell-1 then f i else 0)=BR h ell R hell hsep := by
    have hc : ∀ i : Fin (R-2+1), i.val=R-ell-1 ↔ i=rightCutIndex ell R hell hsep := by
      intro i; rw [Fin.ext_iff]; rfl
    simp only [hc,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  have hi : ∀ i : Fin (R-2+1), f i=
      (if i.val<ell-1 then f i else 0)+(if ell ≤ i.val ∧ i.val<R-ell-1 then f i else 0)+
      (if R-ell ≤ i.val then f i else 0)+((if i.val=ell-1 then f i else 0)+(if i.val=R-ell-1 then f i else 0)) := by
    intro i
    have hib := i.isLt
    split_ifs
    all_goals first | omega | abel
  calc
    _ = ∑ i, f i := openAt_window_sum h R (by omega)
    _ = ∑ i, ((if i.val<ell-1 then f i else 0)+(if ell ≤ i.val ∧ i.val<R-ell-1 then f i else 0)+
      (if R-ell ≤ i.val then f i else 0)+((if i.val=ell-1 then f i else 0)+(if i.val=R-ell-1 then f i else 0))) :=
        Finset.sum_congr rfl (fun i _ => hi i)
    _ = _ := by simp only [Finset.sum_add_distrib,hL,hR,KL,K0,KR,Finset.sum_filter,f]

theorem physical_regions_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (ell R : ℕ) (hR : 2 ≤ R) :
    (KL h ell R hR).PosSemidef ∧ (K0 h ell R hR).PosSemidef ∧ (KR h ell R hR).PosSemidef := by
  exact ⟨Matrix.posSemidef_sum _ (fun i hi => physicalWindow_psd h hh R hR i),
    Matrix.posSemidef_sum _ (fun i hi => physicalWindow_psd h hh R hR i),
    Matrix.posSemidef_sum _ (fun i hi => physicalWindow_psd h hh R hR i)⟩

theorem physical_cuts_bounds (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (ell R : ℕ) (hell : 2 ≤ ell) (hsep : 2*ell+2 ≤ R) :
    (BL h ell R hell hsep).PosSemidef ∧ (BR h ell R hell hsep).PosSemidef ∧
    ((1 : Matrix (Word σ R) (Word σ R) ℂ)-BL h ell R hell hsep).PosSemidef ∧
    ((1 : Matrix (Word σ R) (Word σ R) ℂ)-BR h ell R hell hsep).PosSemidef := by
  exact ⟨physicalWindow_psd h hh R (by omega) _,physicalWindow_psd h hh R (by omega) _,
    physicalWindow_upper h hup R (by omega) _,physicalWindow_upper h hup R (by omega) _⟩

#print axioms physicalWindow_upper
#print axioms physical_cut_decomposition
#print axioms physical_regions_psd
#print axioms physical_cuts_bounds
end B22Continuation.MPSPhysicalCutDecomposition
