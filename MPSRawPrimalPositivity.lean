import MPSConservativeThermodynamicLower

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawPrimalPositivity
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSPeriodicPolynomialGeometry B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicOBCRestriction B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSOpenAtLength
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contraction_minus_square (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (hup : ((1 : Matrix ι ι ℂ)-B).PosSemidef) : (B-B*B).PosSemidef := by
  have hc : Commute B (1-B) := by change _=_; noncomm_ring
  have hp := Matrix.nonneg_iff_posSemidef.mp (hc.mul_nonneg hB.nonneg hup.nonneg)
  simpa only [Matrix.mul_sub,Matrix.mul_one] using hp
#print axioms contraction_minus_square

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem local_separated_pair (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 4≤n) (r : ℕ) (hr : 2≤r) (hfit : r+2≤n) :
    (physicalWindow h n (by omega) 0*physicalWindow h n (by omega) ⟨r,by omega⟩+
      physicalWindow h n (by omega) ⟨r,by omega⟩*physicalWindow h n (by omega) 0).PosSemidef := by
  letI : NeZero n := ⟨by omega⟩
  have hp := separated_periodic_product_psd h hh n (by omega) r hr hfit 0
  have he : (0 : Fin n)+⟨r,by omega⟩=⟨r,by omega⟩ := zero_add _
  have hz := periodicBond_eq_window h n (by omega) (0 : Fin (n-2+1))
  simp only [Fin.val_zero,show (⟨0,by omega⟩ : Fin n)=0 from rfl] at hz
  rw [he,hz,
    periodicBond_eq_window h n (by omega) ⟨r,by omega⟩] at hp
  have hp' := hp.conjTranspose
  simp only [Matrix.conjTranspose_mul,(physicalWindow_psd h hh n (by omega) 0).isHermitian.eq,
    (physicalWindow_psd h hh n (by omega) ⟨r,by omega⟩).isHermitian.eq] at hp'
  exact hp.add hp'
#print axioms local_separated_pair

theorem cutoff_plus_second_square (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 4≤n) :
    (cutoffJ h n hn+physicalWindow h n (by omega) ⟨1,by omega⟩*
      physicalWindow h n (by omega) ⟨1,by omega⟩).PosSemidef := by
  classical
  let B := physicalWindow h n (by omega) 0
  let C := physicalWindow h n (by omega) ⟨1,by omega⟩
  let z : Fin (n-3) := ⟨0,by omega⟩
  let f (j : Fin (n-3)) := B*physicalWindow h n (by omega) ⟨j.val+1,by have:=j.isLt; omega⟩+
    physicalWindow h n (by omega) ⟨j.val+1,by have:=j.isLt; omega⟩*B
  have hf : (∑ j ∈ Finset.univ.erase z,f j).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j hj
    have hjne : j≠z := (Finset.mem_erase.mp hj).1
    have hval : j.val≠0 := by intro hz; apply hjne; exact Fin.ext hz
    exact local_separated_pair h hh n hn (j.val+1) (by omega) (by have:=j.isLt; omega)
  have hs := Matrix.posSemidef_conjTranspose_mul_self (B+C)
  have hsum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ z)
  have hz : f z=B*C+C*B := rfl
  have hb : B.IsHermitian := (physicalWindow_psd h hh n (by omega) 0).isHermitian
  have hc : C.IsHermitian := (physicalWindow_psd h hh n (by omega) ⟨1,by omega⟩).isHermitian
  have he : cutoffJ h n hn+C*C=(B+C)ᴴ*(B+C)+∑ j ∈ Finset.univ.erase z,f j := by
    change B*B+∑ j,f j+C*C=_
    rw [← hsum,hz,Matrix.conjTranspose_add,hb.eq,hc.eq]
    noncomm_ring
  change (cutoffJ h n hn+C*C).PosSemidef
  rw [he]
  exact hs.add hf
#print axioms cutoff_plus_second_square

theorem open_minus_second_square (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 4≤n) :
    (openAt h n (by omega)-physicalWindow h n (by omega) ⟨1,by omega⟩*
      physicalWindow h n (by omega) ⟨1,by omega⟩).PosSemidef := by
  classical
  let j : Fin (n-2+1) := ⟨1,by omega⟩
  let B := physicalWindow h n (by omega)
  have hp := contraction_minus_square (B j) (physicalWindow_psd h hh n (by omega) j)
    (physicalWindow_upper h hup n (by omega) j)
  have hs : (∑ i ∈ Finset.univ.erase j,B i).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i hi => physicalWindow_psd h hh n (by omega) i)
  have he := Finset.sum_erase_add Finset.univ B (Finset.mem_univ j)
  have hz : openAt h n (by omega)-B j*B j=(∑ i ∈ Finset.univ.erase j,B i)+(B j-B j*B j) := by
    rw [openAt_window_sum,← he]
    abel
  change (openAt h n (by omega)-B j*B j).PosSemidef
  rw [hz]
  exact hs.add hp
#print axioms open_minus_second_square

/-- Explicit raw primal positivity. No OBC spectral gap or MPS assumption. -/
theorem cutoff_plus_open_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 4≤n) :
    (cutoffJ h n hn+openAt h n (by omega)).PosSemidef := by
  have hp := (cutoff_plus_second_square h hh n hn).add (open_minus_second_square h hh hup n hn)
  convert hp using 1 <;> abel

#print axioms cutoff_plus_open_psd
end B22Continuation.MPSRawPrimalPositivity
