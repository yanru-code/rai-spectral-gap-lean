import MPSOriginalOrdinaryLimits
import MPSFiniteFFStateExistence

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 60000
namespace B22Continuation.MPSOriginalNumericalInputs
open B22Continuation.MPSWordNesting B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSOpenAtLength B22Continuation.MPSLocalParent
open B22Continuation.MPSPeriodicLiminfGap
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem original_norm_one_contraction (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hnorm : ‖h‖=1) :
    h≠0 ∧ ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef := by
  refine ⟨?_,?_⟩
  · intro hz
    have : (0 : ℝ)=1 := by simpa only [hz,norm_zero] using hnorm
    exact zero_ne_one this
  · apply Matrix.le_iff.mp
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg h hh.nonneg).mp hnorm.le

theorem positive_ordinary_gap_to_original_liminf
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (Delta : ℝ) (hDelta : 0<Delta)
    (hg : Tendsto (periodicGap h) atTop (𝓝 Delta)) :
    (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop := by
  rw [(EReal.tendsto_coe.mpr hg).liminf_eq]
  exact_mod_cast hDelta

theorem energy_two_eq (h : Matrix (Word σ 2) (Word σ 2) ℂ) : energy h 2=h := by
  rw [energy,dif_pos (by omega)]
  have he := openAt_add h 0 (by omega)
  simpa [openHamiltonian,window] using he

theorem physical_dimension_from_finite_FF
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hne : h≠0)
    (hfin : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0) :
    2≤Fintype.card σ := by
  by_contra hc
  have hs : Fintype.card σ≤1 := by omega
  letI : Subsingleton σ := (Fintype.card_le_one_iff_subsingleton).mp hs
  letI : Unique (Word σ 2) :=
    { default := fun _ => Classical.choice (inferInstance : Nonempty σ)
      uniq := fun w => Subsingleton.elim w _ }
  obtain ⟨v,hv,hz⟩ := hfin 2 (by omega)
  rw [energy_two_eq] at hz
  have hd : v default≠0 := by
    intro hd
    apply hv
    funext i
    have hi : i=default := Subsingleton.elim _ _
    simpa only [hi,Pi.zero_apply] using hd
  apply hne
  ext i j
  have he := congrFun hz i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_unique,Pi.zero_apply] at he
  have he' : h i default=0 := (mul_eq_zero.mp he).resolve_right hd
  simpa only [Subsingleton.elim j (default : Word σ 2),Matrix.zero_apply] using he'

set_option pp.fullNames true in
#print axioms original_norm_one_contraction
set_option pp.fullNames true in
#print axioms positive_ordinary_gap_to_original_liminf
set_option pp.fullNames true in
#print axioms physical_dimension_from_finite_FF
end B22Continuation.MPSOriginalNumericalInputs
