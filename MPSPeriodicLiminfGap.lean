import MPSPositiveSpectralGap
import Mathlib.Order.LiminfLimsup

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 60000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFullKernelSpectralGap B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSWordNesting
variable {i : Type*} [Fintype i] [DecidableEq i]

open B22Continuation.MPSPositiveSpectralGap
theorem positive_eigenvalues_finite (H : Matrix i i ℂ) : (positiveEigenvalues H).Finite := by
  apply H.finite_real_spectrum.subset
  rintro mu ⟨hmu,v,hv,he⟩
  let u : EuclideanSpace ℂ i := WithLp.toLp 2 v
  have hu : u≠0 := by intro hz; apply hv; exact congrArg WithLp.ofLp hz
  have he' : H.toEuclideanLin u=(mu : ℂ) • u := by
    apply PiLp.ext
    intro j
    change (H*ᵥv) j=((mu : ℂ) • v) j
    simpa only [Complex.coe_smul] using congrFun he j
  have hev : Module.End.HasEigenvector H.toEuclideanLin (mu : ℂ) u :=
    ⟨Module.End.mem_eigenspace_iff.mpr he',hu⟩
  have hs : (mu : ℂ)∈spectrum ℂ H := by
    rw [← Matrix.spectrum_toLpLin 2]
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector hev)
  exact (spectrum.algebraMap_mem_iff ℂ).mp hs

theorem positiveGap_is_smallest (H : Matrix i i ℂ)
    (hne : (positiveEigenvalues H).Nonempty) : IsLeast (positiveEigenvalues H) (positiveGap H) := by
  classical
  let F := (positive_eigenvalues_finite H).toFinset
  have hF : F.Nonempty := by simpa only [F,Set.Finite.toFinset_nonempty] using hne
  have hm : IsLeast (positiveEigenvalues H) (F.min' hF) := by
    refine ⟨?_,fun x hx => ?_⟩
    · exact (Set.Finite.mem_toFinset _).mp (Finset.min'_mem F hF)
    · exact Finset.min'_le F x ((Set.Finite.mem_toFinset _).mpr hx)
  have he : positiveGap H=F.min' hF := hm.csInf_eq
  rw [he]
  exact hm

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def periodicGap (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) : ℝ :=
  if hN : 2≤N then positiveGap (periodicHamiltonian h N hN) else 0

theorem periodicGap_nonneg (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) :
    0≤periodicGap h N := by
  unfold periodicGap
  split_ifs <;> first | exact positiveGap_nonneg _ | exact le_rfl

/-- Original positive-liminf hypothesis yields one fixed strictly positive
gamma and the full-kernel order in ALL sufficiently large periodic volumes. -/
theorem positive_liminf_eventual_gap (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hl : 0<Filter.liminf (periodicGap h) atTop) :
    ∃ gamma : ℝ, 0<gamma ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      (periodicHamiltonian h N hN-gamma • (1-periodicZeroProjection h N hN)).PosSemidef := by
  obtain ⟨gamma,hgamma,hgl⟩ := exists_between hl
  have hbounded : atTop.IsBoundedUnder (· ≥ ·) (periodicGap h) := by
    change ∃ a : ℝ, ∀ᶠ N : ℕ in atTop, a≤periodicGap h N
    exact ⟨0,Filter.Eventually.of_forall (periodicGap_nonneg h)⟩
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hgl hbounded)
  refine ⟨gamma,hgamma,N0,fun N hlarge hN => ?_⟩
  apply actual_periodic_gap_order h hh N hN gamma
  intro mu v hmu hv he
  have hn : gamma<positiveGap (periodicHamiltonian h N hN) := by
    simpa only [periodicGap,dif_pos hN] using hN0 N hlarge
  exact hn.le.trans (positiveGap_le_eigenvalue _ (periodicHamiltonian_psd h hh N hN) mu v hmu hv he)


#print axioms positive_eigenvalues_finite
#print axioms positiveGap_is_smallest
#print axioms periodicGap_nonneg
#print axioms positive_liminf_eventual_gap
end B22Continuation.MPSPeriodicLiminfGap
