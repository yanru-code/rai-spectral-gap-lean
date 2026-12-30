import MPSParityCenteredOBC

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder RealInnerProductSpace Topology
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSActualOBCCompactLimit
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSOBCMarginalFF B22Continuation.MPSParityCenteredOBC
open B22Continuation.MPSOpenAtLength B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def iterObservable (n : ℕ) (B : LocalHermitian (σ:=σ) n) : (k : ℕ) → LocalHermitian (σ:=σ) (n+k)
  | 0 => B
  | k+1 => centeredObservable (n+k) (iterObservable n B k)

theorem compatible_all_scales (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) : ∀ k,
    inner ℝ (iterObservable n B k) (F (n+k)).val=inner ℝ B (F n).val := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change inner ℝ (centeredObservable (n+k) (iterObservable n B k)) (F ((n+k)+1)).val=_
    exact (hF (n+k) (iterObservable n B k)).trans ih

theorem energy_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (R : ℕ) :
    (energy h R).PosSemidef := by
  unfold energy
  split_ifs with hr
  · exact openAt_psd h hh R hr
  · exact Matrix.PosSemidef.zero

theorem localFF_limit (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (u : ℕ → DensityFamily (σ:=σ)) (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (hlim : ∀ n, Tendsto (fun k => (u (phi k) n).val) atTop (nhds (F n).val))
    (n : ℕ) (hz : ∀ᶠ k in atTop, LocalFF h n (u k n)) : LocalFF h n (F n) := by
  have hp := energy_psd h hh (n+n+1)
  let B : LocalHermitian (σ:=σ) n := HermitianMatrix.ofMatrix _ (energy h (n+n+1)) hp.isHermitian
  have hev : ∀ᶠ k in atTop, inner ℝ B (u k n).val=0 := by
    filter_upwards [hz] with k hk
    rw [HermitianMatrix.inner_eq_re_trace_mul]
    change (energy h (n+n+1)*matrix (u k n)).trace.re=0
    rw [hk,Matrix.trace_zero,Complex.zero_re]
  have hzero := local_zero_expectation_limit u F phi hphi hlim n B hev
  rw [HermitianMatrix.inner_eq_re_trace_mul] at hzero
  change (energy h (n+n+1)*matrix (F n)).trace.re=0 at hzero
  have hi := (Complex.nonneg_iff.mp (hp.trace_mul_nonneg (matrix_properties (F n)).1)).2
  have ht : (energy h (n+n+1)*matrix (F n)).trace=0 := Complex.ext hzero hi.symm
  exact (trace_pairing_zero_products hp (matrix_properties (F n)).1 ht).2

/-- STATE-A: actual arbitrary-parity OBC data produce a common compatible
locally FF limit. No uniqueness or infinite C*-state is postulated. -/
theorem actual_obc_compatible_FF_limit (hc : 0<Fintype.card σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (R : ℕ → ℕ) (hR : ∀ j, 1 ≤ R j) (hdiv : Tendsto R atTop atTop)
    (C : ∀ j, Matrix (Word σ (R j)) (Word σ (R j)) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (ht : ∀ j, (C j).trace=1)
    (hz : ∀ j, energy h (R j)*C j=0) :
    let u := fun j => preparedFamily hc (R j) (hR j) (C j) (hC j) (ht j)
    ∃ (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ), StrictMono phi ∧
      (∀ n, Tendsto (fun k => (u (phi k) n).val) atTop (nhds (F n).val)) ∧
      CenteredCompatible F ∧ (∀ n, LocalFF h n (F n)) := by
  let u := fun j => preparedFamily hc (R j) (hR j) (C j) (hC j) (ht j)
  have hcomp : ∀ j, CenteredCompatible (u j) := fun j => preparedFamily_compatible hc (R j) (hR j) (C j) (hC j) (ht j)
  have hff : ∀ n, ∀ᶠ j in atTop, LocalFF h n (u j n) := by
    intro n
    filter_upwards [(radius_tendsto R hdiv).eventually (eventually_ge_atTop n)] with j hj
    exact preparedFamily_FF_below hc h hh (R j) (hR j) (C j) (hC j) (ht j) (hz j) n hj
  obtain ⟨F,phi,hphi,hlim⟩ := centered_density_subsequence u
  refine ⟨F,phi,hphi,hlim,?_,?_⟩
  · apply centered_compatibility_limit u F phi hphi hlim
    intro n B
    exact Filter.Eventually.of_forall (fun j => hcomp j n B)
  · exact fun n => localFF_limit h hh u F phi hphi hlim n (hff n)

def bondIndex (n : ℕ) (i : ℤ) (hi : -(n : ℤ) ≤ i ∧ i+1 ≤ (n : ℤ)) : Fin (n+n+1-2+1) :=
  ⟨(i+(n : ℤ)).toNat,by omega⟩

/-- Every integer-position NN bond within its centered local interval is FF.
This is a matrix statement, not yet the quasi-local C*-state bridge. -/
theorem integer_bond_zero (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (F : DensityFamily (σ:=σ)) (hF : ∀ n, LocalFF h n (F n))
    (n : ℕ) (i : ℤ) (hi : -(n : ℤ) ≤ i ∧ i+1 ≤ (n : ℤ)) :
    physicalWindow h (n+n+1) (by omega) (bondIndex n i hi)*matrix (F n)=0 := by
  have hn : 2 ≤ n+n+1 := by omega
  have hz := hF n
  change energy h (n+n+1)*matrix (F n)=0 at hz
  rw [energy,dif_pos hn,openAt_window_sum] at hz
  exact psd_sum_zero_product _ (physicalWindow_psd h hh _ hn) _ hz _

#print axioms compatible_all_scales
#print axioms localFF_limit
#print axioms actual_obc_compatible_FF_limit
#print axioms integer_bond_zero
end B22Continuation.MPSActualOBCCompactLimit
