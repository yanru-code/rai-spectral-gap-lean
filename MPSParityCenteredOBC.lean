import MPSOBCMarginalFF

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder Topology
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSParityCenteredOBC
open B22Continuation.MPSWordNesting B22Continuation.MPSPaddingTransport B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSOBCMarginalFF B22Continuation.MPSCenteredDensityCompactness
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def radius (R : ℕ) := (R-1)/2

theorem radius_parity (R : ℕ) (hR : 1 ≤ R) :
    R=radius R+radius R+1 ∨ R=radius R+radius R+2 := by unfold radius; omega

/-- For an even chain keep its left odd prefix by tracing ONLY its last site.
The physical origin is -radius(R), so this prefix is [-radius(R),radius(R)]. -/
def prepare (R : ℕ) (hR : 1 ≤ R) (C : Matrix (Word σ R) (Word σ R) ℂ) :
    Matrix (Word σ (radius R+radius R+1)) (Word σ (radius R+radius R+1)) ℂ :=
  if ho : R=radius R+radius R+1 then castMat ho C else
    traceRight (castMat (show R=(radius R+radius R+1)+1 by
      rcases radius_parity R hR with he | he
      · exact False.elim (ho he)
      · omega) C)

theorem prepare_properties (R : ℕ) (hR : 1 ≤ R) (C : Matrix (Word σ R) (Word σ R) ℂ)
    (hC : C.PosSemidef) (ht : C.trace=1) :
    (prepare R hR C).PosSemidef ∧ (prepare R hR C).trace=1 := by
  unfold prepare
  split_ifs with ho
  · exact ⟨castMat_psd ho hC,(castMat_trace ho C).trans ht⟩
  · exact ⟨traceRight_psd (castMat_psd _ hC),by rw [traceRight_trace,castMat_trace,ht]⟩

theorem prepare_FF (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (R : ℕ) (hR : 1 ≤ R) (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef)
    (hz : energy h R*C=0) : energy h (radius R+radius R+1)*prepare R hR C=0 := by
  unfold prepare
  split_ifs with ho
  · have he := congrArg (castMat ho) hz
    simpa only [castMat_mul,energy_transport,castMat_zero] using he
  · by_cases hn : 2 ≤ radius R+radius R+1
    · let he : R=(radius R+radius R+1)+1 := by
        rcases radius_parity R hR with he | he
        · exact False.elim (ho he)
        · omega
      have hc := congrArg (castMat he) hz
      simp only [castMat_mul,energy_transport,castMat_zero] at hc
      exact (partial_marginals_zero h hh _ hn (castMat he C) (castMat_psd he hC) hc).2
    · simp only [energy,dif_neg hn,Matrix.zero_mul]

def preparedFamily (hc : 0<Fintype.card σ) (R : ℕ) (hR : 1 ≤ R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef) (ht : C.trace=1) : DensityFamily (σ:=σ) :=
  obcFamily hc (radius R) (ofMatrix _ (prepare R hR C) (prepare_properties R hR C hC ht).1
    (prepare_properties R hR C hC ht).2)

theorem preparedFamily_compatible (hc : 0<Fintype.card σ) (R : ℕ) (hR : 1 ≤ R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef) (ht : C.trace=1) :
    CenteredCompatible (preparedFamily hc R hR C hC ht) := obcFamily_compatible hc _ _

theorem preparedFamily_FF_below (hc : 0<Fintype.card σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (R : ℕ) (hR : 1 ≤ R) (C : Matrix (Word σ R) (Word σ R) ℂ) (hC : C.PosSemidef) (ht : C.trace=1)
    (hz : energy h R*C=0) (n : ℕ) (hn : n ≤ radius R) :
    LocalFF h n (preparedFamily hc R hR C hC ht n) := by
  apply obcFamily_FF_below hc h hh _ _ _ n hn
  change energy h (radius R+radius R+1)*matrix (ofMatrix _ _ _ _)=0
  rw [matrix_ofMatrix]
  exact prepare_FF h hh R hR C hC hz

theorem radius_tendsto (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun j => radius (R j)) atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hR.eventually (eventually_ge_atTop (n+n+1))] with j hj
  dsimp [radius]
  omega

/-- Every fixed integer bond is eventually contained in the retained odd core,
for both even and odd original volumes. -/
theorem every_fixed_bond_inside (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (i : ℤ) :
    ∀ᶠ j in atTop, -(radius (R j) : ℤ) ≤ i ∧ i+1 ≤ (radius (R j) : ℤ) := by
  filter_upwards [(radius_tendsto R hR).eventually (eventually_ge_atTop (i.natAbs+1))] with j hj
  have ha : -i ≤ (Int.natAbs (-i) : ℤ) := Int.le_natAbs
  simp only [Int.natAbs_neg] at ha
  have hb : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
  have hh : (i.natAbs : ℤ)+1 ≤ (radius (R j) : ℤ) := by exact_mod_cast hj
  omega

#print axioms radius_parity
#print axioms prepare_properties
#print axioms prepare_FF
#print axioms preparedFamily_compatible
#print axioms preparedFamily_FF_below
#print axioms radius_tendsto
#print axioms every_fixed_bond_inside
end B22Continuation.MPSParityCenteredOBC
