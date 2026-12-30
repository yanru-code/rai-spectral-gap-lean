import MPSOBCDensityFamily

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSOBCMarginalFF
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSLocalParent
open B22Continuation.MPSCanonicalKernel B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSOpenAtLength B22Continuation.MPSPaddingTransport
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSDisjointPadding
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSCompatibleFiniteTower
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Empty NN Hamiltonians on zero/one-site intervals are literally zero. -/
def energy (h : Matrix (Word σ 2) (Word σ 2) ℂ) (R : ℕ) : Matrix (Word σ R) (Word σ R) ℂ :=
  if hr : 2 ≤ R then openAt h R hr else 0

theorem energy_transport (h : Matrix (Word σ 2) (Word σ 2) ℂ) {R T : ℕ} (he : R=T) :
    castMat he (energy h R)=energy h T := by cases he; rfl

theorem kernel_cover_matrix (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (k : ℕ) (C : Matrix (Word σ (2+k+1)) (Word σ (2+k+1)) ℂ)
    (hz : openHamiltonian h (k+1)*C=0) :
    embedLeft (openHamiltonian h k)*C=0 ∧ embedRight (openHamiltonian h k)*C=0 := by
  have hc : ∀ j, openHamiltonian h (k+1)*ᵥ (fun i => C i j)=0 := by
    intro j
    funext i
    exact congrFun (congrFun hz i) j
  constructor
  · ext i j
    have hv := (open_kernel_cover h hh k (WithLp.toLp 2 (fun r => C r j))).mp (hc j)
    exact congrFun hv.1 i
  · ext i j
    have hv := (open_kernel_cover h hh k (WithLp.toLp 2 (fun r => C r j))).mp (hc j)
    exact congrFun hv.2 i

theorem one_site_marginals_zero (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (k : ℕ) (C : Matrix (Word σ (2+k+1)) (Word σ (2+k+1)) ℂ) (hC : C.PosSemidef)
    (hz : openHamiltonian h (k+1)*C=0) :
    openHamiltonian h k*traceLeft C=0 ∧ openHamiltonian h k*traceRight C=0 := by
  have he := kernel_cover_matrix h hh k C hz
  have hl : (traceLeft C*openHamiltonian h k).trace=0 := by
    rw [traceLeft_pairing,Matrix.trace_mul_comm,he.1,Matrix.trace_zero]
  have hr : (traceRight C*openHamiltonian h k).trace=0 := by
    rw [traceRight_pairing,Matrix.trace_mul_comm,he.2,Matrix.trace_zero]
  exact ⟨(trace_pairing_zero_products (traceLeft_psd hC) (openHamiltonian_psd hh k) hl).1,
    (trace_pairing_zero_products (traceRight_psd hC) (openHamiltonian_psd hh k) hr).1⟩

theorem partial_marginals_zero (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 2 ≤ n) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C.PosSemidef)
    (hz : energy h (n+1)*C=0) : energy h n*traceLeft C=0 ∧ energy h n*traceRight C=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs : energy h (2+k+1)=openHamiltonian h (k+1) := by
    rw [energy,dif_pos (by omega)]
    exact openAt_add h (k+1) (by omega)
  have ht : energy h (2+k)=openHamiltonian h k := by
    rw [energy,dif_pos (by omega)]
    exact openAt_add h k (by omega)
  rw [hs] at hz
  simp only [ht]
  exact one_site_marginals_zero h hh k C hC hz

def LocalFF (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (x : DensityState (σ:=σ) n) : Prop :=
  energy h (n+n+1)*matrix x=0

theorem down_preserves_FF (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (x : DensityState (σ:=σ) (n+1)) (hx : LocalFF h (n+1) x) : LocalFF h n (down n x) := by
  cases n with
  | zero => simp [LocalFF,energy]
  | succ n =>
    have hp := (matrix_properties x).1
    let D := castMat (centerLength (n+1)).symm (matrix x)
    have hD : D.PosSemidef := castMat_psd _ hp
    have hz := congrArg (castMat (centerLength (n+1)).symm) hx
    change castMat (centerLength (n+1)).symm (energy h ((n+1+1)+(n+1+1)+1)*matrix x)=castMat (centerLength (n+1)).symm 0 at hz
    simp only [MPSBufferProjectionAlgebra.castMat_mul,energy_transport,castMat_zero] at hz
    have h1 := (partial_marginals_zero h hh ((n+1)+(n+1)+1+1) (by omega) D hD hz).2
    have h2 := (partial_marginals_zero h hh ((n+1)+(n+1)+1) (by omega)
      (traceRight D) (traceRight_psd hD) h1).1
    change energy h ((n+1)+(n+1)+1)*matrix (down (n+1) x)=0
    rw [down_matrix]
    exact h2

theorem obcFamily_FF_below (hc : 0<Fintype.card σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (x : DensityState (σ:=σ) N) (hx : LocalFF h N x) (n : ℕ) (hn : n ≤ N) :
    LocalFF h n (obcFamily hc N x n) :=
  fromFinite_below_property down (up hc) (LocalFF h) (down_preserves_FF h hh) N x hx n hn

#print axioms kernel_cover_matrix
#print axioms one_site_marginals_zero
#print axioms partial_marginals_zero
#print axioms down_preserves_FF
#print axioms obcFamily_FF_below
end B22Continuation.MPSOBCMarginalFF
