import MPSCanonicalQuasilocalState

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology
set_option maxHeartbeats 750000
set_option autoImplicit false
namespace B22Continuation.MPSCentralDefectConvergence
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection B22Continuation.PSDTraceSupport
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSPaddingTransport B22Continuation.MPSLocalParent
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSParityCenteredOBC
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSActualOBCLocalConvergence
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def fixedZero {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) :=
  blockWindow v (s+s+1) (by omega) ⟨s-s/2,by omega⟩
def fixedOne {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) :=
  blockWindow v (s+s+1) (by omega) ⟨s-s/2+1,by omega⟩
def centralBlock {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) (R : ℕ) (hs : s≤R) :=
  blockWindow v R hs ⟨(R-s)/2,by omega⟩

theorem block_psd {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) (hv : v.PosSemidef)
    (R : ℕ) (hs : s≤R) (i : Fin (R-s+1)) : (blockWindow v R hs i).PosSemidef :=
  castMat_psd _ (window_psd hv (R-s) i)

/-- The original moving center equals one of two fixed local observables.
The second is used exactly when BOTH lengths are even. -/
theorem central_split {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (R : ℕ) (hR : 1≤R) (hs : s≤R) (hn : s≤radius R) :
    centralBlock v R hs=
      if R%2=0 ∧ s%2=0 then centeredInOBC R hR s hn (fixedOne v)
      else centeredInOBC R hR s hn (fixedZero v) := by
  unfold centralBlock fixedOne fixedZero
  split_ifs with he
  · rw [centeredInOBC_block]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    unfold radius at hn ⊢
    omega
  · rw [centeredInOBC_block]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    unfold radius at hn ⊢
    omega

/-- STATE-C for the actual moving central Q_s and arbitrary OBC parities.
The canonical rho/tensor data are the existing finite-MPS inputs; no Q_s
expectation, density-family uniqueness, or convergence is postulated. -/
theorem central_Qs_defect_tendsto_zero (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (R : ℕ → ℕ) (hRs : ∀ j, s≤R j) (hdiv : Tendsto R atTop atTop)
    (C : ∀ j, Matrix (Word σ (R j)) (Word σ (R j)) ℂ)
    (hC : ∀ j, (C j).PosSemidef) (htr : ∀ j, (C j).trace=1)
    (hz : ∀ j, energy h (R j)*C j=0) :
    Tendsto (fun j => (C j*centralBlock (excitedProjection A s) (R j) (hRs j)).trace.re) atTop (nhds 0) := by
  let v := excitedProjection A s
  have hv : v.PosSemidef := hermitian_idempotent_psd (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)
  let B0 : LocalHermitian (σ:=σ) s := HermitianMatrix.ofMatrix _ (fixedZero v)
    (block_psd v hv (s+s+1) (by omega) _).isHermitian
  let B1 : LocalHermitian (σ:=σ) s := HermitianMatrix.ofMatrix _ (fixedOne v)
    (block_psd v hv (s+s+1) (by omega) _).isHermitian
  have hB0 : HermitianMatrix.toMatrix _ B0=fixedZero v := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hB1 : HermitianMatrix.toMatrix _ B1=fixedOne v := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hR : ∀ j, 1≤R j := fun j => by have := hRs j; omega
  have hz0 : omega.functional (localToGlobal s (HermitianMatrix.toMatrix _ B0))=0 := by
    change omega.functional (localToGlobal s (fixedZero v))=0
    exact omega_excited_block_zero omega h hunique A rho hr ht hf hu hff s s (by omega) _
  have hz1 : omega.functional (localToGlobal s (HermitianMatrix.toMatrix _ B1))=0 := by
    change omega.functional (localToGlobal s (fixedOne v))=0
    exact omega_excited_block_zero omega h hunique A rho hr ht hf hu hff s s (by omega) _
  have h0 := actual_obc_local_expectations_tendsto hc omega h hh hunique R hR hdiv C hC htr hz s B0
  have h1 := actual_obc_local_expectations_tendsto hc omega h hh hunique R hR hdiv C hC htr hz s B1
  rw [hz0,Complex.zero_re] at h0
  rw [hz1,Complex.zero_re] at h1
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨N0,hN0⟩ := (Metric.tendsto_atTop.mp h0) eps heps
  obtain ⟨N1,hN1⟩ := (Metric.tendsto_atTop.mp h1) eps heps
  obtain ⟨Nr,hNr⟩ := eventually_atTop.mp ((radius_tendsto R hdiv).eventually (eventually_ge_atTop s))
  refine ⟨max N0 (max N1 Nr),fun j hj => ?_⟩
  have hnj : s≤radius (R j) := hNr j (by omega)
  rw [central_split v (R j) (hR j) (hRs j) hnj]
  split_ifs with he
  · have hj1 := hN1 j (by omega)
    rw [observedInOBC,dif_pos hnj,hB1] at hj1
    exact hj1
  · have hj0 := hN0 j (by omega)
    rw [observedInOBC,dif_pos hnj,hB0] at hj0
    exact hj0

#print axioms block_psd
#print axioms central_split
#print axioms central_Qs_defect_tendsto_zero
end B22Continuation.MPSCentralDefectConvergence
