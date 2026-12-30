import MPSActualOBCCompactLimit

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder Topology
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSRawZeroStateALimit
open B22Continuation.MPSWordNesting B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSOBCDensityFamily B22Continuation.MPSParityCenteredOBC
open B22Continuation.MPSActualOBCCompactLimit B22Continuation.MPSCenteredDensityCompactness
open B22Continuation.MPSOBCMarginalFF B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem raw_normalized_properties (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n (actualG A s n hR)) :
    (normalizedDensity C).PosSemidef ∧ (normalizedDensity C).trace=1 := by
  have hp := raw_trace_positive A n _ C hC
  exact normalized_psd_trace C hC.1 (fun hz => by simpa [hz] using hp)

def familyFromRaw (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (s n : ℕ) (hR : s ≤ n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n (actualG A s n hR)) :
    DensityFamily (σ:=σ) :=
  preparedFamily hc (n+1) (by omega) (normalizedDensity C)
    (raw_normalized_properties A s n hR C hC).1 (raw_normalized_properties A s n hR C hC).2

/-- Original finite-beta RawZero branches are the inputs. Raw C and its strictly
positive trace are retained; no B_R=m_R Tr(C_R) factor is discarded. -/
theorem raw_zero_obc_FF_limit (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (s : ℕ)
    (n : ℕ → ℕ) (hR : ∀ j, s ≤ n j+1) (h2 : ∀ j, 2 ≤ n j+1)
    (hdiv : Tendsto n atTop atTop)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hRaw : ∀ j, RawZero A (n j) (actualG A s (n j) (hR j)) (actualH h hh (n j) (h2 j))) :
    ∃ (C : ∀ j, Matrix (Word σ (n j+1)) (Word σ (n j+1)) ℂ)
      (hC : ∀ j, C j ∈ rawFeasible A (n j) (actualG A s (n j) (hR j))),
      (∀ j, 0<(C j).trace.re ∧ openAt h (n j+1) (h2 j)*C j=0) ∧
      (let u := fun j => familyFromRaw hc A s (n j) (hR j) (C j) (hC j)
       ∃ (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ), StrictMono phi ∧
       (∀ m, Tendsto (fun k => (u (phi k) m).val) atTop (nhds (F m).val)) ∧
       CenteredCompatible F ∧ ∀ m, LocalFF h m (F m)) := by
  have hsel : ∀ j, ∃ C, C ∈ rawFeasible A (n j) (actualG A s (n j) (hR j)) ∧
      openAt h (n j+1) (h2 j)*C=0 := by
    intro j
    obtain ⟨C,hC,hz⟩ := hRaw j
    refine ⟨C,hC,?_⟩
    simpa only [actualH,HermitianMatrix.toMatrix_ofMatrix] using hz
  choose C hC hz using hsel
  have hnorm := fun j => raw_normalized_properties A s (n j) (hR j) (C j) (hC j)
  have hnormzero : ∀ j, energy h (n j+1)*normalizedDensity (C j)=0 := by
    intro j
    rw [energy,dif_pos (h2 j)]
    simp only [normalizedDensity,Matrix.mul_smul,hz j,smul_zero]
  have hsize : Tendsto (fun j => n j+1) atTop atTop := (Filter.tendsto_add_atTop_nat 1).comp hdiv
  refine ⟨C,hC,fun j => ⟨raw_trace_positive A (n j) _ (C j) (hC j),hz j⟩,?_⟩
  exact actual_obc_compatible_FF_limit hc h hh (fun j => n j+1) (fun _ => by omega) hsize
    (fun j => normalizedDensity (C j)) (fun j => (hnorm j).1) (fun j => (hnorm j).2) hnormzero

#print axioms raw_normalized_properties
#print axioms raw_zero_obc_FF_limit
end B22Continuation.MPSRawZeroStateALimit
