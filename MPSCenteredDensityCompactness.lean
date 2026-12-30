import MPSFiniteStateExtension
import MPSStationaryExists

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder RealInnerProductSpace Topology
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSCenteredDensityCompactness
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPaddingTransport B22Continuation.MPSStationaryExists
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

abbrev LocalHermitian (n : ℕ) := HermitianMatrix (Word σ (n+n+1))
abbrev DensityState (n : ℕ) := {X : LocalHermitian (σ:=σ) n // X ∈ densitySet}
abbrev DensityFamily := ∀ n : ℕ, DensityState (σ:=σ) n
local instance densityCompact (n : ℕ) : CompactSpace (DensityState (σ:=σ) n) :=
  isCompact_iff_compactSpace.mp (densitySet_compact (b:=Word σ (n+n+1)))

/-- One common subsequence converges at EVERY fixed centered volume. -/
theorem centered_density_subsequence (u : ℕ → DensityFamily (σ:=σ)) :
    ∃ (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ), StrictMono phi ∧
      ∀ n, Tendsto (fun k => (u (phi k) n).val) atTop (nhds (F n).val) := by
  have hk : IsCompact (Set.univ : Set (DensityFamily (σ:=σ))) := isCompact_univ
  obtain ⟨F,hF,phi,hphi,hlim⟩ := hk.tendsto_subseq (fun _ => Set.mem_univ _)
  refine ⟨F,phi,hphi,fun n => ?_⟩
  exact ((continuous_subtype_val.comp (continuous_apply n)).tendsto F).comp hlim

theorem castMat_hermitian {a c : ℕ} (he : a=c)
    (B : Matrix (Word σ a) (Word σ a) ℂ) (hB : B.IsHermitian) : (castMat he B).IsHermitian := by
  cases he; exact hB

def centeredObservable (n : ℕ) (B : LocalHermitian (σ:=σ) n) : LocalHermitian (σ:=σ) (n+1) :=
  HermitianMatrix.ofMatrix _
    (castMat (show (n+n+1)+1+1=(n+1)+(n+1)+1 by omega)
      (embedLeft (embedRight (HermitianMatrix.toMatrix _ B))))
    (castMat_hermitian _ _ (embedLeft_hermitian (embedRight_hermitian (HermitianMatrix.toMatrix_isHermitian _ B))))

theorem centeredObservable_matrix (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    HermitianMatrix.toMatrix _ (centeredObservable n B)=
      castMat (show (n+n+1)+1+1=(n+1)+(n+1)+1 by omega)
        (embedLeft (embedRight (HermitianMatrix.toMatrix _ B))) :=
  HermitianMatrix.toMatrix_ofMatrix _ _ _

def CenteredCompatible (F : DensityFamily (σ:=σ)) : Prop :=
  ∀ n (B : LocalHermitian (σ:=σ) n),
    inner ℝ (centeredObservable n B) (F (n+1)).val=inner ℝ B (F n).val

/-- Eventual finite-density compatibility is closed under the single common
subsequence. No infinite-state existence or FF uniqueness is assumed here. -/
theorem centered_compatibility_limit (u : ℕ → DensityFamily (σ:=σ))
    (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (hlim : ∀ n, Tendsto (fun k => (u (phi k) n).val) atTop (nhds (F n).val))
    (hcompat : ∀ n (B : LocalHermitian (σ:=σ) n), ∀ᶠ k in atTop,
      inner ℝ (centeredObservable n B) (u k (n+1)).val=inner ℝ B (u k n).val) :
    CenteredCompatible F := by
  intro n B
  have hl : Tendsto (fun k => inner ℝ (centeredObservable n B) (u (phi k) (n+1)).val) atTop
      (nhds (inner ℝ (centeredObservable n B) (F (n+1)).val)) := tendsto_const_nhds.inner (hlim (n+1))
  have hr : Tendsto (fun k => inner ℝ B (u (phi k) n).val) atTop
      (nhds (inner ℝ B (F n).val)) := tendsto_const_nhds.inner (hlim n)
  have he := hphi.tendsto_atTop.eventually (hcompat n B)
  exact tendsto_nhds_unique (hl.congr' he) hr

/-- Fixed local FF constraints survive the limit; this does not assert that
all compatible density families have already been identified with C*-states. -/
theorem local_zero_expectation_limit (u : ℕ → DensityFamily (σ:=σ))
    (F : DensityFamily (σ:=σ)) (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (hlim : ∀ n, Tendsto (fun k => (u (phi k) n).val) atTop (nhds (F n).val))
    (n : ℕ) (B : LocalHermitian (σ:=σ) n)
    (hz : ∀ᶠ k in atTop, inner ℝ B (u k n).val=0) : inner ℝ B (F n).val=0 := by
  have hl : Tendsto (fun k => inner ℝ B (u (phi k) n).val) atTop
      (nhds (inner ℝ B (F n).val)) := tendsto_const_nhds.inner (hlim n)
  have he := hphi.tendsto_atTop.eventually hz
  exact tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds

#print axioms centered_density_subsequence
#print axioms centeredObservable_matrix
#print axioms centered_compatibility_limit
#print axioms local_zero_expectation_limit
end B22Continuation.MPSCenteredDensityCompactness
