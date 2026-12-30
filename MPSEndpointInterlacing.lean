import MPSEndpointHierarchy
import MPSRawExplicitFeasibility

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSEndpointInterlacing
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSRawExplicitFeasibility B22Continuation.MPSEndpointHierarchy
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem conservative_subset_endpoint (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 4≤n) : conservativeValues h n hn⊆endpointValues h n hn := by
  rintro delta ⟨Y,hY,hcert⟩
  refine ⟨Y,hY,?_⟩
  have he : endpointSlack h n hn delta Y=conservativeSlack h n hn delta Y+(endpointJ h n hn-MPSConservativePeriodicSDP.cutoffJ h n hn) := by
    unfold endpointSlack conservativeSlack
    abel
  rw [he]
  exact hcert.add (endpoint_extra_psd h hh n hn)

theorem endpoint_subset_successor (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :
    endpointValues h n hn⊆conservativeValues h (n+1) (by omega) := by
  cases n with
  | zero => omega
  | succ k =>
    rintro delta ⟨Y,hY,hcert⟩
    refine ⟨embedRight Y,embedRight_hermitian hY,?_⟩
    rw [endpoint_certificate_padding h k (by omega) delta Y]
    exact embedRight_psd hcert

theorem original_endpoint_interlacing (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 4≤n) :
    conservativeOptimum h n hn≤endpointOptimum h n hn ∧
      endpointOptimum h n hn≤conservativeOptimum h (n+1) (by omega) := by
  have hcne := raw_values_nonempty h hh hup n hn
  have hen : (endpointValues h n hn).Nonempty := hcne.mono (conservative_subset_endpoint h hh n hn)
  have hcb := raw_values_bounded_above h hh hne (n+1) (by omega)
  have heb : BddAbove (endpointValues h n hn) := hcb.mono (endpoint_subset_successor h n hn)
  exact ⟨csSup_le_csSup heb hcne (conservative_subset_endpoint h hh n hn),
    csSup_le_csSup hcb hen (endpoint_subset_successor h n hn)⟩

#print axioms conservative_subset_endpoint
#print axioms endpoint_subset_successor
#print axioms original_endpoint_interlacing
end B22Continuation.MPSEndpointInterlacing
