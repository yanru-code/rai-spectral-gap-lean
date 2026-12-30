import MPSBareTensorState
import MPSBareSupportMain

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 70000
namespace B22Continuation.MPSAbstractStateMain
open B22Continuation.MPSWordNesting B22Continuation.MPSBareTensorState
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSRepresentationMain
open B22Continuation.MPSBareSupportMain
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Nonempty b]

/-- Explicit representation convention. Identifying an external convention
with this predicate remains a separate semantic obligation. -/
def HasBareInjectiveRepresentation (omega : QuantumState σ) : Prop :=
  ∃ (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k)),bareTensorState B k hk hinj=omega

theorem main_from_bare_injective_state
    (hdim : 2≤Fintype.card σ) (omega : QuantumState σ)
    (hrep : HasBareInjectiveRepresentation (b:=b) omega)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : IsFF omega h) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ A : σ → Matrix b b ℂ, FullConclusion A h := by
  obtain ⟨B,k,hk,hinj,hstate⟩ := hrep
  have hff' : IsFF (bareTensorState B k hk hinj) h := by rwa [hstate]
  have hs := bareTensorState_ff_support B k hk hinj h hh hff'
  obtain ⟨A,hGS,hmain⟩ := bare_tensor_support_main hdim B k hk hinj h hh hne hup hs omega hunique hl
  exact ⟨A,hmain⟩

set_option pp.proofs false in
#print main_from_bare_injective_state
set_option pp.fullNames true in
#print axioms main_from_bare_injective_state
end B22Continuation.MPSAbstractStateMain
