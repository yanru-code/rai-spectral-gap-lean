import MPSPointwiseAuxiliaryFace
import MPSRawSDPLinearCoordinates

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace B22Continuation.MPSRawMPSLevelEquivalence
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSGroundProjection B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSRawAuxiliaryGroundConstraint B22Continuation.MPSPointwiseAuxiliaryFace
open B22Continuation.MPSRawSDPLinearCoordinates B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.QFaceBoundaryBounds
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSInjectivityEquivalence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def mpsConservativeValues (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (m : ℕ) (hm : 4≤m) : Set ℝ :=
  {delta | ∃ Y : Matrix (Word σ (m-1)) (Word σ (m-1)) ℂ,Y.IsHermitian ∧
    Y=excitedProjection A (m-1)*Y*excitedProjection A (m-1) ∧
    (excitedProjection A m*conservativeSlack h m hm delta Y*excitedProjection A m).PosSemidef}

def mpsConservativeOptimum (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (m : ℕ) (hm : 4≤m) : ℝ := sSup (mpsConservativeValues A h m hm)

/-- Full cross blocks vanish for supported auxiliaries, so compression
does not discard an unverified positivity condition. -/
theorem supported_slack (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n) (delta : ℝ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ) (hY : Y.IsHermitian)
    (hface : Y=excitedProjection A n*Y*excitedProjection A n) :
    conservativeSlack h (n+1) (by omega) delta Y=
      excitedProjection A (n+1)*conservativeSlack h (n+1) (by omega) delta Y*excitedProjection A (n+1) := by
  have hB := (physicalWindow_psd h hh (n+1) (by omega) 0).isHermitian
  have hsc : ((delta : ℂ) • physicalWindow h (n+1) (by omega) 0).IsHermitian := by
    change ((delta : ℂ) • physicalWindow h (n+1) (by omega) 0)ᴴ=_
    rw [Matrix.conjTranspose_smul,hB.eq]
    simp
  have hS : (conservativeSlack h (n+1) (by omega) delta Y).IsHermitian := by
    change (cutoffJ h (n+1) (by omega)-(delta : ℂ) • physicalWindow h (n+1) (by omega) 0+
      (embedLeft Y-embedRight Y)).IsHermitian
    exact ((cutoffJ_hermitian h hh hup n hn).sub hsc).add ((embedLeft_hermitian hY).sub (embedRight_hermitian hY))
  have hco : (embedLeft Y-embedRight Y)*groundProjection A (n+1)=0 := by
    simpa only [coboundary,excitedProjection,sub_sub_cancel] using coboundary_ground_annihilation A n Y hface
  have hz : conservativeSlack h (n+1) (by omega) delta Y*groundProjection A (n+1)=0 := by
    change (cutoffJ h (n+1) (by omega)-(delta : ℂ) • physicalWindow h (n+1) (by omega) 0+
      (embedLeft Y-embedRight Y))*groundProjection A (n+1)=0
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,cutoff_ground_zero A rho hrho h hh hff,
      physical_local_ground_zero A rho hrho h hh hff,hco,smul_zero,sub_self,add_zero]
  exact supported_constraint_on_face hS (excitedProjection_hermitian A (n+1))
    (by simpa only [excitedProjection,sub_sub_cancel] using hz)

theorem raw_values_eq_mps (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (m : ℕ) (hm : 4≤m) :
    conservativeValues h m hm=mpsConservativeValues A h m hm := by
  cases m with
  | zero => omega
  | succ n =>
    ext delta
    simp only [conservativeValues,mpsConservativeValues,Set.mem_setOf_eq,Nat.add_sub_cancel]
    constructor
    · rintro ⟨Y,hY,hcert⟩
      obtain ⟨hZ,hright,hleft,hface,heq⟩ := pointwise_auxiliary_face A rho hrho ht hu hf r hspan h hh hff n (by omega) delta Y hY hcert
      refine ⟨_,hZ,hface,?_⟩
      have hnew := hcert
      rw [← heq] at hnew
      have hc := hnew.conjTranspose_mul_mul_same (excitedProjection A (n+1))
      simpa only [(excitedProjection_hermitian A (n+1)).eq] using hc
    · rintro ⟨Y,hY,hface,hcert⟩
      refine ⟨Y,hY,?_⟩
      rw [supported_slack A rho hrho h hh hup hff n (by omega) delta Y hY hface]
      exact hcert

/-- Original canonical tensor data imply exact equality at EVERY raw
level >=4, not merely levels beyond injectivity or an asymptotic equality. -/
theorem original_all_levels_equivalence (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m)) :
    ∀ (m : ℕ) (hm : 4≤m),conservativeValues h m hm=mpsConservativeValues A h m hm ∧
      conservativeOptimum h m hm=mpsConservativeOptimum A h m hm := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  intro m hm
  have he := raw_values_eq_mps A rho hpd ht hu hf (s-1) hspan h hh hup hff' m hm
  exact ⟨he,congrArg sSup he⟩

#print axioms supported_slack
#print axioms raw_values_eq_mps
#print axioms original_all_levels_equivalence
end B22Continuation.MPSRawMPSLevelEquivalence
