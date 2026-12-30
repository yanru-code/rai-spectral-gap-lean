import MPSPreparedEnergyEquivalence

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace Topology
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSMixedPreparedEnergy
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCoreEmissionEnergy B22Continuation.MPSPreparedEnergyEquivalence
open B22Continuation.MPSPreparedGNSGap B22Continuation.MPSGNSQuadraticGap
open B22Continuation.MPSPurificationNorms B22Continuation.MPSPhysicalGNSOverlap
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSCommonLimitEnergyOrder B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSLocalExcitationPreparation
variable {κ v : Type*} [Fintype κ] [DecidableEq κ] [Fintype v] [DecidableEq v]

theorem pure_trace_norm_sq (Z : Matrix κ v ℂ) : (pureMatrix Z).trace.re=‖vectorize Z‖^2 := by
  rw [vectorize_norm_sq]
  simp [pureMatrix,column,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

theorem pure_trace_overlap (C Z : Matrix κ v ℂ) :
    (pureMatrix Z*pureMatrix C).trace.re=‖⟪vectorize C,vectorize Z⟫_ℂ‖^2 := by
  let U := column Z
  let V := column C
  have he : (U*Uᴴ*(V*Vᴴ)).trace=((Vᴴ*U)*(Vᴴ*U)ᴴ).trace := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (U*Uᴴ*V) Vᴴ
  have hv : (Vᴴ*U) () ()=⟪vectorize C,vectorize Z⟫_ℂ := by
    simp [V,U,column,vectorize,PiLp.inner_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  have hunit (M : Matrix Unit Unit ℂ) : (M*Mᴴ).trace=M () ()*star (M () ()) := by
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hnorm (z : ℂ) : (z*star z).re=‖z‖^2 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  change (U*Uᴴ*(V*Vᴴ)).trace.re=_
  rw [he,hunit,hv]
  exact hnorm _

def sqrtColumnFamily (tau : Matrix (κ×v) (κ×v) ℂ) (j : κ×v) : Matrix κ v ℂ :=
  fun w a => CFC.sqrt tau (w,a) j

theorem real_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i,f i).re=∑ i,(f i).re := map_sum Complex.reCLM f Finset.univ

/-- Exact finite PSD decomposition; no eigenvector normalization or
trace-one assumption. Every trace scale is retained. -/
theorem psd_pure_decomposition (tau : Matrix (κ×v) (κ×v) ℂ) (htau : tau.PosSemidef) :
    tau=∑ j : κ×v,pureMatrix (sqrtColumnFamily tau j) := by
  have hs : (CFC.sqrt tau)ᴴ=CFC.sqrt tau :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg tau)).isHermitian.eq
  calc
    _ = CFC.sqrt tau*(CFC.sqrt tau)ᴴ := by rw [hs,CFC.sqrt_mul_sqrt_self tau htau.nonneg]
    _ = _ := by
      ext p q
      simp [pureMatrix,column,sqrtColumnFamily,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply]

theorem sqrtColumn_norm_sum (tau : Matrix (κ×v) (κ×v) ℂ) (htau : tau.PosSemidef) :
    (∑ j : κ×v,‖vectorize (sqrtColumnFamily tau j)‖^2)=tau.trace.re := by
  conv_rhs => rw [psd_pure_decomposition tau htau]
  simp only [Matrix.trace_sum,real_sum,pure_trace_norm_sq]

theorem sqrtColumn_overlap_sum (tau : Matrix (κ×v) (κ×v) ℂ) (htau : tau.PosSemidef)
    (C : Matrix κ v ℂ) :
    (∑ j : κ×v,‖⟪vectorize C,vectorize (sqrtColumnFamily tau j)⟫_ℂ‖^2)=
      (tau*pureMatrix C).trace.re := by
  conv_rhs => rw [psd_pure_decomposition tau htau]
  simp only [Matrix.sum_mul,Matrix.trace_sum,real_sum,pure_trace_overlap]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- The mixed finite common-limit trace is exactly a sum of GENUINE
prepared GNS quadratic forms, for every finite PSD tau, including rawTau. -/
theorem mixed_GNS_energy_formula (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (k : ℕ) (hspan : wordSpan A k=⊤)
    (tau : Matrix (Word σ k×(b×b)) (Word σ k×(b×b)) ℂ) (htau : tau.PosSemidef) :
    (∑ j : Word σ k×(b×b),
      gnsLocalEnergy (canonicalState A rho hrho.posSemidef ht hf hu) h k
        (preparedLocalMatrix A rho k (sqrtColumnFamily tau j)))=
      (tau*stateEnergyMatrix A rho h k).trace.re := by
  conv_rhs => rw [psd_pure_decomposition tau htau]
  simp only [Matrix.sum_mul,Matrix.trace_sum,real_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact prepared_GNS_energy_eq_common A rho hrho ht hu hf h hh hff k hspan _

/-- One physical gamma, fixed before ALL core lengths and mixed states.
The lower bound is derived from the original periodic gap, not assumed. -/
theorem model_mixed_energy_gap (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hspan : ∀ N, s≤N → wordSpan A N=⊤)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ,0<gamma ∧ ∀ k : ℕ,s≤k →
      ∀ tau : Matrix (Word σ k×(b×b)) (Word σ k×(b×b)) ℂ,tau.PosSemidef →
        gamma*(tau.trace.re-(tau*chiProjector A rho k).trace.re)≤
          (tau*stateEnergyMatrix A rho h k).trace.re := by
  obtain ⟨gamma,hgamma,hgap⟩ := prepared_physical_GNS_gap hc h hh A rho hrho ht hf hu hff s hspan hunique hl
  refine ⟨gamma,hgamma,?_⟩
  intro k hk tau htau
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hgap k hk (sqrtColumnFamily tau j))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,sqrtColumn_norm_sum tau htau] at hsum
  have ho : (∑ j : Word σ k×(b×b),‖⟪purification A rho k,vectorize (sqrtColumnFamily tau j)⟫_ℂ‖^2)=
      (tau*chiProjector A rho k).trace.re := sqrtColumn_overlap_sum tau htau (coefficient A rho k)
  rw [ho,mixed_GNS_energy_formula A rho hrho ht hu hf h hh hff k (hspan k hk) tau htau] at hsum
  exact hsum

#print axioms pure_trace_norm_sq
#print axioms pure_trace_overlap
#print axioms psd_pure_decomposition
#print axioms sqrtColumn_norm_sum
#print axioms sqrtColumn_overlap_sum
#print axioms mixed_GNS_energy_formula
#print axioms model_mixed_energy_gap
end B22Continuation.MPSMixedPreparedEnergy
