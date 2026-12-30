import MPSDisjointPadding

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 450000
set_option autoImplicit false
namespace B22Continuation.MPSActualBufferGeometry
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSGroundProjection B22Continuation.MPSPaddingTransport
open B22Continuation.MPSLocalParent B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSRightBufferBound B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSDisjointPadding
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- GEO-01: disjointness is the original physical site-length inequality.
Commutation is proved, not assumed. -/
theorem actual_buffer_commute (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1) :
    leftBufferQ A s a p*rightBufferQ A s a p=rightBufferQ A s a p*leftBufferQ A s a p := by
  have hc := disjoint_end_padding_commute (excitedProjection A (s+a))
    (excitedProjection A (s+a)) (p+1) (by omega)
  have he := congrArg (castMat (Nat.add_assoc s a (p+1))) hc
  simpa only [castMat_mul,leftBufferQ,rightBufferQ] using he

theorem actual_buffer_complements_commute (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1) :
    (1-leftBufferQ A s a p)*(1-rightBufferQ A s a p)=
      (1-rightBufferQ A s a p)*(1-leftBufferQ A s a p) := by
  have hc := actual_buffer_commute A s a p hdis
  have he : (1-leftBufferQ A s a p)*(1-rightBufferQ A s a p)-
      (1-rightBufferQ A s a p)*(1-leftBufferQ A s a p)=
      leftBufferQ A s a p*rightBufferQ A s a p-rightBufferQ A s a p*leftBufferQ A s a p := by noncomm_ring
  apply sub_eq_zero.mp
  rw [he,hc,sub_self]

theorem actual_bufferFilter_projection (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1) :
    (bufferFilter A s a p).IsHermitian ∧ bufferFilter A s a p*bufferFilter A s a p=bufferFilter A s a p := by
  have hq := bufferQ_psd A s a p
  have hi := bufferQ_idempotent A s a p
  exact commuting_product_projection _ _ (Matrix.isHermitian_one.sub hq.1.isHermitian)
    (Matrix.isHermitian_one.sub hq.2.isHermitian) (complement_idempotent hi.1)
    (complement_idempotent hi.2) (actual_buffer_complements_commute A s a p hdis)

theorem actual_joint_mass (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1)
    (rho : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) (hrho : rho.PosSemidef) :
    rho.trace.re-(rho*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re ≤
      (bufferFilter A s a p*rho*bufferFilter A s a p).trace.re := by
  have hq := bufferQ_psd A s a p
  have hi := bufferQ_idempotent A s a p
  have hm := two_projection_mass rho _ _ hrho (Matrix.isHermitian_one.sub hq.1.isHermitian)
    (Matrix.isHermitian_one.sub hq.2.isHermitian) (complement_idempotent hi.1)
    (complement_idempotent hi.2) (actual_buffer_complements_commute A s a p hdis)
  simpa only [sub_sub_cancel,bufferFilter] using hm

theorem actual_normalized_joint_mass (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    1-(normalizedDensity C*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re ≤
      (bufferFilter A s a p*normalizedDensity C*bufferFilter A s a p).trace.re := by
  have ht := raw_trace_positive A (s+(a+p)) _ C hC
  have hn := normalized_psd_trace C hC.1 (fun hz => by simpa [hz] using ht)
  have hm := actual_joint_mass A s a p hdis (normalizedDensity C) hn.1
  simpa only [hn.2,Complex.one_re] using hm

/-- Full GEO-01 physical instance: the genuine joint projection preserves
mass >=1-w and the filtered witness remains orthogonal to the global MPS space. -/
theorem actual_joint_witness (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ)
    (hdis : 2*(s+a) ≤ s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    let X := bufferFilter A s a p*normalizedDensity C*bufferFilter A s a p
    X.PosSemidef ∧ X*groundProjection A (s+(a+p)+1)=0 ∧
      1-(normalizedDensity C*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re ≤ X.trace.re := by
  have hp := actual_bufferFilter_projection A s a p hdis
  have hx := filtered_witness_ground_orthogonal A s hs hspan a p C hC
  have he : (bufferFilter A s a p)ᴴ=bufferFilter A s a p := hp.1.eq
  simp only [he] at hx
  exact ⟨hx.1,hx.2,actual_normalized_joint_mass A s a p hdis C hC⟩

#print axioms actual_buffer_commute
#print axioms actual_bufferFilter_projection
#print axioms actual_joint_mass
#print axioms actual_normalized_joint_mass
#print axioms actual_joint_witness
end B22Continuation.MPSActualBufferGeometry
