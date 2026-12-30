import MPSTruePeriodicDecomposition

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSTruePeriodicMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSTruePeriodicDecomposition
open B22Continuation.MPSFiniteCorePhysical B22Continuation.MPSFiniteOutsideFF
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSFinitePlacedEndpoint
open B22Continuation.MPSCanonicalState B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPeriodicPositiveEnergyRatio
open B22Continuation.MPSPeriodicLiminfGap
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem true_periodic_action (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) :
    periodicHamiltonian h (k+(j+2)) (by omega)*physicalU A rho j k=
      physicalObservable j k (effectiveInput h k)*physicalU A rho j k := by
  rw [true_periodic_decomposition,Matrix.add_mul,
    actual_suffix_internal_zero A rho hrho h hh hff,zero_add]

/-- True periodic first and COMPLETE second moments, including the actual
last/first bond. No selected-ground orthogonality or kernel rank condition. -/
theorem true_periodic_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ) :
    let V := physicalU A rho j k
    let H := periodicHamiltonian h (k+(j+2)) (by omega)
    Vᴴ*H*V=amplify (placedFinite A rho j) (effectiveInput h k) ∧
      Vᴴ*(H*H)*V=amplify (placedFinite A rho j) (effectiveInput h k*effectiveInput h k) := by
  let V := physicalU A rho j k
  let H := periodicHamiltonian h (k+(j+2)) (by omega)
  let B := physicalObservable j k (effectiveInput h k)
  have ha : H*V=B*V := true_periodic_action A rho hrho h hh hff j k
  have hH : H.IsHermitian := (periodicHamiltonian_psd h hh (k+(j+2)) (by omega)).isHermitian
  have hX : (effectiveInput h k).PosSemidef := (openAt_psd h hh (k+2) (by omega)).submatrix _
  have hB : B.PosSemidef := by
    exact ((hX.kronecker (Matrix.PosSemidef.one :
      (1 : Matrix (Word σ j) (Word σ j) ℂ).PosSemidef)).submatrix
      (coreOutsideEquiv j)).submatrix (Fin.appendEquiv k (j+2)).symm
  have hb : Vᴴ*H=Vᴴ*B := by
    have he := congrArg Matrix.conjTranspose ha
    simpa only [Matrix.conjTranspose_mul,hH.eq,hB.isHermitian.eq] using he
  constructor
  · calc
      _ = Vᴴ*(H*V) := by rw [Matrix.mul_assoc]
      _ = Vᴴ*(B*V) := by rw [ha]
      _ = _ := by simpa only [V,B,Matrix.mul_assoc] using finite_physical_compression A rho j k (effectiveInput h k)
  · calc
      _ = (Vᴴ*H)*(H*V) := by simp only [H,V,Matrix.mul_assoc]
      _ = (Vᴴ*B)*(B*V) := by rw [ha,hb]
      _ = Vᴴ*physicalObservable j k (effectiveInput h k*effectiveInput h k)*V := by
        rw [physical_observable_square]
        simp only [B,Matrix.mul_assoc]
      _ = _ := finite_physical_compression A rho j k _

theorem true_periodic_state_moments (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ)
    (tau : Matrix (Word σ k×(b×b)) (Word σ k×(b×b)) ℂ) :
    let C := physicalU A rho j k*tau*(physicalU A rho j k)ᴴ
    let H := periodicHamiltonian h (k+(j+2)) (by omega)
    (C*H).trace=(tau*amplify (placedFinite A rho j) (effectiveInput h k)).trace ∧
      (C*(H*H)).trace=(tau*amplify (placedFinite A rho j) (effectiveInput h k*effectiveInput h k)).trace := by
  have he := true_periodic_compression A rho hrho h hh hff j k
  have ht (O : Matrix (Word σ (k+(j+2))) (Word σ (k+(j+2))) ℂ) :
      (physicalU A rho j k*tau*(physicalU A rho j k)ᴴ*O).trace=
        (tau*((physicalU A rho j k)ᴴ*O*physicalU A rho j k)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (physicalU A rho j k)
      (tau*(physicalU A rho j k)ᴴ*O)
  constructor
  · rw [ht,he.1]
  · rw [ht,he.2]

/-- A true finite periodic gap bound from the finite new CP map. The
positive-energy premise is explicit here and must be derived from old/new
CP order in the next bridge, not added to the original manuscript model. -/
theorem true_periodic_gap_from_new_CP (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j k : ℕ)
    (tau : Matrix (Word σ k×(b×b)) (Word σ k×(b×b)) ℂ) (htau : tau.PosSemidef)
    (hE : 0<(tau*amplify (placedFinite A rho j) (effectiveInput h k)).trace.re) :
    periodicGap h (k+(j+2))≤
      (tau*amplify (placedFinite A rho j) (effectiveInput h k*effectiveInput h k)).trace.re/
        (tau*amplify (placedFinite A rho j) (effectiveInput h k)).trace.re := by
  have hm := true_periodic_state_moments A rho hrho h hh hff j k tau
  have hc := htau.mul_mul_conjTranspose_same (physicalU A rho j k)
  have hp : 0<(physicalU A rho j k*tau*(physicalU A rho j k)ᴴ*periodicHamiltonian h (k+(j+2)) (by omega)).trace.re := by
    rwa [hm.1]
  have hb := actual_periodic_gap_le_ratio h hh (k+(j+2)) (by omega) _ hc hp
  simpa only [hm.1,hm.2] using hb

#print axioms true_periodic_action
#print axioms true_periodic_compression
#print axioms true_periodic_state_moments
#print axioms true_periodic_gap_from_new_CP
end B22Continuation.MPSTruePeriodicMoments
