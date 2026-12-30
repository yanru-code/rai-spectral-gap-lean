import MPSSimilarityGauge

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSGaugeNormalization
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem positive_factor_inverse (R : Matrix b b ℂ) (hR : R.PosDef) :
    ∃ S T : Matrix b b ℂ, S*T=1 ∧ T*S=1 ∧ R=S*Sᴴ := by
  obtain ⟨X,hX,hRX⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (Matrix.isStrictlyPositive_iff_posDef.mpr hR)
  rcases hX with ⟨u,rfl⟩
  have hi : u.inv*u.val=1 := Units.inv_mul u
  have hv : u.val*u.inv=1 := Units.mul_inv u
  refine ⟨u.valᴴ,u.invᴴ,?_,?_,?_⟩
  · rw [← Matrix.conjTranspose_mul,hi,Matrix.conjTranspose_one]
  · rw [← Matrix.conjTranspose_mul,hv,Matrix.conjTranspose_one]
  · simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using hRX

theorem gauge_unital (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hTS : T*S=1) (hfixed : (∑ a, A a * (S*Sᴴ) * (A a)ᴴ)=S*Sᴴ) :
    (∑ a, B22Continuation.MPSSimilarityGauge.gauge A S T a * (B22Continuation.MPSSimilarityGauge.gauge A S T a)ᴴ)=1 := by
  calc
    _ = T * (∑ a, A a * (S*Sᴴ) * (A a)ᴴ) * Tᴴ := by
      simp only [B22Continuation.MPSSimilarityGauge.gauge,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = T*(S*Sᴴ)*Tᴴ := by rw [hfixed]
    _ = (T*S)*(T*S)ᴴ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [hTS]; simp

theorem gauge_stationary (A : σ → Matrix b b ℂ) (S T L : Matrix b b ℂ)
    (hST : S*T=1) (hfixed : dualTransfer A L=L) :
    dualTransfer (B22Continuation.MPSSimilarityGauge.gauge A S T) (Sᴴ*L*S)=Sᴴ*L*S := by
  have hinv : Tᴴ*Sᴴ=1 := by rw [← Matrix.conjTranspose_mul,hST,Matrix.conjTranspose_one]
  calc
    _ = Sᴴ*(∑ a, (A a)ᴴ*L*A a)*S := by
      simp only [dualTransfer,B22Continuation.MPSSimilarityGauge.gauge,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,
        Matrix.mul_assoc,cancel_inside S T _ hST,cancel_inside Tᴴ Sᴴ _ hinv]
    _ = _ := by rw [show (∑ a, (A a)ᴴ*L*A a)=L from hfixed]

theorem gauge_trace (S L : Matrix b b ℂ) : (Sᴴ*L*S).trace=(L*(S*Sᴴ)).trace := by
  rw [← Matrix.mul_assoc]
  exact (Matrix.trace_mul_cycle L S Sᴴ).symm

theorem gauge_posDef (S T L : Matrix b b ℂ) (hTS : T*S=1) (hL : L.PosDef) :
    (Sᴴ*L*S).PosDef := by
  apply hL.conjTranspose_mul_mul_same
  intro x y hxy
  have h := congrArg (fun v => T *ᵥ v) hxy
  simpa only [Matrix.mulVec_mulVec,hTS,Matrix.one_mulVec] using h

theorem gauge_density_normalization (A : σ → Matrix b b ℂ) (S T L : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) (n : ℕ) :
    localDensity (B22Continuation.MPSSimilarityGauge.gauge A S T) n (Sᴴ*L*S)=twoBoundaryDensity A n L (S*Sᴴ) := by
  have hr : T*(S*Sᴴ)*Tᴴ=1 := by
    calc
      _ = (T*S)*(T*S)ᴴ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hTS]; simp
  have he := twoBoundaryDensity_gauge A S T hST hTS n L (S*Sᴴ)
  rw [hr] at he
  ext w v
  have hx := congrArg (fun M : Matrix (Word σ n) (Word σ n) ℂ => M w v) he
  simpa only [twoBoundaryDensity,localDensity,Matrix.mul_one] using hx

/-- Canonical witness constructed from faithful left/right fixed points.
The fixed-point existence theorem for a bare primitive CP map is not hidden here. -/
theorem canonicalize_faithful_fixed_points (A : σ → Matrix b b ℂ) (L R : Matrix b b ℂ)
    (hL : L.PosDef) (hR : R.PosDef) (hleft : dualTransfer A L=L)
    (hright : (∑ a, A a*R*(A a)ᴴ)=R) (hnorm : (L*R).trace=1) :
    ∃ S T : Matrix b b ℂ, S*T=1 ∧ T*S=1 ∧
      (∑ a, B22Continuation.MPSSimilarityGauge.gauge A S T a*(B22Continuation.MPSSimilarityGauge.gauge A S T a)ᴴ)=1 ∧
      (Sᴴ*L*S).PosDef ∧ (Sᴴ*L*S).trace=1 ∧
      dualTransfer (B22Continuation.MPSSimilarityGauge.gauge A S T) (Sᴴ*L*S)=Sᴴ*L*S ∧
      ∀ n, localDensity (B22Continuation.MPSSimilarityGauge.gauge A S T) n (Sᴴ*L*S)=twoBoundaryDensity A n L R := by
  obtain ⟨S,T,hST,hTS,hRfactor⟩ := positive_factor_inverse R hR
  refine ⟨S,T,hST,hTS,gauge_unital A S T hTS ?_,gauge_posDef S T L hTS hL,?_,
    gauge_stationary A S T L hST hleft,?_⟩
  · rwa [← hRfactor]
  · rw [gauge_trace,← hRfactor,hnorm]
  · intro n
    rw [gauge_density_normalization A S T L hST hTS n,← hRfactor]

#print axioms positive_factor_inverse
#print axioms gauge_unital
#print axioms gauge_stationary
#print axioms gauge_trace
#print axioms gauge_posDef
#print axioms gauge_density_normalization
#print axioms canonicalize_faithful_fixed_points
end B22Continuation.MPSGaugeNormalization
