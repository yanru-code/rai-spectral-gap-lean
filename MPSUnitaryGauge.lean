import MPSGaugeNormalization
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSUnitaryGauge
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSGaugeNormalization B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem injectivity_gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) (n : ℕ) (hinj : Function.Injective (boundaryMap A n)) :
    Function.Injective (boundaryMap (B22Continuation.MPSSimilarityGauge.gauge A S T) n) := by
  intro B C hBC
  have he : S*B*T=S*C*T := hinj (by
    rw [← boundaryMap_gauge A S T hST hTS,← boundaryMap_gauge A S T hST hTS]
    exact hBC)
  have h := congrArg (fun M : Matrix b b ℂ => T*M*S) he
  simpa only [Matrix.mul_assoc,hTS,Matrix.mul_one,cancel_inside T S _ hTS] using h

/-- Spectral-theorem gauge fixing: unitary diagonalization preserves BOTH
canonical equations and every physical local density. -/
theorem diagonal_canonical_gauge (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (htrace : rho.trace=1) (hstationary : dualTransfer A rho=rho)
    (hunital : (∑ a, A a*(A a)ᴴ)=1) :
    ∃ (U : Matrix b b ℂ) (r : b → ℝ), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧
      Uᴴ*rho*U=Matrix.diagonal (fun i => (r i : ℂ)) ∧ (∀ i, 0<r i) ∧
      (Matrix.diagonal (fun i => (r i : ℂ))).trace=1 ∧
      (∑ a, B22Continuation.MPSSimilarityGauge.gauge A U Uᴴ a *
        (B22Continuation.MPSSimilarityGauge.gauge A U Uᴴ a)ᴴ)=1 ∧
      dualTransfer (B22Continuation.MPSSimilarityGauge.gauge A U Uᴴ)
        (Matrix.diagonal (fun i => (r i : ℂ)))=Matrix.diagonal (fun i => (r i : ℂ)) ∧
      ∀ n, localDensity (B22Continuation.MPSSimilarityGauge.gauge A U Uᴴ) n
        (Matrix.diagonal (fun i => (r i : ℂ)))=localDensity A n rho := by
  let u := hrho.isHermitian.eigenvectorUnitary
  let U : Matrix b b ℂ := u.val
  let r := hrho.isHermitian.eigenvalues
  have hUU : U*Uᴴ=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self u
  have hU'U : Uᴴ*U=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
  have hspec : rho=U*Matrix.diagonal (fun i => (r i : ℂ))*Uᴴ := by
    simpa only [U,u,r,Unitary.conjStarAlgAut_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def]
      using hrho.isHermitian.spectral_theorem
  have hdiag : Uᴴ*rho*U=Matrix.diagonal (fun i => (r i : ℂ)) := by
    rw [hspec]
    simp only [Matrix.mul_assoc,hU'U,Matrix.mul_one,cancel_inside Uᴴ U _ hU'U]
  refine ⟨U,r,hUU,hU'U,hdiag,(fun i => hrho.eigenvalues_pos i),?_,?_,?_,?_⟩
  · rw [← hdiag,gauge_trace,hUU,Matrix.mul_one,htrace]
  · apply gauge_unital A U Uᴴ hU'U
    rw [hUU]
    simpa only [Matrix.mul_one] using hunital
  · have he := gauge_stationary A U Uᴴ rho hUU hstationary
    rwa [hdiag] at he
  · intro n
    have he := gauge_density_normalization A U Uᴴ rho hUU hU'U n
    rw [hdiag,hUU] at he
    ext w v
    have hx := congrArg (fun M : Matrix (Word σ n) (Word σ n) ℂ => M w v) he
    simpa only [twoBoundaryDensity,localDensity,Matrix.mul_one] using hx

#print axioms injectivity_gauge
#print axioms diagonal_canonical_gauge
end B22Continuation.MPSUnitaryGauge
