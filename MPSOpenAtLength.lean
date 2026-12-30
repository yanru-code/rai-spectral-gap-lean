
import MPSCanonicalLowerBound
import MPSFaithfulDensity

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSOpenAtLength
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSCanonicalLowerBound B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Only a dependent type transport; all windows retain coefficient one. -/
def openAt {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (R : ℕ) (hR : s ≤ R) :
    Matrix (Word σ R) (Word σ R) ℂ :=
  cast (congrArg (fun n => Matrix (Word σ n) (Word σ n) ℂ)
    (show s+(R-s)=R by omega)) (openHamiltonian h (R-s))

theorem openAt_add {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ)
    (hR : s ≤ s+k) : openAt h (s+k) hR = openHamiltonian h k := by
  unfold openAt
  apply eq_of_heq
  apply (cast_heq _ _).trans
  congr 1
  omega

theorem openAt_psd {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ)
    (hh : h.PosSemidef) (R : ℕ) (hR : s ≤ R) : (openAt h R hR).PosSemidef := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [openAt_add]
  exact openHamiltonian_psd hh k

theorem openAt_on_face {s : ℕ} (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ s) (Word σ s) ℂ) (hh : h.PosSemidef)
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (hff : (h * density A s W).trace = 0) (R : ℕ) (hR : s ≤ R) :
    openAt h R hR = excitedProjection A R * openAt h R hR * excitedProjection A R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [openAt_add]
  exact open_on_face_of_ff_density A s k W hW h hh hff

theorem canonicalAt_on_face (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (R : ℕ) (hR : s ≤ R) :
    openAt (excitedProjection A s) R hR =
      excitedProjection A R * openAt (excitedProjection A s) R hR * excitedProjection A R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [openAt_add]
  exact canonicalParent_on_face A s hs hspan k

theorem canonicalAt_lower_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (R : ℕ) (hR : s ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ (openAt (excitedProjection A s) R hR - γ • excitedProjection A R).PosSemidef := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [openAt_add]
  exact canonicalParent_lower_bound A s hs hspan k

#print axioms openAt_add
#print axioms openAt_psd
#print axioms openAt_on_face
#print axioms canonicalAt_on_face
#print axioms canonicalAt_lower_bound
end B22Continuation.MPSOpenAtLength
