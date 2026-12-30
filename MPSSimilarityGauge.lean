import MPSCanonicalState

noncomputable section
open Matrix
set_option maxHeartbeats 250000
namespace B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSWordNesting
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ) : σ → Matrix b b ℂ :=
  fun a => T * A a * S

theorem cancel_inside (S T X : Matrix b b ℂ) (hST : S*T=1) : S*(T*X)=X := by
  rw [← Matrix.mul_assoc,hST,Matrix.one_mul]

theorem wordProduct_gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) :
    ∀ n (w : Word σ n), wordProduct (gauge A S T) w = T * wordProduct A w * S := by
  intro n
  induction n with
  | zero => intro w; simp [wordProduct,hTS]
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w,wordProduct_cons,wordProduct_cons,ih]
    simp only [gauge,Matrix.mul_assoc,cancel_inside S T _ hST]

theorem boundaryMap_gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) (n : ℕ) (B : Matrix b b ℂ) :
    boundaryMap (gauge A S T) n B = boundaryMap A n (S * B * T) := by
  apply PiLp.ext
  intro w
  change (B * wordProduct (gauge A S T) w).trace = ((S * B * T) * wordProduct A w).trace
  rw [wordProduct_gauge A S T hST hTS]
  calc
    _ = ((B * T) * wordProduct A w * S).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]

theorem groundSpace_gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) (n : ℕ) :
    groundSpace (gauge A S T) n=groundSpace A n := by
  ext v
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨S * B * T,(boundaryMap_gauge A S T hST hTS n B).symm⟩
  · rintro ⟨B,rfl⟩
    refine ⟨T * B * S,?_⟩
    rw [boundaryMap_gauge A S T hST hTS]
    simp only [Matrix.mul_assoc,hST,Matrix.mul_one,cancel_inside S T _ hST]

/-- General two-boundary density before any canonical normalization. -/
def twoBoundaryDensity (A : σ → Matrix b b ℂ) (n : ℕ) (L R : Matrix b b ℂ) :
    Matrix (Word σ n) (Word σ n) ℂ :=
  fun w v => (L * wordProduct A w * R * (wordProduct A v)ᴴ).trace

theorem twoBoundaryDensity_gauge (A : σ → Matrix b b ℂ) (S T : Matrix b b ℂ)
    (hST : S*T=1) (hTS : T*S=1) (n : ℕ) (L R : Matrix b b ℂ) :
    twoBoundaryDensity (gauge A S T) n (Sᴴ * L * S)
      (T * R * Tᴴ) = twoBoundaryDensity A n L R := by
  ext w v
  simp only [twoBoundaryDensity,wordProduct_gauge A S T hST hTS,Matrix.conjTranspose_mul]
  have hinv : Tᴴ*Sᴴ=1 := by rw [← Matrix.conjTranspose_mul,hST,Matrix.conjTranspose_one]
  have he : (Sᴴ * L * S) * (T * wordProduct A w * S) * (T * R * Tᴴ) *
      (Sᴴ * (wordProduct A v)ᴴ * Tᴴ) =
      Sᴴ * (L * wordProduct A w * R * (wordProduct A v)ᴴ) * Tᴴ := by
    simp only [Matrix.mul_assoc,cancel_inside S T _ hST,cancel_inside Tᴴ Sᴴ _ hinv]
  calc
    _ = (Sᴴ * (L * wordProduct A w * R * (wordProduct A v)ᴴ) * Tᴴ).trace := by
      simpa only [Matrix.mul_assoc] using congrArg Matrix.trace he
    _ = _ := by rw [Matrix.trace_mul_cycle,hinv,Matrix.one_mul]

#print axioms wordProduct_gauge
#print axioms boundaryMap_gauge
#print axioms groundSpace_gauge
#print axioms twoBoundaryDensity_gauge
end B22Continuation.MPSSimilarityGauge
