import MPSWordEndpointChoi

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSWordEndpointChoi
variable {m n q k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype k] [DecidableEq k]

def fromChoi (J : Matrix (m×n) (m×n) ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := fun a b => ∑ i, ∑ j, X i j*J (i,a) (j,b)
  map_add' X Y := by
    ext a b
    change (∑ i, ∑ j, (X i j+Y i j)*J (i,a) (j,b))=
      (∑ i, ∑ j, X i j*J (i,a) (j,b))+(∑ i, ∑ j, Y i j*J (i,a) (j,b))
    simp only [add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    change (∑ i, ∑ j, (c*X i j)*J (i,a) (j,b))=c*(∑ i, ∑ j, X i j*J (i,a) (j,b))
    simp only [mul_assoc,Finset.mul_sum]

theorem choi_fromChoi (J : Matrix (m×n) (m×n) ℂ) : choi (fromChoi J)=J := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change (∑ u, ∑ v, Matrix.single i j 1 u v*J (u,a) (v,b))=J (i,a) (j,b)
  simp [Matrix.single,Matrix.of_apply,apply_ite,ite_and]

def limitMap (B : Matrix (m×n) q ℂ) (S : Matrix q q ℂ) := fromChoi (B*S*Bᴴ)

/-- Common congruence preserves the relative order even when endpoint Choi
matrices are singular. Every finite core is covered without a core-size factor. -/
theorem common_gram_bounds (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (B : Matrix (m×n) q ℂ) (T S : Matrix q q ℂ)
    (hphi : choi phi=B*T*Bᴴ) (eta : ℝ)
    (hl : (T-(1-eta) • S).PosSemidef) (hu : ((1+eta) • S-T).PosSemidef)
    (X : Matrix (k×m) (k×m) ℂ) (hX : X.PosSemidef) :
    (amplify phi X-(1-eta) • amplify (limitMap B S) X).PosSemidef ∧
    ((1+eta) • amplify (limitMap B S) X-amplify phi X).PosSemidef := by
  have hlo : (choi phi-(1-eta) • choi (limitMap B S)).PosSemidef := by
    have hh := hl.mul_mul_conjTranspose_same B
    simpa only [limitMap,choi_fromChoi,hphi,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using hh
  have hup : (choi ((1+eta) • limitMap B S)-choi phi).PosSemidef := by
    have hh := hu.mul_mul_conjTranspose_same B
    simpa only [choi_real_smul,limitMap,choi_fromChoi,hphi,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using hh
  refine ⟨amplified_relative_order _ _ _ hlo X hX,?_⟩
  have hh := amplify_psd_of_choi (((1+eta) • limitMap B S)-phi) (by rwa [choi_sub]) X hX
  simpa only [amplify_sub,amplify_real_smul] using hh

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def whiteB (B : Matrix (σ×(b×b)) (b×b) ℂ) (W : Matrix (b×b) (b×b) ℂ) :=
  ((1 : Matrix σ σ ℂ) ⊗ₖ Wᴴ)*B

theorem whitened_left_congruence (A : σ → Matrix b b ℂ) (j : ℕ) (W : Matrix (b×b) (b×b) ℂ) :
    choi (postCongruence (krausMap (leftKraus A j)) W)=whiteB (leftB A) W*wordGram A j*(whiteB (leftB A) W)ᴴ := by
  rw [choi_postCongruence,left_choi_congruence]
  simp only [whiteB,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem whitened_right_congruence (A : σ → Matrix b b ℂ) (j : ℕ) (W : Matrix (b×b) (b×b) ℂ) :
    choi (postCongruence (krausMap (rightKraus A j)) W)=whiteB (rightB A) W*wordGram A j*(whiteB (rightB A) W)ᴴ := by
  rw [choi_postCongruence,right_choi_congruence]
  simp only [whiteB,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem whitened_left_core_bounds (A : σ → Matrix b b ℂ) (j : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (eta : ℝ)
    (hl : (wordGram A j-(1-eta) • S).PosSemidef)
    (hu : ((1+eta) • S-wordGram A j).PosSemidef)
    (X : Matrix (k×σ) (k×σ) ℂ) (hX : X.PosSemidef) :
    (amplify (postCongruence (krausMap (leftKraus A j)) W) X-
      (1-eta) • amplify (limitMap (whiteB (leftB A) W) S) X).PosSemidef ∧
    ((1+eta) • amplify (limitMap (whiteB (leftB A) W) S) X-
      amplify (postCongruence (krausMap (leftKraus A j)) W) X).PosSemidef :=
  common_gram_bounds _ _ _ _ (whitened_left_congruence A j W) eta hl hu X hX

#print axioms choi_fromChoi
#print axioms common_gram_bounds
#print axioms whitened_left_congruence
#print axioms whitened_right_congruence
#print axioms whitened_left_core_bounds
end B22Continuation.MPSRelativeChoiOrder
