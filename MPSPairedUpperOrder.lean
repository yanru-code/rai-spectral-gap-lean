import MPSFiniteTauCoordinates

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPairedUpperOrder
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSActualEndpointMixing
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSWordNesting
variable {m n p q κ : Type*}
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype κ] [DecidableEq κ]

theorem tensor_relative_upper (A A0 : Matrix m m ℂ) (B B0 : Matrix p p ℂ)
    (c : ℝ) (hc : 0≤c) (hA : A.PosSemidef) (hB0 : B0.PosSemidef)
    (hAu : (c • A0-A).PosSemidef) (hBu : (c • B0-B).PosSemidef) :
    (c^2 • (A0 ⊗ₖ B0)-A ⊗ₖ B).PosSemidef := by
  have hp := (hAu.kronecker (hB0.smul hc)).add (hA.kronecker hBu)
  have he : (c • A0-A) ⊗ₖ (c • B0)+A ⊗ₖ (c • B0-B)=
      c^2 • (A0 ⊗ₖ B0)-A ⊗ₖ B := by
    ext ⟨i,j⟩ ⟨u,v⟩
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.kronecker_apply,Complex.real_smul]
    push_cast
    ring
  rwa [he] at hp

theorem paired_core_upper (F F0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (G G0 : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (c : ℝ) (hc : 0≤c)
    (hF : (choi F).PosSemidef) (hG0 : (choi G0).PosSemidef)
    (hFu : (c • choi F0-choi F).PosSemidef)
    (hGu : (c • choi G0-choi G).PosSemidef)
    (X : Matrix (κ×(m×p)) (κ×(m×p)) ℂ) (hX : X.PosSemidef) :
    (c^2 • amplify (tensorChannel F0 G0) X-amplify (tensorChannel F G) X).PosSemidef := by
  have hp := (tensor_relative_upper _ _ _ _ c hc hF hG0 hFu hGu).submatrix
    (pairIndex (m:=m) (n:=n) (p:=p) (q:=q))
  have hj : (choi (c^2 • tensorChannel F0 G0-tensorChannel F G)).PosSemidef := by
    rw [choi_sub,choi_real_smul,choi_tensorChannel,choi_tensorChannel]
    exact hp
  have ha := amplify_psd_of_choi _ hj X hX
  simpa only [amplify_sub,amplify_real_smul] using ha

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem endpoint_upper_choi (A : σ → Matrix b b ℂ) (first : Bool) (j : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (e : ℝ)
    (hu : ((1+e) • S-wordGram A j).PosSemidef) :
    ((1+e) • choi (limitMap (endpointB A first W) S)-choi (endpointMap A first j W)).PosSemidef := by
  have hp := hu.mul_mul_conjTranspose_same (endpointB A first W)
  simpa only [endpoint_choi,limitMap,choi_fromChoi,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul] using hp

theorem old_pair_core_upper (A : σ → Matrix b b ℂ) (jL jR : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (hS : S.PosSemidef) (e : ℝ) (he : 0≤1+e)
    (hL : ((1+e) • S-wordGram A jL).PosSemidef)
    (hR : ((1+e) • S-wordGram A jR).PosSemidef)
    (X : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) (hX : X.PosSemidef) :
    ((1+e)^2 • amplify (tensorChannel (limitMap (endpointB A false W) S)
      (limitMap (endpointB A true W) S)) X-
      amplify (tensorChannel (endpointMap A false jL W) (endpointMap A true jR W)) X).PosSemidef :=
  paired_core_upper _ _ _ _ (1+e) he (endpoint_choi_psd A false jL W)
    (endpoint_limit_psd A true W S hS)
    (endpoint_upper_choi A false jL W S e hL) (endpoint_upper_choi A true jR W S e hR) X hX

#print axioms tensor_relative_upper
#print axioms paired_core_upper
#print axioms endpoint_upper_choi
#print axioms old_pair_core_upper
end B22Continuation.MPSPairedUpperOrder
