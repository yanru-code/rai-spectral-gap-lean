import MPSKroneckerPositivity
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteChoiAmplification
variable {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]

/-- Input-first, UNNORMALIZED Choi convention, exactly as in the manuscript. -/
def choi (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (m×n) (m×n) ℂ :=
  fun ia jb => phi (Matrix.single ia.1 jb.1 1) ia.2 jb.2

/-- Literal id_core ⊗ phi with the physical order (core, endpoint). -/
def amplify (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k×m) (k×m) ℂ) : Matrix (k×n) (k×n) ℂ :=
  fun ka lb => phi (X.submatrix (fun i => (ka.1,i)) (fun j => (lb.1,j))) ka.2 lb.2

theorem evaluation_sum (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    phi X=∑ i, ∑ j, X i j • phi (Matrix.single i j 1) := by
  have hx : X=∑ i, ∑ j, X i j • Matrix.single i j 1 := by
    ext a b
    simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.single,Matrix.of_apply,ite_and]
  conv_lhs => rw [hx]
  simp only [map_sum,map_smul]

/-- This rectangular contraction ties the input and Choi input indices.
Its size depends on the core; its positivity theorem has NO dimension factor. -/
def link : Matrix (k×n) ((k×m)×(m×n)) ℂ := fun ka p =>
  if ka.1=p.1.1 ∧ p.1.2=p.2.1 ∧ ka.2=p.2.2 then 1 else 0

theorem link_contraction (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k×m) (k×m) ℂ) :
    amplify phi X=link*(X ⊗ₖ choi phi)*(link (k:=k) (m:=m) (n:=n))ᴴ := by
  ext ⟨a,u⟩ ⟨b,v⟩
  have he := congrArg (fun Y : Matrix n n ℂ => Y u v)
    (evaluation_sum phi (X.submatrix (fun i => (a,i)) (fun j => (b,j))))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply] at he
  rw [amplify,he]
  simp [apply_ite,ite_and,link,choi,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.submatrix_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

/-- Finite Choi positivity gives positivity after EVERY finite core amplification. -/
theorem amplify_psd_of_choi (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hphi : (choi phi).PosSemidef) (X : Matrix (k×m) (k×m) ℂ) (hX : X.PosSemidef) :
    (amplify phi X).PosSemidef := by
  rw [link_contraction]
  exact (hX.kronecker hphi).mul_mul_conjTranspose_same link

theorem choi_sub (phi psi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (psi-phi)=choi psi-choi phi := rfl

theorem choi_real_smul (c : ℝ) (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choi (c • phi)=c • choi phi := by ext i j; rfl

theorem amplify_sub (phi psi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k×m) (k×m) ℂ) : amplify (psi-phi) X=amplify psi X-amplify phi X := rfl

theorem amplify_real_smul (c : ℝ) (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k×m) (k×m) ℂ) : amplify (c • phi) X=c • amplify phi X := by ext i j; rfl

/-- CP order, not ordinary positivity; k is an arbitrary finite type. -/
theorem amplified_relative_order (phi psi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (c : ℝ) (hc : (choi psi-c • choi phi).PosSemidef)
    (X : Matrix (k×m) (k×m) ℂ) (hX : X.PosSemidef) :
    (amplify psi X-c • amplify phi X).PosSemidef := by
  have hh : (choi (psi-c • phi)).PosSemidef := by rwa [choi_sub,choi_real_smul]
  simpa only [amplify_sub,amplify_real_smul] using amplify_psd_of_choi (psi-c • phi) hh X hX

#print axioms evaluation_sum
#print axioms link_contraction
#print axioms amplify_psd_of_choi
#print axioms amplified_relative_order
end B22Continuation.MPSFiniteChoiAmplification
