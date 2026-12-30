import QFaceCoordinates
import QFaceIsometry
import QFaceBoundaryBounds
import NormalizedSlater

noncomputable section
open Matrix SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000
namespace B22Continuation.FaceSlater
open B22Continuation.QFaceAlgebra B22Continuation.QFaceIsometry
open B22Continuation.NormalizedSlater B22Continuation.QFaceBoundaryBounds
variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

theorem compressed_projection (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) : compress U Q = 1 := by
  have h : lift U (1 : Matrix κ κ ℂ) = Q := by simp [lift,hQ]
  rw [← h,compress_lift U hU]

theorem compressed_normalizer_posDef (U : Matrix ι κ ℂ) (Q G : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) {γ : ℝ} (hγ : 0 < γ)
    (hgap : (G - γ • Q).PosSemidef) : (compress U G).PosDef := by
  have hc := compress_psd U hgap
  have heq : compress U (G - γ • Q) = compress U G - γ • compress U Q := by
    simp [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq,compressed_projection U Q hU hQ] at hc
  have hb : (γ • (1 : Matrix κ κ ℂ)).PosDef := Matrix.PosDef.one.smul hγ
  have hs := hb.add_posSemidef hc
  convert hs using 1 <;> module

theorem coordinates_nonempty (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hQ : U * Uᴴ = Q) (hne : Q ≠ 0) : Nonempty κ := by
  by_contra h
  letI : IsEmpty κ := not_nonempty_iff.mp h
  have hU : U = 0 := by ext i j; exact isEmptyElim j
  apply hne
  rw [← hQ,hU,Matrix.zero_mul]

theorem identity_normalizer_positive (g : HermitianMatrix κ) [Nonempty κ]
    (hg : (HermitianMatrix.toMatrix κ g).PosDef) :
    0 < inner ℝ g (identityPoint (κ := κ)) := by
  rw [HermitianMatrix.inner_eq_re_trace_mul]
  change 0 < (HermitianMatrix.toMatrix κ g * (1 : Matrix κ κ ℂ)).trace.re
  rw [Matrix.mul_one]
  exact (Complex.pos_iff.mp hg.trace_pos).1

theorem compressed_constraint_identity_zero (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hQ : U * Uᴴ = Q) (F : HermitianMatrix ι)
    (hFP : HermitianMatrix.toMatrix ι F * (1-Q) = 0)
    (htr : (HermitianMatrix.toMatrix ι F).trace = 0) :
    inner ℝ (compressH U F) (identityPoint (κ := κ)) = 0 := by
  calc
    _ = inner ℝ (identityPoint (κ := κ)) (compressH U F) := real_inner_comm _ _
    _ = inner ℝ (liftH U (identityPoint (κ := κ))) F := (observable_coordinates U _ F).symm
    _ = (Q * HermitianMatrix.toMatrix ι F).trace.re := by
      rw [HermitianMatrix.inner_eq_re_trace_mul,toMatrix_liftH]
      simp [identityPoint,lift,hQ]
    _ = 0 := by rw [supported_constraint_trace_zero hFP htr]; rfl

theorem lift_compressH_on_face (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hQ : U * Uᴴ = Q) (A : HermitianMatrix ι)
    (hA : HermitianMatrix.toMatrix ι A = Q * HermitianMatrix.toMatrix ι A * Q) :
    liftH U (compressH U A) = A := by
  apply hermitian_ext
  simp only [toMatrix_liftH,toMatrix_compressH]
  exact lift_compress U Q hQ _ hA

/-- Actual relative-face SDP inputs: projection nonzero, canonical gap, and
ground-annihilating trace-zero constraints. Strict feasibility and finite value
are conclusions, not hypotheses. Physical tensor/MPS input verification is separate. -/
theorem relative_face_slater (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hne : Q ≠ 0)
    (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    {γ : ℝ} (hγ : 0 < γ) (hgap : (HermitianMatrix.toMatrix ι G - γ • Q).PosSemidef)
    (hFP : ∀ j, HermitianMatrix.toMatrix ι (F j) * (1-Q) = 0)
    (htr : ∀ j, (HermitianMatrix.toMatrix ι (F j)).trace = 0) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = Q ∧
      CertifiedStrongDuality (V := HermitianMatrix (Fin r))
        (W := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone (Fin r))
        (observations (coefficients (compressH U G) (fun j => compressH U (F j)))) (compressH U H) rhs := by
  obtain ⟨r,U,hU,hUQ⟩ := B22Continuation.QFaceCoordinates.exists_orthonormal_coordinates Q hQ hQQ
  letI : Nonempty (Fin r) := coordinates_nonempty U Q hUQ hne
  have hcg : (HermitianMatrix.toMatrix (Fin r) (compressH U G)).PosDef := by
    rw [toMatrix_compressH]
    exact compressed_normalizer_posDef U Q _ hU hUQ hγ hgap
  have hd := normalized_slater (κ := Fin r) (η := η) (compressH U G) (compressH U H)
    (fun j => compressH U (F j)) hcg (identity_normalizer_positive _ hcg)
    (fun j => compressed_constraint_identity_zero U Q hUQ (F j) (hFP j) (htr j))
  exact ⟨r,U,hU,hUQ,hd⟩

#print axioms compressed_normalizer_posDef
#print axioms coordinates_nonempty
#print axioms identity_normalizer_positive
#print axioms compressed_constraint_identity_zero
#print axioms lift_compressH_on_face
#print axioms relative_face_slater
end B22Continuation.FaceSlater
