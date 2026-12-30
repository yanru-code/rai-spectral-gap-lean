import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
Finite complex, possibly noncommuting, matrix lemmas used by the beta/face argument.
`PosSemidef`, `trace`, `mulVecLin`, and `IsHermitian` are mathlib definitions.
No SDP strong-duality theorem is assumed or asserted here.
-/

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

namespace B22Continuation.PSDTraceSupport

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The trace pairing of two PSD matrices is nonnegative, without assuming they commute. -/
theorem trace_pairing_re_nonneg
    {C H : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef) :
    0 ≤ (C * H).trace.re := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  have hp := hH.mul_mul_conjTranspose_same X
  have heq : ((Xᴴ * X) * H).trace = (X * H * Xᴴ).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Xᴴ (X * H)
  rw [heq]
  exact (RCLike.nonneg_iff.mp hp.trace_nonneg).1

/-- For PSD C,H, zero trace pairing forces both products to vanish. -/
theorem trace_pairing_zero_products
    {C H : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef)
    (hz : (C * H).trace = 0) : H * C = 0 ∧ C * H = 0 := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  have ht : ((Y * Xᴴ)ᴴ * (Y * Xᴴ)).trace = 0 := by
    calc
      ((Y * Xᴴ)ᴴ * (Y * Xᴴ)).trace = (X * (Yᴴ * Y) * Xᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = ((Xᴴ * X) * (Yᴴ * Y)).trace := by
        simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_comm Xᴴ (X * (Yᴴ * Y))).symm
      _ = 0 := hz
  have hyx : Y * Xᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht
  have hxy : X * Yᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hyx
  constructor
  · calc
      (Yᴴ * Y) * (Xᴴ * X) = Yᴴ * (Y * Xᴴ) * X := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hyx]; simp
  · calc
      (Xᴴ * X) * (Yᴴ * Y) = Xᴴ * (X * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hxy]; simp

theorem trace_pairing_zero_iff_mul_zero
    {C H : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef) :
    (C * H).trace = 0 ↔ H * C = 0 := by
  constructor
  · exact fun hz => (trace_pairing_zero_products hC hH hz).1
  · intro hz
    rw [Matrix.trace_mul_comm, hz, Matrix.trace_zero]

/-- This is the actual range/kernel statement, using mathlib linear maps. -/
theorem zero_pairing_range_le_ker
    {C H : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef)
    (hz : (C * H).trace = 0) :
    LinearMap.range C.mulVecLin ≤ LinearMap.ker H.mulVecLin := by
  intro v hv
  obtain ⟨w, rfl⟩ := hv
  change H *ᵥ (C *ᵥ w) = 0
  rw [Matrix.mulVec_mulVec, (trace_pairing_zero_products hC hH hz).1,
    Matrix.zero_mulVec]

theorem zero_pairings_range_le_joint_kernel
    {C H K : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hH : H.PosSemidef) (hK : K.PosSemidef)
    (hCH : (C * H).trace = 0) (hCK : (C * K).trace = 0) :
    LinearMap.range C.mulVecLin ≤
      LinearMap.ker H.mulVecLin ⊓ LinearMap.ker K.mulVecLin := by
  exact le_inf (zero_pairing_range_le_ker hC hH hCH)
    (zero_pairing_range_le_ker hC hK hCK)

/-- A Hermitian idempotent is PSD; positivity is not postulated as an extra face axiom. -/
theorem hermitian_idempotent_psd
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    Q.PosSemidef := by
  simpa only [hQ.eq, hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q

theorem face_compression_psd
    {C Q : Matrix ι ι ℂ} (hC : C.PosSemidef) (hQ : Q.IsHermitian) :
    (Q * C * Q).PosSemidef := by
  simpa only [hQ.eq] using hC.conjTranspose_mul_mul_same Q

theorem face_left_right
    {C Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) (hface : C = Q * C * Q) :
    Q * C = C ∧ C * Q = C := by
  constructor
  · calc
      Q * C = Q * (Q * C * Q) := congrArg (fun T => Q * T) hface
      _ = Q * C * Q := by simp only [← Matrix.mul_assoc, hQQ]
      _ = C := hface.symm
  · calc
      C * Q = (Q * C * Q) * Q := congrArg (fun T => T * Q) hface
      _ = Q * C * Q := by simp only [Matrix.mul_assoc, hQQ]
      _ = C := hface.symm

/-- Compression preserves exactly the pairings of observables on the same face. -/
theorem face_trace_pairing_preserved
    (C Q A : Matrix ι ι ℂ) (hA : A = Q * A * Q) :
    ((Q * C * Q) * A).trace = (C * A).trace := by
  calc
    ((Q * C * Q) * A).trace = (Q * (C * (Q * A))).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((C * (Q * A)) * Q).trace := Matrix.trace_mul_comm _ _
    _ = (C * (Q * A * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = (C * A).trace := by rw [← hA]

theorem face_range_le_projection_range
    {C Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) (hface : C = Q * C * Q) :
    LinearMap.range C.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
  intro v hv
  obtain ⟨w, rfl⟩ := hv
  refine ⟨C *ᵥ w, ?_⟩
  change Q *ᵥ (C *ᵥ w) = C *ᵥ w
  rw [Matrix.mulVec_mulVec, (face_left_right hQQ hface).1]

theorem zero_pairing_range_in_face_and_kernel
    {C H Q : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef)
    (hQQ : Q * Q = Q) (hface : C = Q * C * Q)
    (hz : (C * H).trace = 0) :
    LinearMap.range C.mulVecLin ≤
      LinearMap.range Q.mulVecLin ⊓ LinearMap.ker H.mulVecLin := by
  exact le_inf (face_range_le_projection_range hQQ hface)
    (zero_pairing_range_le_ker hC hH hz)

/-- The real denominator is an explicit positive hypothesis; no zero division is hidden. -/
noncomputable def normalizedFacePoint (Q : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ := t⁻¹ • Q

theorem normalized_face_point_psd
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    {t : ℝ} (ht : 0 < t) : (normalizedFacePoint Q t).PosSemidef := by
  exact (hermitian_idempotent_psd hQ hQQ).smul (inv_nonneg.mpr ht.le)

theorem normalized_face_point_on_face
    {Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) (t : ℝ) :
    normalizedFacePoint Q t = Q * normalizedFacePoint Q t * Q := by
  simp only [normalizedFacePoint, Matrix.mul_smul, Matrix.smul_mul, hQQ]

theorem normalized_face_point_energy
    (Q H : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t)
    (hdenom : (Q * H).trace.re = t) :
    ((normalizedFacePoint Q t) * H).trace.re = 1 := by
  simp only [normalizedFacePoint, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]
  rw [hdenom]
  exact inv_mul_cancel₀ ht.ne'

theorem normalized_face_point_complex_energy
    (Q H : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t)
    (hdenom : (Q * H).trace = (t : ℂ)) :
    ((normalizedFacePoint Q t) * H).trace = 1 := by
  simp only [normalizedFacePoint, Matrix.smul_mul, Matrix.trace_smul, hdenom]
  change (t⁻¹ : ℝ) • (t : ℂ) = 1
  simpa only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_one] using
    congrArg (fun r : ℝ => (r : ℂ)) (inv_mul_cancel₀ ht.ne')

/-- Positivity is relative to range Q, not falsely asserted in the ambient physical space. -/
theorem normalized_face_point_strict_on_range
    {Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) {t : ℝ} (ht : 0 < t)
    {x : ι → ℂ} (hxQ : x ∈ LinearMap.range Q.mulVecLin) (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (normalizedFacePoint Q t) *ᵥ x).re := by
  have hQx : Q *ᵥ x = x := by
    obtain ⟨v, rfl⟩ := hxQ
    change Q *ᵥ (Q *ᵥ v) = Q *ᵥ v
    rw [Matrix.mulVec_mulVec, hQQ]
  have hpos : 0 < (star x ⬝ᵥ x).re :=
    (RCLike.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)).1
  simp only [normalizedFacePoint, Matrix.smul_mulVec, hQx, dotProduct_smul,
    Complex.smul_re]
  exact mul_pos (inv_pos.mpr ht) hpos

/-- The ordinary, unnormalized finite partial trace over the right factor.
The bipartite basis order is `(i,k)`; no tensor permutations or normalization are implicit. -/
def partialTraceRight (T : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑ k : κ, T (i,k) (j,k)

theorem partial_trace_right_psd
    {T : Matrix (ι × κ) (ι × κ) ℂ} (hT : T.PosSemidef) :
    (partialTraceRight T).PosSemidef := by
  have hs : (∑ k : κ, T.submatrix (fun i : ι => (i,k))
      (fun i : ι => (i,k))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun k _ => hT.submatrix (fun i => (i,k)))
  convert hs using 1
  ext i j
  simp [partialTraceRight]

theorem partial_trace_right_trace (T : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight T).trace = T.trace := by
  simp [partialTraceRight, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

/-- Exact adjointness for the physical observable embedding A tensor I. -/
theorem partial_trace_right_pairing
    (T : Matrix (ι × κ) (ι × κ) ℂ) (A : Matrix ι ι ℂ) :
    ((partialTraceRight T) * A).trace =
      (T * (A ⊗ₖ (1 : Matrix κ κ ℂ))).trace := by
  simp [partialTraceRight, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem complement_idempotent
    {P : Matrix ι ι ℂ} (hPP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    hPP, sub_self, sub_zero]

theorem complement_projection_range_eq_kernel
    {P : Matrix ι ι ℂ} (hPP : P * P = P) :
    LinearMap.range ((1 - P).mulVecLin) = LinearMap.ker P.mulVecLin := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, rfl⟩ := hv
    change P *ᵥ ((1 - P) *ᵥ w) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      Matrix.zero_mulVec]
  · intro v hv
    refine ⟨v, ?_⟩
    change (1 - P) *ᵥ v = v
    change P *ᵥ v = 0 at hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]

/-- The beta zero-witness support conclusion on an explicitly given complementary face. -/
theorem zero_pairing_complementary_face_support
    {C H P : Matrix ι ι ℂ} (hC : C.PosSemidef) (hH : H.PosSemidef)
    (hPP : P * P = P) (hface : C = (1 - P) * C * (1 - P))
    (hz : (C * H).trace = 0) :
    LinearMap.range C.mulVecLin ≤
      LinearMap.ker P.mulVecLin ⊓ LinearMap.ker H.mulVecLin := by
  rw [← complement_projection_range_eq_kernel hPP]
  exact zero_pairing_range_in_face_and_kernel hC hH (complement_idempotent hPP) hface hz

end B22Continuation.PSDTraceSupport

#print axioms B22Continuation.PSDTraceSupport.trace_pairing_re_nonneg
#print axioms B22Continuation.PSDTraceSupport.trace_pairing_zero_products
#print axioms B22Continuation.PSDTraceSupport.trace_pairing_zero_iff_mul_zero
#print axioms B22Continuation.PSDTraceSupport.zero_pairing_range_le_ker
#print axioms B22Continuation.PSDTraceSupport.zero_pairings_range_le_joint_kernel
#print axioms B22Continuation.PSDTraceSupport.hermitian_idempotent_psd
#print axioms B22Continuation.PSDTraceSupport.face_compression_psd
#print axioms B22Continuation.PSDTraceSupport.face_left_right
#print axioms B22Continuation.PSDTraceSupport.face_trace_pairing_preserved
#print axioms B22Continuation.PSDTraceSupport.face_range_le_projection_range
#print axioms B22Continuation.PSDTraceSupport.zero_pairing_range_in_face_and_kernel
#print axioms B22Continuation.PSDTraceSupport.normalized_face_point_psd
#print axioms B22Continuation.PSDTraceSupport.normalized_face_point_on_face
#print axioms B22Continuation.PSDTraceSupport.normalized_face_point_energy
#print axioms B22Continuation.PSDTraceSupport.normalized_face_point_complex_energy
#print axioms B22Continuation.PSDTraceSupport.normalized_face_point_strict_on_range
#print axioms B22Continuation.PSDTraceSupport.partial_trace_right_psd
#print axioms B22Continuation.PSDTraceSupport.partial_trace_right_trace
#print axioms B22Continuation.PSDTraceSupport.partial_trace_right_pairing
#print axioms B22Continuation.PSDTraceSupport.complement_idempotent
#print axioms B22Continuation.PSDTraceSupport.complement_projection_range_eq_kernel
#print axioms B22Continuation.PSDTraceSupport.zero_pairing_complementary_face_support
