import FiniteFaceCertificate
import NormalizedCompact

noncomputable section
open Matrix SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 300000
namespace B22Continuation.FiniteFaceBeta
open B22Continuation.QFaceIsometry B22Continuation.NormalizedSlater
open B22Continuation.FaceSlater B22Continuation.FaceDualReturn
open B22Continuation.FiniteFaceCertificate B22Continuation.NormalizedCompact
open B22Continuation.PSDTraceSupport
variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem face_primal_minimizer (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hne : Q ≠ 0)
    (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    {γ : ℝ} (hγ : 0 < γ) (hgap : (HermitianMatrix.toMatrix ι G - γ • Q).PosSemidef)
    (hFP : ∀ j, HermitianMatrix.toMatrix ι (F j) * (1-Q) = 0)
    (htr : ∀ j, (HermitianMatrix.toMatrix ι (F j)).trace = 0) :
    ∃ C ∈ faceFeasible Q G F, ∀ D ∈ faceFeasible Q G F, inner ℝ H C ≤ inner ℝ H D := by
  obtain ⟨r,U,hU,hUQ,_⟩ := relative_face_slater (ι := ι) (η := η)
    Q hQ hQQ hne G H F hγ hgap hFP htr
  letI : Nonempty (Fin r) := coordinates_nonempty U Q hUQ hne
  have hcg : (HermitianMatrix.toMatrix (Fin r) (compressH U G)).PosDef := by
    rw [toMatrix_compressH]
    exact compressed_normalizer_posDef U Q _ hU hUQ hγ hgap
  have hstrict := normalized_identity_strict (κ := Fin r) (η := η) (compressH U G)
    (fun j => compressH U (F j)) (identity_normalizer_positive _ hcg)
    (fun j => compressed_constraint_identity_zero U Q hUQ (F j) (hFP j) (htr j))
  have hgint : compressH U G ∈ interior (ProperCone.innerDual
      (HermitianMatrix.psdCone (Fin r) : Set (HermitianMatrix (Fin r))) : Set (HermitianMatrix (Fin r))) := by
    rw [HermitianMatrix.innerDual_psdCone]
    exact (HermitianMatrix.mem_interior_psdCone_iff_posDef (Fin r) _).mpr hcg
  obtain ⟨X,hX⟩ := normalized_primal_attainment (V := HermitianMatrix (Fin r))
    (W := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone (Fin r))
    (observations (coefficients (compressH U G) (fun j => compressH U (F j))))
    (compressH U H) (compressH U G) rhs hgint
    (fun x hx => ((constraint_equivalence _ _ x).mp hx).1) hstrict.feasible
  refine ⟨liftH U X,(lift_feasibility U Q hU hUQ G F X).mpr hX.1,?_⟩
  intro D hD
  have hrec := lift_compressH_on_face U Q hUQ D hD.2.1
  have hDcoord := (lift_feasibility U Q hU hUQ G F (compressH U D)).mp (by rwa [hrec])
  have hb := hX.2 (compressH U D) hDcoord
  simpa only [compressed_observable,hrec] using hb

def PositiveCertificate (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι) : Prop :=
  ∃ (p : ℝ), 0 < p ∧ ∃ a : η → ℝ,
    (HermitianMatrix.toMatrix ι (H - p • G + ∑ j, a j • F j)).PosSemidef

def ZeroObstruction (Q : Matrix ι ι ℂ) (G H : HermitianMatrix ι)
    (F : η → HermitianMatrix ι) : Prop :=
  ∃ C ∈ faceFeasible Q G F, HermitianMatrix.toMatrix ι H * HermitianMatrix.toMatrix ι C = 0

theorem alternatives_exclusive (Q : Matrix ι ι ℂ) (G H : HermitianMatrix ι)
    (F : η → HermitianMatrix ι) : ¬ (PositiveCertificate G H F ∧ ZeroObstruction Q G H F) := by
  rintro ⟨⟨p,hp,a,hs⟩,C,hC,hHC⟩
  have hz : inner ℝ H C = 0 := by
    rw [HermitianMatrix.inner_eq_re_trace_mul,hHC]
    simp
  have hd : inner ℝ (∑ j, a j • F j) C = 0 := by
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left (F j) C (a j),hC.2.2.2 j,mul_zero]
  have hpair : 0 ≤ inner ℝ (H - p • G + ∑ j, a j • F j) C := by
    rw [HermitianMatrix.inner_eq_re_trace_mul]
    exact (Complex.nonneg_iff.mp (hs.trace_mul_nonneg hC.1)).1
  rw [inner_add_left,inner_sub_left,real_inner_smul_left G C p,hC.2.2.1,
    hd,hz,mul_one] at hpair
  linarith

/-- The finite SDP beta alternative, including primal attainment.
The MPS/tensor data instantiation and infinite-volume main theorem are separate. -/
theorem finite_face_beta_dichotomy (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hne : Q ≠ 0)
    (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (hG : HermitianMatrix.toMatrix ι G = Q * HermitianMatrix.toMatrix ι G * Q)
    (hH : HermitianMatrix.toMatrix ι H = Q * HermitianMatrix.toMatrix ι H * Q)
    (hHpos : (HermitianMatrix.toMatrix ι H).PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) (hgap : (HermitianMatrix.toMatrix ι G - γ • Q).PosSemidef)
    (hFP : ∀ j, HermitianMatrix.toMatrix ι (F j) * (1-Q) = 0)
    (htr : ∀ j, (HermitianMatrix.toMatrix ι (F j)).trace = 0) :
    (PositiveCertificate G H F ∨ ZeroObstruction Q G H F) ∧
      ¬ (PositiveCertificate G H F ∧ ZeroObstruction Q G H F) := by
  refine ⟨?_,alternatives_exclusive Q G H F⟩
  obtain ⟨p,a,hglb,hcert⟩ := finite_face_certificate (ι := ι) (η := η)
    Q hQ hQQ hne G H F hG hH hγ hgap hFP htr
  by_cases hp : 0 < p
  · exact Or.inl ⟨p,hp,a,hcert⟩
  · obtain ⟨C,hC,hmin⟩ := face_primal_minimizer (ι := ι) (η := η)
      Q hQ hQQ hne G H F hγ hgap hFP htr
    have hlow : p ≤ inner ℝ H C := hglb.1 ⟨C,hC,rfl⟩
    have hupp : inner ℝ H C ≤ p := hglb.2 (by
      rintro z ⟨D,hD,rfl⟩
      exact hmin D hD)
    have hval : inner ℝ H C = p := le_antisymm hupp hlow
    have hnonneg : 0 ≤ inner ℝ H C := by
      rw [HermitianMatrix.inner_eq_re_trace_mul]
      exact (Complex.nonneg_iff.mp (hHpos.trace_mul_nonneg hC.1)).1
    have hpzero : p = 0 := le_antisymm (le_of_not_gt hp) (hval ▸ hnonneg)
    have hinner : inner ℝ C H = 0 := by rw [real_inner_comm H C,hval,hpzero]
    have htrace : (HermitianMatrix.toMatrix ι C * HermitianMatrix.toMatrix ι H).trace = 0 := by
      rw [HermitianMatrix.trace_mul_eq_ofReal_inner,hinner]
      rfl
    exact Or.inr ⟨C,hC,(trace_pairing_zero_products hC.1 hHpos htrace).1⟩

#print axioms face_primal_minimizer
#print axioms alternatives_exclusive
#print axioms finite_face_beta_dichotomy
end B22Continuation.FiniteFaceBeta
