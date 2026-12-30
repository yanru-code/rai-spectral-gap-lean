import MPSRetainedPenaltyScalar

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 12000
namespace B22Continuation.MPSPositiveEnergyComponent
open B22Continuation.PSDTraceSupport
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rootColumn (C : Matrix ι ι ℂ) (j : ι) : Matrix ι Unit ℂ := fun i _ => CFC.sqrt C i j

theorem root_column_decomposition (C : Matrix ι ι ℂ) (hC : C.PosSemidef) :
    C=∑ j,rootColumn C j*(rootColumn C j)ᴴ := by
  have hs : (CFC.sqrt C)ᴴ=CFC.sqrt C :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
  calc
    C = CFC.sqrt C*(CFC.sqrt C)ᴴ := by rw [hs,CFC.sqrt_mul_sqrt_self C hC.nonneg]
    _ = _ := by ext p q;simp [rootColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply]

#print axioms root_column_decomposition

theorem root_column_on_face (C Q : Matrix ι ι ℂ) (hC : C.PosSemidef)
    (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) (hface : C=Q*C*Q) (j : ι) :
    Q*rootColumn C j=rootColumn C j := by
  have hQC : Q*C=C := (face_left_right hQQ hface).1
  have hs : (CFC.sqrt C)ᴴ=CFC.sqrt C :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
  have hz : ((1-Q)*CFC.sqrt C)*((1-Q)*CFC.sqrt C)ᴴ=0 := by
    rw [Matrix.conjTranspose_mul,hs,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQ.eq]
    calc
      _ = ((1-Q)*(CFC.sqrt C*CFC.sqrt C))*(1-Q) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [CFC.sqrt_mul_sqrt_self C hC.nonneg,Matrix.sub_mul,Matrix.one_mul,hQC,sub_self,Matrix.zero_mul]
  have hz' := Matrix.self_mul_conjTranspose_eq_zero.mp hz
  have hQS : Q*CFC.sqrt C=CFC.sqrt C := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hz'
    exact (sub_eq_zero.mp hz').symm
  ext i u
  have he := congrArg (fun X : Matrix ι ι ℂ => X i j) hQS
  simpa only [rootColumn,Matrix.mul_apply] using he

#print axioms root_column_on_face

theorem finite_positive_component {α : Type*} [Fintype α] (E A : α → ℝ) (R : ℝ)
    (hE : ∀ j,0≤E j) (hA : ∀ j,0≤A j) (hpos : 0<∑ j,E j)
    (hbudget : (∑ j,A j)≤R*(∑ j,E j)) :
    ∃ j,0<E j ∧ A j≤R*E j := by
  have hsome : ∃ j,0<E j := by
    by_contra h
    push_neg at h
    have hz : (∑ j,E j)≤0 := Finset.sum_nonpos (fun j _ => h j)
    linarith
  by_contra h
  push_neg at h
  have hall (j : α) : R*E j≤A j := by
    by_cases hp : 0<E j
    · exact (h j hp).le
    · have hz : E j=0 := by linarith [hE j]
      simpa only [hz,mul_zero] using hA j
  obtain ⟨j,hj⟩ := hsome
  have hs := Finset.sum_lt_sum (fun k (_ : k ∈ Finset.univ) => hall k)
    ⟨j,Finset.mem_univ j,h j hj⟩
  rw [← Finset.mul_sum] at hs
  linarith

#print axioms finite_positive_component

/-- Exact positive-energy selection, allowing arbitrary zero modes and no
trace normalization. Zero-energy components can only increase the numerator. -/
theorem psd_positive_component (C H W Q : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (hH : H.PosSemidef) (hW : W.PosSemidef)
    (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) (hface : C=Q*C*Q)
    (p R : ℝ) (hp : 0≤p) (hE : 0<(C*H).trace.re)
    (hbudget : (C*(H*H+p • W)).trace.re≤R*(C*H).trace.re) :
    ∃ U : Matrix ι Unit ℂ,Q*U=U ∧ 0<(U*Uᴴ*H).trace.re ∧
      (U*Uᴴ*(H*H)).trace.re+p*(U*Uᴴ*W).trace.re≤R*(U*Uᴴ*H).trace.re := by
  let E := fun j => (rootColumn C j*(rootColumn C j)ᴴ*H).trace.re
  let A := fun j => (rootColumn C j*(rootColumn C j)ᴴ*(H*H+p • W)).trace.re
  have hsum (B : Matrix ι ι ℂ) :
      (∑ j,(rootColumn C j*(rootColumn C j)ᴴ*B).trace.re)=(C*B).trace.re := by
    conv_rhs => rw [root_column_decomposition C hC]
    rw [Matrix.sum_mul,Matrix.trace_sum]
    exact (map_sum Complex.reCLM (fun j => (rootColumn C j*(rootColumn C j)ᴴ*B).trace) Finset.univ).symm
  have hHH : (H*H).PosSemidef := by
    simpa only [hH.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have htot := hHH.add (hW.smul hp)
  have he (j : ι) : 0≤E j := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose _) hH
  have ha (j : ι) : 0≤A j := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose _) htot
  have hpos : 0<∑ j,E j := by simpa only [E,hsum] using hE
  have hbud : (∑ j,A j)≤R*(∑ j,E j) := by simpa only [A,E,hsum] using hbudget
  obtain ⟨j,hj,hAj⟩ := finite_positive_component E A R he ha hpos hbud
  refine ⟨rootColumn C j,root_column_on_face C Q hC hQ hQQ hface j,hj,?_⟩
  simpa only [A,E,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using hAj

#print axioms psd_positive_component
end B22Continuation.MPSPositiveEnergyComponent
