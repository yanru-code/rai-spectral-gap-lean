import MPSCPPowerTrace

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSRelativeGramResidual
open B22Continuation.MPSCPPowerTrace
variable {i : Type*} [Fintype i] [DecidableEq i]

/-- Relative order from a positive residual with a fixed-dimensional trace budget. -/
theorem relative_bounds_from_residual (S Q : Matrix i i ℂ)
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lambda D a : ℝ)
    (hl : 0<lambda) (hD : 0≤D) (ha : 0≤a)
    (hSl : (S-lambda • (1 : Matrix i i ℂ)).PosSemidef)
    (ht : Q.trace.re=D*a) :
    (((1-a) • S+Q)-(1-(1+D/lambda)*a) • S).PosSemidef ∧
    ((1+(1+D/lambda)*a) • S-((1-a) • S+Q)).PosSemidef := by
  let c : ℝ := D/lambda
  have hc : 0≤c := div_nonneg hD hl.le
  have hcal : c*a*lambda=D*a := by dsimp [c]; field_simp
  have hq : ((c*a) • S-Q).PosSemidef := by
    have hu := psd_trace_upper Q hQ
    rw [ht] at hu
    have hp := (hSl.smul (mul_nonneg hc ha)).add hu
    have he : (c*a) • (S-lambda • (1 : Matrix i i ℂ))+((D*a) • 1-Q)=
        (c*a) • S-Q := by
      rw [smul_sub,smul_smul,hcal]
      abel
    rwa [he] at hp
  constructor
  · have hp := hQ.add (hS.smul (mul_nonneg hc ha))
    have he : ((1-a) • S+Q)-(1-(1+c)*a) • S=Q+(c*a) • S := by
      have hscalar : 1-a=(1-(1+c)*a)+c*a := by ring
      rw [hscalar,add_smul]
      abel
    change (((1-a) • S+Q)-(1-(1+c)*a) • S).PosSemidef
    rw [he]
    exact hp
  · have hp := hq.add (hS.smul (mul_nonneg (by norm_num : (0:ℝ)≤2) ha))
    have he : (1+(1+c)*a) • S-((1-a) • S+Q)=((c*a) • S-Q)+(2*a) • S := by
      have hscalar : 1+(1+c)*a=(1-a)+c*a+2*a := by ring
      rw [hscalar,add_smul,add_smul]
      abel
    change ((1+(1+c)*a) • S-((1-a) • S+Q)).PosSemidef
    rw [he]
    exact hp

#print axioms relative_bounds_from_residual
end B22Continuation.MPSRelativeGramResidual
