import QICLean.Analysis.Optimization.ConicProgram

noncomputable section
open scoped RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
namespace B22Continuation.NormalizedSlater

section OrderUnit
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Interior positivity bounds every objective after a positive normalizer shift. -/
theorem exists_positive_shift (K : ProperCone ℝ V) {g : V}
    (hg : g ∈ interior (K : Set V)) (c : V) :
    ∃ r : ℝ, 0 < r ∧ c + r • g ∈ K := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg)
  let a := ε / (2 * (‖c‖ + 1))
  have hden : 0 < 2 * (‖c‖ + 1) := by positivity
  have ha : 0 < a := div_pos hε hden
  have hdist : dist (g + a • c) g < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg c]
  have hk : g + a • c ∈ K := hball (Metric.mem_ball.mpr hdist)
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  have hs := K.smul_mem hk (inv_nonneg.mpr ha.le)
  have heq : a⁻¹ • (g + a • c) = c + a⁻¹ • g := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, add_comm]
  rwa [heq] at hs
end OrderUnit

section FiniteValue
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Finiteness follows from the positive normalizer; it is not assumed. -/
theorem finite_value_from_normalizer (K : ProperCone ℝ V) (T : V →ₗ[ℝ] W)
    (c g : V) (b : W)
    (hg : g ∈ interior (ProperCone.innerDual (K : Set V) : Set V))
    (hnorm : ∀ x, T x = b → inner ℝ g x = 1)
    (hne : (ConicProgram.primalFeasible K T b).Nonempty) :
    ∃ p : ℝ, IsGLB ((fun x : V => inner ℝ c x) '' ConicProgram.primalFeasible K T b) p ∧
      ConicProgram.primalValue K T c b = (p : EReal) := by
  obtain ⟨r,hr,hshift⟩ := exists_positive_shift (ProperCone.innerDual (K : Set V)) hg c
  let S := (fun x : V => inner ℝ c x) '' ConicProgram.primalFeasible K T b
  have hS : S.Nonempty := hne.image _
  have hbound : BddBelow S := by
    refine ⟨-r, ?_⟩
    rintro y ⟨x,hx,rfl⟩
    have hp : 0 ≤ inner ℝ x (c + r • g) := ProperCone.mem_innerDual.mp hshift hx.1
    rw [inner_add_right, real_inner_smul_right x g r,
      real_inner_comm g x, hnorm x hx.2, mul_one, real_inner_comm c x] at hp
    linarith
  have hp : IsGLB S (sInf S) := isGLB_csInf hS hbound
  exact ⟨sInf S, hp, ConicProgram.primalValue_eq_coe_of_isGLB hp⟩

/-- Bundling keeps the specialized elaborator from repeatedly inferring the
same inherited Hilbert-space structures. This is exactly the four conclusions. -/
def CertifiedStrongDuality (K : ProperCone ℝ V) (T : V →ₗ[ℝ] W) (c : V) (b : W) : Prop :=
  ∃ (p : ℝ) (y : W), ConicProgram.primalValue K T c b = (p : EReal) ∧
    ConicProgram.IsDualOptimizer K T c b y ∧ inner ℝ b y = p ∧
    ConicProgram.primalValue K T c b = ConicProgram.dualValue K T c b

theorem normalized_conic_slater (K : ProperCone ℝ V) (T : V →ₗ[ℝ] W) (c g : V) (b : W)
    (hstrict : ConicProgram.IsPrimalStrictlyFeasible K T b)
    (hg : g ∈ interior (ProperCone.innerDual (K : Set V) : Set V))
    (hnorm : ∀ x, T x = b → inner ℝ g x = 1) : CertifiedStrongDuality K T c b := by
  obtain ⟨p,hp,hpval⟩ := finite_value_from_normalizer K T c g b hg hnorm hstrict.feasible
  obtain ⟨y,hy,hyobj⟩ :=
    ConicProgram.exists_isDualOptimizer_of_isPrimalStrictlyFeasible_of_isGLB hstrict hp
  exact ⟨p,y,hpval,hy,hyobj,
    ConicProgram.values_eq_of_isPrimalStrictlyFeasible_of_isGLB hstrict hp⟩
end FiniteValue


#print axioms exists_positive_shift
#print axioms finite_value_from_normalizer
#print axioms normalized_conic_slater
end B22Continuation.NormalizedSlater
