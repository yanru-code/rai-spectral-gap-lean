import NormalizedConic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

noncomputable section
open scoped RealInnerProductSpace
namespace B22Continuation.NormalizedCompact
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem normalized_cone_norm_bound (K : ProperCone ℝ V) (g : V)
    (hg : g ∈ interior (ProperCone.innerDual (K : Set V) : Set V)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, inner ℝ g x = 1 → ‖x‖ ≤ R := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg)
  refine ⟨2/ε, div_pos two_pos hε, ?_⟩
  intro x hxK hxnorm
  by_cases hx0 : x = 0
  · simp only [hx0,norm_zero]
    exact (div_pos two_pos hε).le
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let a := ε / (2 * ‖x‖)
  have ha : 0 < a := div_pos hε (mul_pos two_pos hxn)
  have hax : a * ‖x‖ = ε/2 := by
    dsimp [a]
    field_simp
  have hdist : dist (g - a • x) g < ε := by
    rw [dist_eq_norm, show g - a • x - g = -(a • x) by abel,
      norm_neg,norm_smul,Real.norm_of_nonneg ha.le,hax]
    linarith
  have hdual := hball (Metric.mem_ball.mpr hdist)
  have hp : 0 ≤ inner ℝ x (g - a • x) := ProperCone.mem_innerDual.mp hdual hxK
  rw [inner_sub_right,real_inner_smul_right x x a,
    real_inner_self_eq_norm_sq,real_inner_comm g x,hxnorm] at hp
  have hax2 : a * ‖x‖^2 = (ε/2) * ‖x‖ := by
    rw [pow_two,← mul_assoc,hax]
  rw [hax2] at hp
  apply (le_div_iff₀ hε).mpr
  nlinarith

theorem compact_normalized_primal (K : ProperCone ℝ V) (T : V →ₗ[ℝ] W)
    (g : V) (b : W)
    (hg : g ∈ interior (ProperCone.innerDual (K : Set V) : Set V))
    (hnorm : ∀ x, T x = b → inner ℝ g x = 1) :
    IsCompact (ConicProgram.primalFeasible K T b) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨R,hR,hbound⟩ := normalized_cone_norm_bound K g hg
  have hbdd : Bornology.IsBounded (ConicProgram.primalFeasible K T b) := by
    apply (Metric.isBounded_iff_subset_closedBall (0 : V)).mpr
    refine ⟨R,?_⟩
    intro x hx
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact hbound x hx.1 (hnorm x hx.2)
  have hclosed : IsClosed (ConicProgram.primalFeasible K T b) :=
    K.isClosed.inter (isClosed_eq T.toContinuousLinearMap.continuous continuous_const)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hbdd⟩

theorem normalized_primal_attainment (K : ProperCone ℝ V) (T : V →ₗ[ℝ] W)
    (c g : V) (b : W)
    (hg : g ∈ interior (ProperCone.innerDual (K : Set V) : Set V))
    (hnorm : ∀ x, T x = b → inner ℝ g x = 1)
    (hne : (ConicProgram.primalFeasible K T b).Nonempty) :
    ∃ x, ConicProgram.IsPrimalOptimizer K T c b x := by
  have hc := compact_normalized_primal K T g b hg hnorm
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne
    ((continuous_const.inner continuous_id : Continuous (fun x : V => inner ℝ c x)).continuousOn)
  exact ⟨x,hx,hmin⟩

#print axioms normalized_cone_norm_bound
#print axioms compact_normalized_primal
#print axioms normalized_primal_attainment
end B22Continuation.NormalizedCompact
