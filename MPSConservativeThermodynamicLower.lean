import MPSPeriodicKernelComparison

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 100000
set_option autoImplicit false
namespace B22Continuation.MPSConservativeThermodynamicLower
open B22Continuation.MPSWordNesting B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSPeriodicLiminfGap
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- This is explicitly a liminf in EReal, not a definition of the
manuscript's ordinary limit Delta_infinity before existence is proved. -/
def periodicGapLiminf (h : Matrix (Word σ 2) (Word σ 2) ℂ) : EReal :=
  Filter.liminf (fun N => (periodicGap h N : EReal)) atTop

theorem feasible_liminf_lower (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (n : ℕ) (hn : 4≤n) (delta : ℝ)
    (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ)
    (hcert : (conservativeSlack h n hn delta Y).PosSemidef) :
    (delta : EReal)≤periodicGapLiminf h := by
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  apply eventually_atTop.mpr
  refine ⟨2*n,fun N hN => ?_⟩
  exact_mod_cast feasible_gap_bound h hh hne n hn delta Y hcert N hN

theorem optimum_liminf_lower (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (n : ℕ) (hn : 4≤n) :
    (conservativeOptimum h n hn : EReal)≤periodicGapLiminf h := by
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  apply eventually_atTop.mpr
  refine ⟨2*n,fun N hN => ?_⟩
  exact_mod_cast conservative_optimum_gap_bound h hh hne n hn N hN

#print axioms feasible_liminf_lower
#print axioms optimum_liminf_lower
end B22Continuation.MPSConservativeThermodynamicLower
