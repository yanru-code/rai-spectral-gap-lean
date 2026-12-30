import MPSRawUniformReverseBound
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSUniformBracketLimits

/-- A short analytic bridge for the precise two-scale bounds. It requires
neither monotonicity nor an a priori real-valued thermodynamic limit. -/
theorem bracket_cauchy (f g : ℕ → ℝ)
    (hsound : ∀ m : ℕ,4≤m → ∀ N : ℕ,2*m≤N → g m≤f N)
    (hrev : ∀ eps : ℝ,0<eps → ∃ m0 : ℕ,∀ m : ℕ,m0≤m → ∀ N : ℕ,m≤N → f N≤g m+eps) :
    CauchySeq g := by
  apply Metric.cauchySeq_iff.mpr
  intro eps heps
  obtain ⟨m0,hrev0⟩ := hrev (eps/2) (by linarith)
  refine ⟨max m0 4,?_⟩
  intro m hm n hn
  have hm0 : m0≤m := le_trans (le_max_left _ _) hm
  have hn0 : m0≤n := le_trans (le_max_left _ _) hn
  have hm4 : 4≤m := le_trans (le_max_right _ _) hm
  have hn4 : 4≤n := le_trans (le_max_right _ _) hn
  have hmn := (hsound m hm4 (2*(m+n)) (by omega)).trans (hrev0 n hn0 (2*(m+n)) (by omega))
  have hnm := (hsound n hn4 (2*(m+n)) (by omega)).trans (hrev0 m hm0 (2*(m+n)) (by omega))
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem bracket_common_limit (f g : ℕ → ℝ)
    (hsound : ∀ m : ℕ,4≤m → ∀ N : ℕ,2*m≤N → g m≤f N)
    (hrev : ∀ eps : ℝ,0<eps → ∃ m0 : ℕ,∀ m : ℕ,m0≤m → ∀ N : ℕ,m≤N → f N≤g m+eps) :
    ∃ L : ℝ,Tendsto g atTop (𝓝 L) ∧ Tendsto f atTop (𝓝 L) := by
  obtain ⟨L,hg⟩ := cauchySeq_tendsto_of_complete (bracket_cauchy f g hsound hrev)
  refine ⟨L,hg,Metric.tendsto_atTop.mpr ?_⟩
  intro eps heps
  obtain ⟨m0,hrev0⟩ := hrev (eps/3) (by linarith)
  obtain ⟨m1,hm1⟩ := Metric.tendsto_atTop.mp hg (eps/3) (by linarith)
  let m := max 4 (max m0 m1)
  have hm4 : 4≤m := le_max_left _ _
  have hm0 : m0≤m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm' : m1≤m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hclose := abs_lt.mp (show |g m-L|<eps/3 by simpa only [Real.dist_eq] using hm1 m hm')
  refine ⟨2*m,?_⟩
  intro N hN
  have hl := hsound m hm4 N hN
  have hu := hrev0 m hm0 N (by omega)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms bracket_cauchy
#print axioms bracket_common_limit
end B22Continuation.MPSUniformBracketLimits
