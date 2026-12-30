import NormalizedCompact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Normed

/-! Cesaro/compactness argument. The proof strategy and bounded-smul limit are
also used in QICLean Channel/FixedPoint/MeanErgodic/Cesaro.lean at pin
66c722100a6908b85555b5c7f8304d989d7a5a27 (Apache-2.0).
This generic real-space proof is checked locally; that source is not imported. -/
noncomputable section
open Finset Filter
open scoped Topology
set_option maxHeartbeats 300000
namespace B22Continuation.MPSCompactInvariantFixedPoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def mean (T : V →ₗ[ℝ] V) (x : V) (N : ℕ) : V :=
  (1/(N : ℝ)) • ∑ j ∈ Finset.range N, (T^j) x

theorem telescope (T : V →ₗ[ℝ] V) (x : V) (N : ℕ) :
    T (mean T x N)-mean T x N=(1/(N : ℝ)) • ((T^N) x-x) := by
  simp only [mean,map_smul,map_sum,← smul_sub]
  congr 1
  conv_lhs =>
    arg 1; arg 2; ext j
    rw [show T ((T^j) x)=(T^(j+1)) x from by rw [pow_succ']; rfl]
  rw [← Finset.sum_sub_distrib]
  simpa only [pow_zero,Module.End.one_apply] using (Finset.sum_range_sub (fun j => (T^j) x) N)

theorem mean_mem (T : V →ₗ[ℝ] V) (K : Set V) (hc : Convex ℝ K)
    (hm : Set.MapsTo T K K) {x : V} (hx : x ∈ K) :
    ∀ N, mean T x (N+1) ∈ K := by
  have hi : ∀ j, (T^j) x ∈ K := by
    intro j
    induction j with
    | zero => exact hx
    | succ j hj => rw [pow_succ']; exact hm hj
  intro N
  have hpos : (0 : ℝ) < ∑ j ∈ Finset.range (N+1), (1 : ℝ) := by simp; positivity
  have h := hc.centerMass_mem (t := Finset.range (N+1)) (w := fun _ => (1 : ℝ))
    (z := fun j => (T^j) x) (fun _ _ => zero_le_one) hpos (fun j _ => hi j)
  simpa [mean,Finset.centerMass,one_div] using h

/-- A continuous affine special case proved via actual Cesaro subsequences;
no fixed point or stationary density is assumed. -/
theorem exists_fixedPoint (T : V →ₗ[ℝ] V) (K : Set V)
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) (hm : Set.MapsTo T K K) :
    ∃ x ∈ K, T x=x := by
  obtain ⟨x0,hx0⟩ := hne
  have hmean := mean_mem T K hc hm hx0
  have hi : ∀ j, (T^j) x0 ∈ K := by
    intro j
    induction j with
    | zero => exact hx0
    | succ j hj => rw [pow_succ']; exact hm hj
  obtain ⟨x,hx,phi,hphi,hlim⟩ := hK.tendsto_subseq hmean
  have hTlim : Tendsto (fun k => T (mean T x0 (phi k+1))) atTop (nhds (T x)) :=
    (T.toContinuousLinearMap.continuous.tendsto x).comp hlim
  have hdiff := hTlim.sub hlim
  have htel : ∀ k, T (mean T x0 (phi k+1))-mean T x0 (phi k+1)=
      (1/((phi k+1 : ℕ) : ℝ)) • ((T^(phi k+1)) x0-x0) := fun k => telescope T x0 (phi k+1)
  have hzero : Tendsto (fun k => (1/((phi k+1 : ℕ) : ℝ)) • ((T^(phi k+1)) x0-x0)) atTop (nhds 0) := by
    change Tendsto ((fun k => (1/((phi k+1 : ℕ) : ℝ))) • (fun k => (T^(phi k+1)) x0-x0)) atTop (nhds 0)
    apply NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
    · simp_rw [one_div]
      exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        ((Filter.tendsto_add_atTop_nat 1).comp hphi.tendsto_atTop)
    · obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
      apply Filter.isBoundedUnder_of
      exact ⟨R+R,fun k => (norm_sub_le _ _).trans (add_le_add (hR _ (hi (phi k+1))) (hR _ hx0))⟩
  have he : T x-x=0 := tendsto_nhds_unique (hdiff.congr htel) hzero
  exact ⟨x,hx,sub_eq_zero.mp he⟩

#print axioms telescope
#print axioms mean_mem
#print axioms exists_fixedPoint
end B22Continuation.MPSCompactInvariantFixedPoint
