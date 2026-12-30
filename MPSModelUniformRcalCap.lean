import MPSCorePositiveProbe
import MPSConservativeSoundness

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSModelUniformRcalCap
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSActualPeriodicGluing B22Continuation.MPSCorePositiveProbe
open B22Continuation.MPSTwoBufferWhitening B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSConservativeSoundness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem model_periodic_eventual_cap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ (B : ℝ) (N0 : ℕ),0<B ∧ ∀ N : ℕ,N0≤N → periodicGap h N≤B := by
  have hb : Nonempty b := by
    by_contra hn
    haveI : IsEmpty b := not_nonempty_iff.mp hn
    have hz : rho.trace=0 := by simp [Matrix.trace]
    exact zero_ne_one (hz.symm.trans ht)
  letI := hb
  obtain ⟨J,hJ⟩ := model_all_larger_volumes A rho hrho ht hu hf r hr hspan h hh hff
    (1/2) (by norm_num) (by norm_num)
  let j := max J r+1
  let U := oldU A rho (j+1) 2
  let H := openAt h ((j+1)+(2+(j+1))) (by omega)
  let V := (U*Uᴴ*(H*H)).trace.re/(U*Uᴴ*H).trace.re
  have hs : wordSpan A (j+1)=⊤ := hspan _ (by dsimp [j];omega)
  have hE : 0<(U*Uᴴ*H).trace.re := old_identity_energy_pos A rho hrho (j+1) hs h hh hne
  refine ⟨|27*V|+1,(j+1)+(2+(j+1)),by positivity,?_⟩
  intro N hN
  have he := hJ j (by dsimp [j];omega) 2 N hN 1 Matrix.PosSemidef.one (by simpa only [Matrix.mul_one] using hE)
  have he' : periodicGap h N≤27*V := by
    have he0 : periodicGap h N≤((1+(1/2 : ℝ))/(1-1/2))*((1+1/2)/(1-1/2))^2*V := by
      simpa only [U,H,V,Matrix.mul_one] using he
    norm_num at he0
    exact he0
  exact he'.trans ((le_abs_self _).trans (by linarith [abs_nonneg (27*V)]))

theorem model_conservative_uniform_cap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ B : ℝ,0<B ∧ ∀ (n : ℕ) (hn : 4≤n),conservativeOptimum h n hn≤B := by
  obtain ⟨B,N0,hB,hcap⟩ := model_periodic_eventual_cap A rho hrho ht hu hf r hr hspan h hh hne hff
  refine ⟨B,hB,?_⟩
  intro n hn
  exact (conservative_optimum_gap_bound h hh hne n hn (max N0 (2*n)) (le_max_right _ _)).trans
    (hcap _ (le_max_left _ _))

/-- One Bcap is chosen from the MODEL before pen,T,n or a witness vary.
For fixed pen and T only the finite n threshold changes. -/
theorem model_Rcal_fixed_cap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ Bcap : ℝ,0<Bcap ∧ ∀ pen T : ℝ,∃ n0 : ℕ,∀ (n : ℕ) (hn3 : 3≤n),n0≤n → ∀ b0 zeta : ℝ,zeta≤1 →
      b0≤conservativeOptimum h (n+1) (by omega)+zeta →
      b0+4/(n : ℝ)+pen*T/(n : ℝ)≤Bcap := by
  obtain ⟨B,hB,hcap⟩ := model_conservative_uniform_cap A rho hrho ht hu hf r hr hspan h hh hne hff
  refine ⟨B+6,by linarith,?_⟩
  intro pen T
  obtain ⟨m,hm⟩ := exists_nat_ge (pen*T)
  refine ⟨max m 3,?_⟩
  intro n hn3 hn b0 zeta hz hb
  have hmn : m≤n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpen : pen*T/(n : ℝ)≤1 := by
    apply (div_le_iff₀ hnpos).mpr
    have hmn' : (m : ℝ)≤(n : ℝ) := by exact_mod_cast hmn
    linarith
  have hfour : 4/(n : ℝ)≤4 := by
    apply (div_le_iff₀ hnpos).mpr
    have hnn : (3 : ℝ)≤(n : ℝ) := by exact_mod_cast hn3
    linarith
  linarith [hcap (n+1) (by omega)]

#print axioms model_periodic_eventual_cap
#print axioms model_conservative_uniform_cap
#print axioms model_Rcal_fixed_cap
end B22Continuation.MPSModelUniformRcalCap
