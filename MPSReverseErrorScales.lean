import MPSRawUniformReverseBound

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace B22Continuation.MPSReverseErrorScales

def reverseFactor (t : ℝ) : ℝ := ((1+t)/(1-t))*((1+t)/(1-t))^2

theorem factor_bounds (t : ℝ) (ht : 0≤t) (ht2 : t≤1/2) :
    1≤reverseFactor t ∧ reverseFactor t≤27 ∧ reverseFactor t-1≤52*t := by
  let u := (1+t)/(1-t)
  have hd : 0<1-t := by linarith
  have hu1 : 1≤u := (le_div_iff₀ hd).mpr (by linarith)
  have hu3 : u≤3 := (div_le_iff₀ hd).mpr (by linarith)
  have hu0 : 0≤u := by linarith
  have hum : u-1≤4*t := by
    have hp := mul_nonneg ht (show 0≤1-2*t by linarith)
    have he : u≤1+4*t := (div_le_iff₀ hd).mpr (by nlinarith)
    linarith
  have hs1 : 1≤u^2 := by nlinarith
  have hs9 : u^2≤9 := by nlinarith [mul_nonneg (show 0≤3-u by linarith) (show 0≤3+u by linarith)]
  have hl := mul_le_mul hu1 hs1 (by norm_num : (0 : ℝ)≤1) hu0
  have hh := mul_le_mul_of_nonneg_right hu3 (sq_nonneg u)
  have hpoly : u^2+u+1≤13 := by linarith
  have hp := mul_le_mul hum hpoly (by nlinarith [sq_nonneg u]) (by positivity : 0≤4*t)
  change 1≤u*u^2 ∧ u*u^2≤27 ∧ u*u^2-1≤52*t
  refine ⟨by nlinarith,by nlinarith,?_⟩
  nlinarith only [hp]

theorem choose_small_factor (B eps : ℝ) (hB : 0<B) (heps : 0<eps) :
    ∃ t : ℝ,0<t ∧ t<1 ∧ 1≤reverseFactor t ∧
      (reverseFactor t-1)*B≤eps/4 := by
  let t := min (1/4 : ℝ) (eps/(208*(B+1)))
  have ht : 0<t := by dsimp [t];positivity
  have ht2 : t≤1/2 := by have := min_le_left (1/4 : ℝ) (eps/(208*(B+1)));change t≤1/4 at this;linarith
  have hb := factor_bounds t ht.le ht2
  have htb : t*(208*(B+1))≤eps :=
    (le_div_iff₀ (by positivity : 0<208*(B+1))).mp (min_le_right _ _)
  have hp := mul_le_mul_of_nonneg_right hb.2.2 hB.le
  refine ⟨t,ht,by linarith,hb.1,?_⟩
  nlinarith [mul_nonneg ht.le hB.le]

/-- pen and zeta are chosen before the volume threshold. No varying
buffer constant is silently used in the n-limit. -/
theorem choose_penalty_tail (B T F eps : ℝ) (hB : 0<B) (hT : 0<T)
    (hF : 0<F) (heps : 0<eps) :
    ∃ pen : ℝ,16*B^2≤pen ∧ 72≤pen ∧ ∃ zeta : ℝ,0<zeta ∧ zeta≤1 ∧
      ∃ n0 : ℕ,∀ n : ℕ,n0≤n →
        F*(zeta+4/(n : ℝ)+pen*T/(n : ℝ)+4*B*(6+B)^2/pen)≤3*eps/4 := by
  let A := 4*B*(6+B)^2
  let pen := max (16*B^2) (max 72 (4*F*A/eps))
  have hp16 : 16*B^2≤pen := le_max_left _ _
  have hp72 : 72≤pen := le_trans (le_max_left _ _) (le_max_right _ _)
  have hppos : 0<pen := by linarith
  have hpA : 4*F*A≤pen*eps :=
    (div_le_iff₀ heps).mp (le_trans (le_max_right _ _) (le_max_right _ _))
  let zeta := min 1 (eps/(4*F))
  have hz : 0<zeta := by dsimp [zeta];positivity
  have hz1 : zeta≤1 := min_le_left _ _
  have hzF : F*zeta≤eps/4 := by
    have hp := (le_div_iff₀ (by positivity : 0<4*F)).mp (min_le_right 1 (eps/(4*F)))
    change zeta*(4*F)≤eps at hp
    nlinarith
  obtain ⟨m,hm⟩ := exists_nat_ge (4*F*(4+pen*T)/eps)
  refine ⟨pen,hp16,hp72,zeta,hz,hz1,max m 1,?_⟩
  intro n hn
  have hn1 : 1≤n := le_trans (le_max_right _ _) hn
  have hmn : (m : ℝ)≤(n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hnpos : (0 : ℝ)<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnum : 4*F*(4+pen*T)≤(n : ℝ)*eps := (div_le_iff₀ heps).mp (hm.trans hmn)
  have htail : F*((4+pen*T)/(n : ℝ))≤eps/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hnpos).mpr
    nlinarith
  have hlast : F*(A/pen)≤eps/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hppos).mpr
    nlinarith
  change F*(zeta+4/(n : ℝ)+pen*T/(n : ℝ)+A/pen)≤3*eps/4
  have he : F*(zeta+4/(n : ℝ)+pen*T/(n : ℝ)+A/pen)=
      F*zeta+F*((4+pen*T)/(n : ℝ))+F*(A/pen) := by ring
  rw [he]
  linarith

#print axioms factor_bounds
#print axioms choose_small_factor
#print axioms choose_penalty_tail
end B22Continuation.MPSReverseErrorScales
