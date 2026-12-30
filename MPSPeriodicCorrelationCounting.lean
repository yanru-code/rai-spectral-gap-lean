import MPSPeriodicPolynomialGeometry

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 130000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicCorrelationCounting
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N : ℕ} [NeZero N]

def correlation (B : Fin N → Matrix ι ι ℂ) (r : Fin N) := ∑ i,B i*B (i+r)
def short (k : ℕ) (r : Fin N) : Prop := 0<r.val ∧ r.val<k
def omitted (k : ℕ) (r : Fin N) : Prop := r≠0 ∧ ¬short k r ∧ ¬short k (-r)
instance shortDecidable (k : ℕ) (r : Fin N) : Decidable (short k r) := inferInstanceAs
  (Decidable (0<r.val ∧ r.val<k))
instance omittedDecidable (k : ℕ) (r : Fin N) : Decidable (omitted k r) := inferInstanceAs
  (Decidable (r≠0 ∧ ¬short k r ∧ ¬short k (-r)))

theorem correlation_reverse (B : Fin N → Matrix ι ι ℂ) (r : Fin N) :
    correlation B (-r)=∑ i,B (i+r)*B i := by
  have he := Equiv.sum_comp (Equiv.addRight r) (fun i => B i*B (i+ -r))
  change (∑ i,B (i+r)*B ((i+r)+ -r))=∑ i,B i*B (i+ -r) at he
  simpa only [add_neg_cancel_right,correlation] using he.symm

theorem sum_correlations_square (B : Fin N → Matrix ι ι ℂ) :
    ∑ r,correlation B r=(∑ i,B i)*(∑ i,B i) := by
  unfold correlation
  rw [Finset.sum_comm,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_sum]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => B i*B j)

theorem short_neg_disjoint (k : ℕ) (hk : 2*k≤N) (r : Fin N)
    (hr : short k r) : ¬short k (-r) := by
  have hv := r.isLt
  have hn : (-r).val=N-r.val := by
    rw [Fin.val_neg',Nat.mod_eq_of_lt (by rcases hr with ⟨h0,hk⟩; omega)]
  rw [short,hn]
  rcases hr with ⟨h0,hk'⟩
  omega

/-- Exhaustive directed-pair accounting: the two retained orientations
are disjoint, and every omitted pair appears with coefficient exactly one. -/
theorem square_partition (B : Fin N → Matrix ι ι ℂ) (k : ℕ) (hk : 2*k≤N) :
    (∑ i,B i)*(∑ i,B i)=correlation B 0+
      (∑ r : Fin N,if short k r then correlation B r+correlation B (-r) else 0)+
      (∑ r : Fin N,if omitted k r then correlation B r else 0) := by
  classical
  have hs : (∑ r : Fin N,if short k r then correlation B (-r) else 0)=
      ∑ r : Fin N,if short k (-r) then correlation B r else 0 := by
    have he := Equiv.sum_comp (Equiv.neg (Fin N))
        (fun r => if short k (-r) then correlation B r else 0)
    change (∑ r : Fin N,if short k (- -r) then correlation B (-r) else 0)=_ at he
    simpa only [neg_neg] using he
  have hpoint (r : Fin N) : correlation B r=
      (if r=0 then correlation B r else 0)+
      (if short k r then correlation B r else 0)+
      (if short k (-r) then correlation B r else 0)+
      (if omitted k r then correlation B r else 0) := by
    by_cases hz : r=0
    · subst r
      simp [short,omitted]
    · by_cases h1 : short k r
      · have h2 := short_neg_disjoint k hk r h1
        simp [hz,h1,h2,omitted]
      · by_cases h2 : short k (-r) <;> simp [hz,h1,h2,omitted]
  rw [← sum_correlations_square B]
  conv_lhs => arg 2; ext r; rw [hpoint r]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq',← hs]
  have he (r : Fin N) :
      (if short k r then correlation B r else 0)+(if short k r then correlation B (-r) else 0)=
      if short k r then correlation B r+correlation B (-r) else 0 := by
    split_ifs <;> simp
  simp only [Finset.mem_univ,ite_true]
  rw [add_assoc (correlation B 0),← Finset.sum_add_distrib]
  simp_rw [he]

theorem omitted_separated (k : ℕ) (hk : 2≤k) (hvol : 2*k≤N) (r : Fin N)
    (hr : omitted k r) : 2≤r.val ∧ r.val+2≤N := by
  have hv := r.isLt
  have hzero : r.val≠0 := by intro h; apply hr.1; exact Fin.ext h
  have hn : (-r).val=N-r.val := by
    rw [Fin.val_neg',Nat.mod_eq_of_lt (by omega)]
  rcases hr with ⟨h0,h1,h2⟩
  simp only [short,hn] at h1 h2
  omega

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicPolynomialGeometry

theorem actual_omitted_sum_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hN : 2≤N) (k : ℕ) (hk : 2≤k) (hvol : 2*k≤N) :
    (∑ r : Fin N,if omitted k r then correlation (periodicBond h N hN) r else 0).PosSemidef := by
  classical
  apply Matrix.posSemidef_sum Finset.univ
  intro r hr
  split_ifs with hom
  · obtain ⟨hlo,hhi⟩ := omitted_separated k hk hvol r hom
    apply Matrix.posSemidef_sum Finset.univ
    intro i hi
    exact separated_periodic_product_psd h hh N hN r.val hlo hhi i
  · exact Matrix.PosSemidef.zero

#print axioms correlation_reverse
#print axioms sum_correlations_square
#print axioms short_neg_disjoint
#print axioms square_partition
#print axioms omitted_separated
#print axioms actual_omitted_sum_psd
end B22Continuation.MPSPeriodicCorrelationCounting
