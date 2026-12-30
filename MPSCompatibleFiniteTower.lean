import MPSCenteredMarginalChannels

noncomputable section
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSCompatibleFiniteTower
universe u
variable {X : ℕ → Type u}

def finitePrefix (down : ∀ n, X (n+1) → X n) : (N : ℕ) → X N → (i : Fin (N+1)) → X i.val
  | 0,x,i => Fin.lastCases x (fun j : Fin 0 => Fin.elim0 j) i
  | N+1,x,i => Fin.lastCases x (fun j : Fin (N+1) => finitePrefix down N (down N x) j) i

theorem prefix_last (down : ∀ n, X (n+1) → X n) (N : ℕ) (x : X N) :
    finitePrefix down N x (Fin.last N)=x := by
  cases N <;> simp only [finitePrefix,Fin.lastCases_last]

theorem prefix_castSucc (down : ∀ n, X (n+1) → X n) (N : ℕ) (x : X (N+1)) (i : Fin (N+1)) :
    finitePrefix down (N+1) x i.castSucc=finitePrefix down N (down N x) i := by
  simp only [finitePrefix,Fin.lastCases_castSucc]

theorem prefix_consistent (down : ∀ n, X (n+1) → X n) (N : ℕ) (x : X N) :
    ∀ i : Fin N, down i.val (finitePrefix down N x i.succ)=finitePrefix down N x i.castSucc := by
  induction N with
  | zero => intro i; exact Fin.elim0 i
  | succ N ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last,prefix_last,prefix_castSucc,Fin.val_last]
    · change down j.val (finitePrefix down (N+1) x j.succ.castSucc)=finitePrefix down (N+1) x j.castSucc.castSucc
      rw [prefix_castSucc,prefix_castSucc]
      exact ih (down N x) j

def fromFinite (down : ∀ n, X (n+1) → X n) (up : ∀ n, X n → X (n+1))
    (N : ℕ) (x : X N) : (n : ℕ) → X n
  | 0 => finitePrefix down N x 0
  | n+1 => if he : n+1 ≤ N then finitePrefix down N x ⟨n+1,by omega⟩ else up n (fromFinite down up N x n)

theorem fromFinite_below (down : ∀ n, X (n+1) → X n) (up : ∀ n, X n → X (n+1))
    (N : ℕ) (x : X N) (n : ℕ) (hn : n ≤ N) :
    fromFinite down up N x n=finitePrefix down N x ⟨n,by omega⟩ := by
  cases n with
  | zero => rfl
  | succ n => simp only [fromFinite,dif_pos hn]

theorem fromFinite_top (down : ∀ n, X (n+1) → X n) (up : ∀ n, X n → X (n+1))
    (N : ℕ) (x : X N) : fromFinite down up N x N=x := by
  have ht := fromFinite_below down up N x N le_rfl
  change fromFinite down up N x N=finitePrefix down N x (Fin.last N) at ht
  rw [prefix_last] at ht
  exact ht

theorem fromFinite_consistent (down : ∀ n, X (n+1) → X n) (up : ∀ n, X n → X (n+1))
    (hdu : ∀ n x, down n (up n x)=x) (N : ℕ) (x : X N) (n : ℕ) :
    down n (fromFinite down up N x (n+1))=fromFinite down up N x n := by
  by_cases hn : n+1 ≤ N
  · rw [fromFinite_below down up N x (n+1) hn,fromFinite_below down up N x n (by omega)]
    exact prefix_consistent down N x ⟨n,by omega⟩
  · change down n (if he : n+1 ≤ N then _ else _)=_
    rw [dif_neg hn,hdu]

theorem prefix_property (down : ∀ n, X (n+1) → X n) (Q : ∀ n, X n → Prop)
    (hdown : ∀ n x, Q (n+1) x → Q n (down n x)) (N : ℕ) (x : X N) (hx : Q N x) :
    ∀ i : Fin (N+1), Q i.val (finitePrefix down N x i) := by
  induction N with
  | zero => intro i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i; simpa only [prefix_last,Fin.val_last] using hx
  | succ N ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [prefix_last,Fin.val_last] using hx
    · rw [prefix_castSucc]
      exact ih (down N x) (hdown N x hx) j

theorem fromFinite_below_property (down : ∀ n, X (n+1) → X n) (up : ∀ n, X n → X (n+1))
    (Q : ∀ n, X n → Prop) (hdown : ∀ n x, Q (n+1) x → Q n (down n x))
    (N : ℕ) (x : X N) (hx : Q N x) (n : ℕ) (hn : n ≤ N) :
    Q n (fromFinite down up N x n) := by
  rw [fromFinite_below down up N x n hn]
  exact prefix_property down Q hdown N x hx ⟨n,by omega⟩

#print axioms prefix_consistent
#print axioms fromFinite_top
#print axioms fromFinite_consistent
#print axioms prefix_property
#print axioms fromFinite_below_property
end B22Continuation.MPSCompatibleFiniteTower
