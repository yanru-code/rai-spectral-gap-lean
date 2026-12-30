import MPSOldNewMomentRatio

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualPeriodicGluing
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSActualWordGramMixing B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSOldNewMomentRatio B22Continuation.MPSOldCompleteMoments
open B22Continuation.MPSTruePeriodicMoments B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSFiniteTauCoordinates B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSOpenAtLength B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSPhysicalFilteredPullback
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem actual_periodic_comparison (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (j p k : ℕ) (hj : 2≤j+1)
    (hs : wordSpan A (j+1)=⊤) (e f : ℝ) (he : 0≤e) (he1 : e<1) (hf : 0≤f) (hf1 : f<1)
    (hjl : (wordGram A j-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hju : ((1+e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A j).PosSemidef)
    (hpl : (wordGram A p-(1-f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hpu : ((1+f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A p).PosSemidef)
    (X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ) (hX : X.PosSemidef)
    (hE : 0<(oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
      openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re) :
    0<newMoment A rho p X (effectiveInput h k) ∧
    periodicGap h (k+(p+2))≤((1+f)/(1-f))*((1+e)/(1-e))^2*
      ((oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
        (openAt h ((j+1)+(k+(j+1))) (by omega)*openAt h ((j+1)+(k+(j+1))) (by omega))).trace.re/
        (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
          openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re) := by
  have hold := old_state_complete_moments A rho hrho h hh hff j k hj hs X
  have heq : (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
      openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re=oldMoment A rho j X (effectiveInput h k) :=
    congrArg Complex.re hold.1
  have hmeq : (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
      (openAt h ((j+1)+(k+(j+1))) (by omega)*openAt h ((j+1)+(k+(j+1))) (by omega))).trace.re=
      oldMoment A rho j X (effectiveInput h k*effectiveInput h k) := congrArg Complex.re hold.2
  have hp := same_state_ratio A rho hrho j p e f he he1 hf hf1 hjl hju hpl hpu X hX
    (effectiveInput h k) ((openAt_psd h hh (k+2) (by omega)).submatrix _) (by rwa [← heq])
  have hg := true_periodic_gap_from_new_CP A rho hrho h hh hff p k (placedTau X)
    (placed_tau_psd X hX) hp.1
  refine ⟨hp.1,?_⟩
  rw [heq,hmeq]
  exact hg.trans hp.2

/-- Both tails come from the actual primitive word Gram estimate. This
does not add exponential mixing or a Gram inequality to the model. -/
theorem model_uniform_gram_tail (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r) (hs : wordSpan A r=⊤)
    (t : ℝ) (ht0 : 0<t) :
    ∃ J : ℕ,∀ z : ℕ,J≤z →
      (wordGram A z-(1-t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef ∧
      ((1+t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A z).PosSemidef := by
  obtain ⟨d,lam,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr hs
  let eta : ℕ → ℝ := fun z => (1+(Fintype.card b : ℝ)/lam)*(1-d)^(z/r)
  have hlim : Tendsto eta atTop (𝓝 0) := htend
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ht0))
  refine ⟨J,?_⟩
  intro z hz
  have he : 0≤t-eta z := by linarith [hJ z hz]
  have hS : ((1 : Matrix b b ℂ) ⊗ₖ rho).PosSemidef := Matrix.PosSemidef.one.kronecker hrho.posSemidef
  constructor
  · have hp := (hbounds z).1.add (hS.smul he)
    convert hp using 1
    ext u v
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
    dsimp only [eta]
    push_cast
    ring
  · have hp := (hbounds z).2.add (hS.smul he)
    convert hp using 1
    ext u v
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
    dsimp only [eta]
    push_cast
    ring

/-- The comparison is uniform in EVERY N>=old volume and in the core and
the witness. No physical periodic uniqueness is assumed. -/
theorem model_all_larger_volumes (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    ∃ J : ℕ,∀ (j : ℕ),J≤j → ∀ (k N : ℕ),(j+1)+(k+(j+1))≤N →
      ∀ X : Matrix (((b×b)×Word σ k)×(b×b)) (((b×b)×Word σ k)×(b×b)) ℂ,
      X.PosSemidef →
      0<(oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
        openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        ((oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
          (openAt h ((j+1)+(k+(j+1))) (by omega)*openAt h ((j+1)+(k+(j+1))) (by omega))).trace.re/
          (oldU A rho (j+1) k*X*(oldU A rho (j+1) k)ᴴ*
            openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re) := by
  obtain ⟨J0,hJ0⟩ := model_uniform_gram_tail A rho hrho ht hu hf r hr (hspan r le_rfl) t ht0
  refine ⟨max J0 (r+1),?_⟩
  intro j hj k N hN X hX hE
  let p := N-k-2
  have hj0 : J0≤j := le_trans (le_max_left _ _) hj
  have hjr : r+1≤j := le_trans (le_max_right _ _) hj
  have hp0 : J0≤p := by dsimp [p];omega
  have hsize : N=k+(p+2) := by dsimp [p];omega
  have hb := actual_periodic_comparison A rho hrho h hh hff j p k (by omega)
    (hspan _ (by omega)) t t ht0.le ht1 ht0.le ht1 (hJ0 j hj0).1 (hJ0 j hj0).2
    (hJ0 p hp0).1 (hJ0 p hp0).2 X hX hE
  rw [hsize]
  exact hb.2

/-- Original supported physical matrices enter by the already verified
whitening pullback. Their positive energy is the only energy premise. -/
theorem model_filtered_all_larger_volumes (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    ∃ J : ℕ,∀ (j : ℕ),J≤j → ∀ (k N : ℕ),(j+1)+(k+(j+1))≤N →
      ∀ C : Matrix (Word σ ((j+1)+(k+(j+1)))) (Word σ ((j+1)+(k+(j+1)))) ℂ,
      C.PosSemidef →
      0<(filtered A (j+1) k C*openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        ((filtered A (j+1) k C*
          (openAt h ((j+1)+(k+(j+1))) (by omega)*openAt h ((j+1)+(k+(j+1))) (by omega))).trace.re/
          (filtered A (j+1) k C*openAt h ((j+1)+(k+(j+1))) (by omega)).trace.re) := by
  obtain ⟨J,hJ⟩ := model_all_larger_volumes A rho hrho ht hu hf r hr hspan h hh hff t ht0 ht1
  refine ⟨max J r,?_⟩
  intro j hj k N hN C hC hE
  have hjr : r≤j := le_trans (le_max_right _ _) hj
  obtain ⟨hX,he⟩ := actual_filtered_reconstruction A rho hrho (j+1) k (hspan _ (by omega)) C hC
  have hb := hJ j (le_trans (le_max_left _ _) hj) k N hN _ hX (by rwa [he])
  rwa [he] at hb

#print axioms actual_periodic_comparison
#print axioms model_uniform_gram_tail
#print axioms model_all_larger_volumes
#print axioms model_filtered_all_larger_volumes
end B22Continuation.MPSActualPeriodicGluing
