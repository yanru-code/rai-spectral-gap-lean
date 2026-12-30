import MPSBufferFilterPhysicalGluing

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSQuantifiedGramGluing
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSActualPeriodicGluing B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSPhysicalFilteredPullback B22Continuation.MPSBufferFilterPhysicalGluing
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSOpenAtLength
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSFiniteTauCoordinates
open B22Continuation.MPSPaddingTransport B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSBufferGroundSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem given_tail_filtered_comparison (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (t : ℝ) (ht0 : 0<t) (ht1 : t<1)
    (J : ℕ) (hJ : ∀ z : ℕ,J≤z →
      (wordGram A z-(1-t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef ∧
      ((1+t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A z).PosSemidef)
    (ell k N : ℕ) (hell : J+1≤ell) (hr : r+1≤ell) (he2 : 2≤ell)
    (hN : ell+(k+ell)≤N)
    (C : Matrix (Word σ (ell+(k+ell))) (Word σ (ell+(k+ell))) ℂ) (hC : C.PosSemidef)
    (hE : 0<(filtered A ell k C*openAt h (ell+(k+ell)) (by omega)).trace.re) :
    periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
      ((filtered A ell k C*(openAt h (ell+(k+ell)) (by omega)*openAt h (ell+(k+ell)) (by omega))).trace.re/
        (filtered A ell k C*openAt h (ell+(k+ell)) (by omega)).trace.re) := by
  cases ell with
  | zero => omega
  | succ j =>
    let p := N-k-2
    have hsize : N=k+(p+2) := by dsimp [p];omega
    have hp : J≤p := by dsimp [p];omega
    obtain ⟨hX,he⟩ := actual_filtered_reconstruction A rho hrho (j+1) k (hspan _ (by omega)) C hC
    have hb := actual_periodic_comparison A rho hrho h hh hff j p k (by omega)
      (hspan _ (by omega)) t t ht0.le ht1 ht0.le ht1 (hJ j (by omega)).1
      (hJ j (by omega)).2 (hJ p hp).1 (hJ p hp).2 _ hX (by rwa [he])
    rw [he] at hb
    rw [hsize]
    exact hb.2

theorem given_tail_buffer_comparison (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (r : ℕ) (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (t : ℝ) (ht0 : 0<t) (ht1 : t<1)
    (J : ℕ) (hJ : ∀ z : ℕ,J≤z →
      (wordGram A z-(1-t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef ∧
      ((1+t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A z).PosSemidef)
    (s a p : ℕ) (hell : J+1≤s+a) (hr : r+1≤s+a) (he2 : 2≤s+a)
    (hsep : 2*(s+a)+2≤s+(a+p)+1) (N : ℕ) (hN : s+(a+p)+1≤N)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) (hC : C.PosSemidef)
    (hE : 0<(bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
      openAt h (s+(a+p)+1) (by omega)).trace.re) :
    periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
      ((bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
        (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega))).trace.re/
        (bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
          openAt h (s+(a+p)+1) (by omega)).trace.re) := by
  let ell := s+a
  let k := p+1-ell
  let e : ell+(k+ell)=s+(a+p)+1 := by dsimp [ell,k];omega
  have hk : k+(s+a)=p+1 := by dsimp [k,ell];omega
  let H := openAt h (s+(a+p)+1) (by omega)
  have hH : castMat e.symm H=openAt h (ell+(k+ell)) (by dsimp [ell,k];omega) := by
    have ht : ∀ (v w : ℕ) (he : v=w) (hv : 2≤v) (hw : 2≤w),
        castMat he (openAt h v hv)=openAt h w hw := by
      intro v w he
      cases he
      intros
      rfl
    exact ht _ _ e.symm (by omega) (by dsimp [ell,k];omega)
  have h2 : castMat e.symm (H*H)=
      openAt h (ell+(k+ell)) (by dsimp [ell,k];omega)*openAt h (ell+(k+ell)) (by dsimp [ell,k];omega) := by
    rw [castMat_mul,hH]
  have hE0 : 0<(filtered A ell k (castMat e.symm C)*openAt h (ell+(k+ell)) (by dsimp [ell,k];omega)).trace.re := by
    rw [← hH,filter_moment_transport A s a p k hk C H]
    exact hE
  have hg := given_tail_filtered_comparison A rho hrho r hspan h hh hff t ht0 ht1 J hJ
    ell k N hell hr he2 (by dsimp [ell,k];omega) (castMat e.symm C) (castMat_psd e.symm hC) hE0
  rw [← h2,← hH,filter_moment_transport A s a p k hk C H,
    filter_moment_transport A s a p k hk C (H*H)] at hg
  exact hg

/-- All tail constants are fixed by the virtual data. A single explicit
geometric inequality replaces the unquantified buffer threshold. -/
theorem model_geometric_buffer_gluing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r)
    (hspan : ∀ m,r≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ q Cmix : ℝ,0<q ∧ q<1 ∧ 0<Cmix ∧
      ∀ t : ℝ,0<t → t<1 → ∀ (s a p : ℕ) (hlen : r+1≤s+a) (he2 : 2≤s+a),
      Cmix*q^((s+a-1)/r)≤t → ∀ (hsep : 2*(s+a)+2≤s+(a+p)+1),
      ∀ (N : ℕ) (hN : s+(a+p)+1≤N),
      ∀ C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ,C.PosSemidef →
      0<(bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
        openAt h (s+(a+p)+1) (by omega)).trace.re →
      periodicGap h N≤((1+t)/(1-t))*((1+t)/(1-t))^2*
        ((bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
          (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega))).trace.re/
          (bufferFilter A s a p*C*(bufferFilter A s a p)ᴴ*
            openAt h (s+(a+p)+1) (by omega)).trace.re) := by
  obtain ⟨d,lam,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr (hspan r le_rfl)
  let q := 1-d
  let Cmix := 1+(Fintype.card b : ℝ)/lam
  have hq : 0<q := by dsimp [q];linarith
  have hq1 : q<1 := by dsimp [q];linarith
  have hCmix : 0<Cmix := by dsimp [Cmix];positivity
  refine ⟨q,Cmix,hq,hq1,hCmix,?_⟩
  intro t ht0 ht1 s a p hlen he2 hsmall hsep N hN C hC hE
  let J := s+a-1
  have htail : ∀ z : ℕ,J≤z →
      (wordGram A z-(1-t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef ∧
      ((1+t) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A z).PosSemidef := by
    intro z hz
    have hpow : q^(z/r)≤q^(J/r) := pow_le_pow_of_le_one hq.le hq1.le (Nat.div_le_div_right hz)
    have hm : Cmix*q^(z/r)≤t := (mul_le_mul_of_nonneg_left hpow hCmix.le).trans hsmall
    have hS : ((1 : Matrix b b ℂ) ⊗ₖ rho).PosSemidef := Matrix.PosSemidef.one.kronecker hrho.posSemidef
    have hgap : 0≤t-Cmix*q^(z/r) := sub_nonneg.mpr hm
    constructor
    · have hp := (hbounds z).1.add (hS.smul hgap)
      convert hp using 1
      ext u v
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
      dsimp only [Cmix,q]
      push_cast
      ring
    · have hp := (hbounds z).2.add (hS.smul hgap)
      convert hp using 1
      ext u v
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
      dsimp only [Cmix,q]
      push_cast
      ring
  exact given_tail_buffer_comparison A rho hrho r hspan h hh hff t ht0 ht1 J htail s a p
    (by dsimp [J];omega) hlen he2 hsep N hN C hC hE

#print axioms given_tail_filtered_comparison
#print axioms given_tail_buffer_comparison
#print axioms model_geometric_buffer_gluing
end B22Continuation.MPSQuantifiedGramGluing
