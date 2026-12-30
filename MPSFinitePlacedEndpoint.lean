import MPSActualRetainedProjection

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSFinitePlacedEndpoint
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSDoubleEndpointChoi B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSWhitenedLimitForms
open B22Continuation.MPSCommonLimitIdentification B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSLimitChannelForms
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b k : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
  [Fintype k] [DecidableEq k]

def placeChannel (F : Matrix (σ×σ) (σ×σ) ℂ →ₗ[ℂ] Matrix (b×b) (b×b) ℂ) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodComm b b) (Equiv.prodComm b b)).toLinearMap.comp
    (F.comp (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodComm σ σ) (Equiv.prodComm σ σ)).toLinearMap)

def placedFinite (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) :=
  placeChannel (postCongruence (krausMap (doubleKraus A j)) (actualW rho))

def placeIndex : ((σ×σ)×(b×b)) ≃ ((σ×σ)×(b×b)) :=
  Equiv.prodCongr (Equiv.prodComm σ σ) (Equiv.prodComm b b)

def placedB (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) :=
  (doubleWhiteB A (actualW rho)).submatrix placeIndex id

theorem choi_place (F : Matrix (σ×σ) (σ×σ) ℂ →ₗ[ℂ] Matrix (b×b) (b×b) ℂ) :
    choi (placeChannel F)=(choi F).submatrix placeIndex placeIndex := by
  ext ⟨⟨s,p⟩,⟨a,bv⟩⟩ ⟨⟨t,q⟩,⟨c,dv⟩⟩
  change F ((Matrix.single (s,p) (t,q) 1).submatrix (Equiv.prodComm σ σ) (Equiv.prodComm σ σ))
    (bv,a) (dv,c)=F (Matrix.single (p,s) (q,t) 1) (bv,a) (dv,c)
  rw [Matrix.submatrix_single_equiv]
  rfl

theorem placed_congruence (B : Matrix ((σ×σ)×(b×b)) (b×b) ℂ) (S : Matrix (b×b) (b×b) ℂ) :
    (B*S*Bᴴ).submatrix placeIndex placeIndex=
      B.submatrix placeIndex id*S*(B.submatrix placeIndex id)ᴴ := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]

theorem finite_placed_choi (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) :
    choi (placedFinite A rho j)=placedB A rho*wordGram A j*(placedB A rho)ᴴ := by
  rw [placedFinite,choi_place,double_whitened_congruence,placed_congruence]
  rfl

theorem finite_placed_limit (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) :
    limitMap (placedB A rho) ((1 : Matrix b b ℂ) ⊗ₖ rho)=placedDouble A rho := by
  apply choi_injective
  change choi (limitMap _ _) = choi (placeChannel (doubleLimit A rho))
  rw [choi_place]
  simp only [doubleLimit,limitMap,choi_fromChoi]
  exact (placed_congruence _ _).symm

/-- Finite outside length is j+2. The swaps are the SAME physical and
virtual swaps as the proven common limit. This is not yet the periodic
Hamiltonian placement theorem. -/
theorem finite_placed_core_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (f : ℝ) (hl : (wordGram A j-(1-f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef)
    (hu : ((1+f) • ((1 : Matrix b b ℂ) ⊗ₖ rho)-wordGram A j).PosSemidef)
    (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ) (hX : X.PosSemidef) :
    (amplify (placedFinite A rho j) X-(1-f) • amplify (placedDouble A rho) X).PosSemidef ∧
      ((1+f) • amplify (placedDouble A rho) X-amplify (placedFinite A rho j) X).PosSemidef := by
  have he := common_gram_bounds (placedFinite A rho j) (placedB A rho) (wordGram A j)
    ((1 : Matrix b b ℂ) ⊗ₖ rho) (finite_placed_choi A rho j) f hl hu X hX
  simpa only [finite_placed_limit] using he

theorem model_finite_placed_core_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (r : ℕ) (hr : 0<r) (hs : wordSpan A r=⊤) :
    ∃ eta : ℕ → ℝ,Tendsto eta atTop (𝓝 0) ∧ (∀ j,0≤eta j) ∧
      ∀ (j : ℕ) (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ),X.PosSemidef →
        (amplify (placedFinite A rho j) X-(1-eta j) • amplify (placedDouble A rho) X).PosSemidef ∧
        ((1+eta j) • amplify (placedDouble A rho) X-amplify (placedFinite A rho j) X).PosSemidef := by
  obtain ⟨d,lambda,hd,hd1,hl,hpl,hbounds,htend⟩ := actual_word_gram_mixing A rho hrho ht hu hf r hr hs
  let eta : ℕ → ℝ := fun j => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/r)
  refine ⟨eta,htend,?_,?_⟩
  · intro j;exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hd1.le) _)
  · intro j X hX
    exact finite_placed_core_bounds A rho j (eta j) (hbounds j).1 (hbounds j).2 X hX

#print axioms choi_place
#print axioms placed_congruence
#print axioms finite_placed_choi
#print axioms finite_placed_limit
#print axioms finite_placed_core_bounds
#print axioms model_finite_placed_core_bounds
end B22Continuation.MPSFinitePlacedEndpoint
