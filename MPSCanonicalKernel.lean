
import MPSLocalParent
import MPSIntersection

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 350000
namespace B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent
open B22Continuation.MPSWordSpan B22Continuation.MPSIntersection
open B22Continuation.PSDTraceSupport B22Continuation.QFaceBoundaryBounds

theorem psd_sum_kernel_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : ι → Matrix κ κ ℂ) (hB : ∀ i, (B i).PosSemidef) (v : κ → ℂ) :
    (∑ i, B i) *ᵥ v = 0 ↔ ∀ i, B i *ᵥ v = 0 := by
  constructor
  · intro h
    have hz : (∑ i, star v ⬝ᵥ (B i *ᵥ v)) = 0 := by
      rw [← dotProduct_sum,← Matrix.sum_mulVec,h,dotProduct_zero]
    intro i
    have hi : star v ⬝ᵥ (B i *ᵥ v) ≤ ∑ j, star v ⬝ᵥ (B j *ᵥ v) :=
      Finset.single_le_sum (fun j hj => (hB j).dotProduct_mulVec_nonneg v) (Finset.mem_univ i)
    rw [hz] at hi
    exact (hB i).dotProduct_mulVec_zero_iff.mp
      (le_antisymm hi ((hB i).dotProduct_mulVec_nonneg v))
  · intro h
    simp only [Matrix.sum_mulVec,h,Finset.sum_const_zero]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem embedLeft_kernel_iff {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (v : EuclideanSpace ℂ (Word σ (n+1))) :
    embedLeft B *ᵥ v.ofLp = 0 ↔ ∀ a, B *ᵥ (leftSlice a v).ofLp = 0 := by
  constructor
  · intro h a
    funext w
    have hw := congrFun h (Fin.cons a w)
    simpa only [embedLeft_mulVec, Pi.zero_apply] using hw
  · intro h
    funext u
    obtain ⟨⟨a,w⟩,hu⟩ := (firstSplit n).symm.surjective u
    rw [← hu,firstSplit_symm,embedLeft_mulVec]
    exact congrFun (h a) w

theorem embedRight_kernel_iff {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (v : EuclideanSpace ℂ (Word σ (n+1))) :
    embedRight B *ᵥ v.ofLp = 0 ↔ ∀ a, B *ᵥ (rightSlice a v).ofLp = 0 := by
  constructor
  · intro h a
    funext w
    have hw := congrFun h (Fin.snoc w a)
    simpa only [embedRight_mulVec, Pi.zero_apply] using hw
  · intro h
    funext u
    obtain ⟨⟨w,a⟩,hu⟩ := (lastSplit n).symm.surjective u
    rw [← hu,lastSplit_symm,embedRight_mulVec]
    exact congrFun (h a) w

/-- Only a kernel cover is asserted: the operator sum of prefix and suffix
would double-count interior windows and is NOT substituted for the actual G. -/
theorem open_kernel_cover {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ)
    (hh : h.PosSemidef) (k : ℕ) (v : EuclideanSpace ℂ (Word σ (s+k+1))) :
    openHamiltonian h (k+1) *ᵥ v.ofLp = 0 ↔
      embedLeft (openHamiltonian h k) *ᵥ v.ofLp = 0 ∧
      embedRight (openHamiltonian h k) *ᵥ v.ofLp = 0 := by
  have hL : embedLeft (openHamiltonian h k) *ᵥ v.ofLp = 0 ↔
      ∀ i, embedLeft (window h k i) *ᵥ v.ofLp = 0 := by
    rw [openHamiltonian,embedLeft_sum]
    exact psd_sum_kernel_iff _ (fun i => embedLeft_psd (window_psd hh k i)) _
  have hR : embedRight (openHamiltonian h k) *ᵥ v.ofLp = 0 ↔
      ∀ i, embedRight (window h k i) *ᵥ v.ofLp = 0 := by
    rw [openHamiltonian,embedRight_sum]
    exact psd_sum_kernel_iff _ (fun i => embedRight_psd (window_psd hh k i)) _
  rw [hL,hR]
  change (∑ i, window h (k+1) i) *ᵥ v.ofLp = 0 ↔ _
  rw [psd_sum_kernel_iff _ (fun i => window_psd hh (k+1) i)]
  constructor
  · intro hz
    constructor
    · intro i
      simpa only [window_succ] using hz i.succ
    · intro i
      rw [embedRight_window]
      exact hz i.castSucc
  · rintro ⟨hleft,hright⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := hright (0 : Fin (k+1))
      rw [embedRight_window] at h0
      exact h0
    · rw [window_succ]
      exact hleft j

theorem excitedProjection_kernel (A : σ → Matrix b b ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Word σ n)) :
    excitedProjection A n *ᵥ v.ofLp = 0 ↔ v ∈ groundSpace A n := by
  constructor
  · intro h
    have hvec : groundProjection A n *ᵥ v.ofLp = v.ofLp := by
      have hz := h
      rw [excitedProjection,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
      exact hz.symm
    have hp : (groundProjection A n).toEuclideanLin v = v := by
      apply PiLp.ext
      intro u
      exact congrFun hvec u
    rw [groundProjection_linear] at hp
    exact (groundSpace A n).starProjection_eq_self_iff.mp hp
  · intro hv
    simp only [excitedProjection,Matrix.sub_mulVec,Matrix.one_mulVec,
      groundProjection_fixes A n hv,sub_self]

theorem intersection_at_length (A : σ → Matrix b b ℂ) (L : ℕ)
    (hL : 1 < L) (hspan : wordSpan A (L-1) = ⊤)
    (v : EuclideanSpace ℂ (Word σ (L+1))) :
    v ∈ groundSpace A (L+1) ↔ (∀ a, leftSlice a v ∈ groundSpace A L) ∧
      (∀ a, rightSlice a v ∈ groundSpace A L) := by
  obtain ⟨k,rfl⟩ : ∃ k, L=k+2 := ⟨L-2,by omega⟩
  have he : k+2-1=k+1 := by omega
  rw [he] at hspan
  exact groundSpace_iff_left_right A k hspan v

/-- Kernel matching for the ACTUAL unweighted contiguous-window parent.
The inputs are positive interaction length and eventual injective word spans,
not kernel matching, an auxiliary gap, or one-site injectivity. -/
theorem canonicalParent_kernel (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) :
    ∀ k (v : EuclideanSpace ℂ (Word σ (s+k))),
      canonicalParent A s k *ᵥ v.ofLp = 0 ↔ v ∈ groundSpace A (s+k) := by
  intro k
  induction k with
  | zero =>
    intro v
    simpa [canonicalParent,openHamiltonian,window] using excitedProjection_kernel A s v
  | succ k ih =>
    intro v
    have hq : (excitedProjection A s).PosSemidef :=
      hermitian_idempotent_psd (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)
    change openHamiltonian (excitedProjection A s) (k+1) *ᵥ v.ofLp = 0 ↔ _
    rw [open_kernel_cover _ hq k v,embedLeft_kernel_iff,embedRight_kernel_iff]
    have ih' : ∀ u : EuclideanSpace ℂ (Word σ (s+k)),
        openHamiltonian (excitedProjection A s) k *ᵥ u.ofLp = 0 ↔ u ∈ groundSpace A (s+k) := ih
    simp only [ih']
    exact (intersection_at_length A (s+k) (by omega) (hspan (s+k-1) (by omega)) v).symm

theorem canonicalParent_on_face (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (k : ℕ) :
    canonicalParent A s k = excitedProjection A (s+k) * canonicalParent A s k * excitedProjection A (s+k) := by
  have hp := annihilation_projection_product A (s+k) (canonicalParent A s k)
    (fun v hv => (canonicalParent_kernel A s hs hspan k v).mpr hv)
  have hgp : canonicalParent A s k * (1-excitedProjection A (s+k)) = 0 := by
    simpa only [excitedProjection,sub_sub_cancel] using hp
  exact supported_constraint_on_face (canonicalParent_psd A s k).isHermitian
    (excitedProjection_hermitian A (s+k)) hgp

#print axioms psd_sum_kernel_iff
#print axioms open_kernel_cover
#print axioms excitedProjection_kernel
#print axioms canonicalParent_kernel
#print axioms canonicalParent_on_face
end B22Continuation.MPSCanonicalKernel
