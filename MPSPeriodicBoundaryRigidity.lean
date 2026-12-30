import MPSCanonicalPeriodicSupport
import MPSMatrixFamilyRigidity
import MPSPeriodicMPSZeroState

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace B22Continuation.MPSPeriodicBoundaryRigidity
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSCanonicalPeriodicSupport B22Continuation.MPSGroundProjection
open B22Continuation.MPSPeriodicCertificatePlacement B22Continuation.MPSWhiteningTensorFormula
variable {b ι κ : Type*} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ]

theorem trace_two_spans_scalar (P : ι → Matrix b b ℂ) (Q : κ → Matrix b b ℂ)
    (hP : Submodule.span ℂ (Set.range P)=⊤) (hQ : Submodule.span ℂ (Set.range Q)=⊤)
    (X Y : Matrix b b ℂ) (hrel : ∀ i j,(X*P i*Q j).trace=(Y*Q j*P i).trace) :
    ∃ c : ℂ,X=c • (1 : Matrix b b ℂ) ∧ Y=c • (1 : Matrix b b ℂ) := by
  have hsP (M : Matrix b b ℂ) : ∃ f : ι → ℂ,∑ i,f i • P i=M :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [hP];trivial)
  have hsQ (M : Matrix b b ℂ) : ∃ f : κ → ℂ,∑ i,f i • Q i=M :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [hQ];trivial)
  have hfirst (i : ι) (M : Matrix b b ℂ) : (X*P i*M).trace=(Y*M*P i).trace := by
    obtain ⟨f,rfl⟩ := hsQ M
    simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,hrel]
  have hfull (M N : Matrix b b ℂ) : (X*M*N).trace=(Y*N*M).trace := by
    obtain ⟨f,rfl⟩ := hsP M
    simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,hfirst]
  have hXY : X=Y := Matrix.ext_iff_trace_mul_right.mpr (fun M => by
    simpa only [Matrix.mul_one,Matrix.one_mul] using hfull 1 M)
  subst Y
  have hcomm (M : Matrix b b ℂ) : M*X=X*M := Matrix.ext_iff_trace_mul_right.mpr (fun N =>
    (Matrix.trace_mul_cycle X N M).symm.trans (hfull N M))
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => hcomm (Matrix.single i j 1))
  have he : X=c • (1 : Matrix b b ℂ) := by
    rw [← hc]
    ext i j
    simp [Matrix.scalar_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply]
  exact ⟨c,he,he⟩

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem rotated_append_product (A : σ → Matrix b b ℂ) (m n : ℕ) (hN : 2≤m+n) (hn : 0<n)
    (u : Word σ m) (v : Word σ n) :
    wordProduct A (rotateWord (m+n) hN ⟨m,by omega⟩ (Fin.append u v))=wordProduct A v*wordProduct A u := by
  have he : (fun i => A (Fin.append u v i))=Fin.append (fun i => A (u i)) (fun i => A (v i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j;simp
    · intro j;simp
  simp only [wordProduct,rotated_word_list,Fin.val_mk,he,List.ofFn_fin_append]
  have hr := List.rotate_append_length_eq (List.ofFn (fun i => A (u i))) (List.ofFn (fun i => A (v i)))
  simp only [List.length_ofFn] at hr
  rw [hr,List.prod_append]

/-- All sufficiently large volumes, with no parity restriction. Both
blocks span the full virtual matrix algebra before the boundary argument. -/
theorem canonical_periodic_kernel_scalar (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (N : ℕ) (hfit : 2*s≤N)
    (v : EuclideanSpace ℂ (Word σ N))
    (hv : periodicSum (excitedProjection A s) N (by omega) (by omega)*ᵥv.ofLp=0) :
    ∃ c : ℂ,v=c • periodicMPS A N := by
  obtain ⟨k,rfl⟩ : ∃ k,N=s+k := ⟨N-s,by omega⟩
  obtain ⟨X,hX⟩ := canonical_periodic_ground_support A s hs hspan (s+k) (by omega) v hv
  obtain ⟨Y,hY⟩ := canonical_periodic_rotated_support A s hs hspan (s+k) (by omega) v hv ⟨s,by omega⟩
  have hrel (u : Word σ s) (w : Word σ k) :
      (Y*wordProduct A u*wordProduct A w).trace=(X*wordProduct A w*wordProduct A u).trace := by
    have heY := congrArg (fun z : EuclideanSpace ℂ (Word σ (s+k)) => z (Fin.append u w)) hY
    have heX := congrArg (fun z : EuclideanSpace ℂ (Word σ (s+k)) =>
      z (rotateWord (s+k) (by omega) ⟨s,by omega⟩ (Fin.append u w))) hX
    change (Y*wordProduct A (Fin.append u w)).trace=v (rotateWord (s+k) (by omega) ⟨s,by omega⟩ (Fin.append u w)) at heY
    change (X*wordProduct A (rotateWord (s+k) (by omega) ⟨s,by omega⟩ (Fin.append u w))).trace=_ at heX
    rw [wordProduct_append,← Matrix.mul_assoc] at heY
    rw [rotated_append_product A s k (by omega) (by omega),← Matrix.mul_assoc] at heX
    exact heY.trans heX.symm
  obtain ⟨c,hYc,hXc⟩ := trace_two_spans_scalar (fun u : Word σ s => wordProduct A u)
    (fun w : Word σ k => wordProduct A w) (hspan s (by omega)) (hspan k (by omega)) Y X hrel
  refine ⟨c,?_⟩
  rw [← hX,hXc]
  exact map_smul (boundaryMap A (s+k)) c 1

#print axioms trace_two_spans_scalar
#print axioms rotated_append_product
#print axioms canonical_periodic_kernel_scalar
end B22Continuation.MPSPeriodicBoundaryRigidity
