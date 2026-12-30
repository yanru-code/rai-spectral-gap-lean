
import MPSWordSpan

/-! The finite MPS overlap/grow-back proof, adapted to our checked Euclidean
word representation from TNLean IntersectionProperty.lean,
commit cea806066722e1326da5f595a78e848f20f52a53 (Apache-2.0).
Only exact positive-length word-span fullness is used; no one-site injectivity
or canonical normalization is silently imposed. -/
noncomputable section
open Matrix
namespace B22Continuation.MPSIntersection
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem leftSlices_ext {n : ℕ} {v w : EuclideanSpace ℂ (Word σ (n+1))}
    (h : ∀ a : σ, leftSlice a v = leftSlice a w) : v = w := by
  apply PiLp.ext
  intro u
  have hu := congrArg (fun z : EuclideanSpace ℂ (Word σ n) => z (Fin.tail u)) (h (u 0))
  change v (Fin.cons (u 0) (Fin.tail u)) = w (Fin.cons (u 0) (Fin.tail u)) at hu
  simpa only [Fin.cons_self_tail] using hu

theorem slices_commute {k : ℕ} (v : EuclideanSpace ℂ (Word σ (k+2))) (i j : σ) :
    rightSlice j (leftSlice i v) = leftSlice i (rightSlice j v) := by
  apply PiLp.ext
  intro w
  change v (Fin.cons i (Fin.snoc w j)) = v (Fin.snoc (Fin.cons i w) j)
  rw [Fin.cons_snoc_eq_snoc_cons]

theorem overlap_boundary_equal (A : σ → Matrix b b ℂ) (k : ℕ)
    (v : EuclideanSpace ℂ (Word σ (k+2))) (Y Z : σ → Matrix b b ℂ)
    (hY : ∀ i, leftSlice i v = boundaryMap A (k+1) (Y i))
    (hZ : ∀ j, rightSlice j v = boundaryMap A (k+1) (Z j)) (i j : σ) :
    boundaryMap A k (A j * Y i) = boundaryMap A k (Z j * A i) := by
  have h := slices_commute v i j
  rw [hY i,hZ j,rightSlice_boundary,leftSlice_boundary] at h
  exact h

theorem grow_back (A : σ → Matrix b b ℂ) (k : ℕ)
    (v : EuclideanSpace ℂ (Word σ (k+1))) (Y Z R : σ → Matrix b b ℂ)
    (hR : ∑ j, R j * A j = 1)
    (hY : ∀ i, leftSlice i v = boundaryMap A k (Y i))
    (hcompat : ∀ i j, A j * Y i = Z j * A i) : v ∈ groundSpace A (k+1) := by
  let X : Matrix b b ℂ := ∑ j, R j * Z j
  have hYeq : ∀ i, Y i = X * A i := by
    intro i
    calc
      _ = (∑ j, R j * A j) * Y i := by rw [hR,Matrix.one_mul]
      _ = ∑ j, R j * (Z j * A i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j hj => by rw [Matrix.mul_assoc,hcompat i j])
      _ = _ := by simp only [X,Finset.sum_mul,Matrix.mul_assoc]
  refine ⟨X,?_⟩
  apply leftSlices_ext
  intro i
  rw [leftSlice_boundary,← hYeq i,← hY i]

/-- Intersection at a positive injective overlap, derived from the literal
word-span condition rather than postulated as a parent-kernel assumption. -/
theorem intersection_of_wordSpan (A : σ → Matrix b b ℂ) (k : ℕ)
    (hspan : wordSpan A (k+1) = ⊤)
    {v : EuclideanSpace ℂ (Word σ (k+3))}
    (hleft : ∀ i, leftSlice i v ∈ groundSpace A (k+2))
    (hright : ∀ j, rightSlice j v ∈ groundSpace A (k+2)) : v ∈ groundSpace A (k+3) := by
  choose Y hY using hleft
  choose Z hZ using hright
  obtain ⟨R,hR⟩ := exists_one_sided_inverse A k hspan
  apply grow_back A (k+2) v Y Z R hR (fun i => (hY i).symm)
  intro i j
  apply boundaryMap_injective_of_wordSpan A (k+1) hspan
  exact overlap_boundary_equal A (k+1) v Y Z (fun i => (hY i).symm) (fun j => (hZ j).symm) i j

theorem groundSpace_iff_left_right (A : σ → Matrix b b ℂ) (k : ℕ)
    (hspan : wordSpan A (k+1) = ⊤) (v : EuclideanSpace ℂ (Word σ (k+3))) :
    v ∈ groundSpace A (k+3) ↔
      (∀ i, leftSlice i v ∈ groundSpace A (k+2)) ∧
      (∀ j, rightSlice j v ∈ groundSpace A (k+2)) := by
  constructor
  · intro h
    exact ⟨fun i => left_nesting A (k+2) h i,fun j => right_nesting A (k+2) h j⟩
  · rintro ⟨hL,hR⟩
    exact intersection_of_wordSpan A k hspan hL hR

#print axioms overlap_boundary_equal
#print axioms grow_back
#print axioms intersection_of_wordSpan
#print axioms groundSpace_iff_left_right
end B22Continuation.MPSIntersection
