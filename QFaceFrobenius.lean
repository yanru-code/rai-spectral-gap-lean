-- MODIFIED FILE: The Rai publication project changed this file for its Lean proof package.
-- Upstream: LionSR/QICLean @ 66c722100a6908b85555b5c7f8304d989d7a5a27
-- Source: QICLean/Analysis/Norm/FrobeniusHilbert.lean
-- Changes: Retained the Frobenius coordinate portion, removed the MatrixSqrt import and added an axiom query.
/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Matrix.MatrixAux

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# The Frobenius matrix space as a Hilbert space

This file develops the squared Frobenius norm of a finite complex matrix and
identifies the matrix space with the Euclidean space of its entries. The
identification permits finite-dimensional Hilbert-space results to be applied
to matrix superoperators without introducing a second norm on matrices.

## Main declarations

* `Matrix.frobeniusNormSq`: the squared Frobenius norm.
* `Matrix.frobeniusEquivEuclidean`: vectorization as a complex linear
  isometric equivalence.
* `Matrix.frobeniusEuclideanMap`: transport of a matrix superoperator through
  this equivalence.
* `Matrix.frobeniusEuclideanLinearEquiv`: transport of a linear equivalence
  between matrix spaces.
* `Matrix.frobeniusEuclideanMap_comp`: Frobenius transport preserves
  composition.
* `Matrix.hilbertSchmidtOperatorNorm`: the induced Hilbert--Schmidt operator
  norm of a matrix superoperator.
* `Matrix.frobenius_norm_apply_le_hilbertSchmidtOperatorNorm`: its defining
  application bound.

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/ProjectorDefect/WeightedVirtualHilbert.lean`,
`TNLean/MPS/Symmetry/ContinuousFamily/NearbyInjectiveAdjointActions.lean` at commit `021ba0bd19`
(Apache-2.0). `Matrix.frobeniusEquivEuclidean_single` was moved from TNLean,
`TNLean/MPS/ParentHamiltonian/BoundaryMap/GroundSpaceGram.lean` at commit `fd7e3b7d7c` (Apache-2.0),
and generalized from `Fin D` to arbitrary finite index types.
-/

open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-! ### Frobenius norm squared -/

/-- The squared Frobenius norm of a finite complex matrix. -/
noncomputable def frobeniusNormSq (A : Matrix m n ℂ) : ℝ :=
  ‖A‖ ^ 2

/-! ### Euclidean-space identification -/

/-- Column vectorization is a linear isometry from matrices with the
Frobenius norm to the Euclidean space of their entries. -/
noncomputable def frobeniusEquivEuclidean
    (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × m) where
  toFun A := WithLp.toLp 2 A.vec
  invFun x := of fun i j ↦ WithLp.ofLp x (j, i)
  map_add' A B := by
    apply PiLp.ext
    intro ji
    simp
  map_smul' c A := by
    apply PiLp.ext
    intro ji
    simp
  left_inv A := by
    ext i j
    simp
  right_inv x := by
    apply PiLp.ext
    intro ji
    simp
  norm_map' A := by
    change ‖WithLp.toLp 2 A.vec‖ = ‖A‖
    rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    congr 2
    have hvec : WithLp.ofLp (WithLp.toLp 2 A.vec) = A.vec := rfl
    rw [hvec]
    simp only [Matrix.vec]
    calc
      ∑ x : n × m, ‖A x.2 x.1‖ ^ 2 =
          ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
        simpa only [Finset.univ_product_univ] using
          (Finset.sum_product'
            (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset m))
            (f := fun j i ↦ ‖A i j‖ ^ 2))
      _ = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := Finset.sum_comm
    simp only [Real.rpow_two, pow_two]

@[simp]
theorem frobeniusEquivEuclidean_apply
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusEquivEuclidean m n A = WithLp.toLp 2 A.vec :=
  rfl

@[simp]
theorem frobeniusEquivEuclidean_symm_apply
    {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℂ (n × m)) (i : m) (j : n) :
    (frobeniusEquivEuclidean m n).symm x i j = WithLp.ofLp x (j, i) :=
  rfl

/-- The Frobenius identification sends the matrix unit `Matrix.single a b 1` to the basis vector
at `(b, a)`. -/
theorem frobeniusEquivEuclidean_single
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (a : m) (b : n) :
    frobeniusEquivEuclidean m n (Matrix.single a b 1) = EuclideanSpace.single (b, a) (1 : ℂ) := by
  apply PiLp.ext
  rintro ⟨j, i⟩
  simp [frobeniusEquivEuclidean_apply, EuclideanSpace.single]

/-- Under vectorization, the Euclidean inner product is the
Hilbert--Schmidt trace pairing. -/
theorem inner_frobeniusEquivEuclidean
    {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    inner ℂ (frobeniusEquivEuclidean m n A)
      (frobeniusEquivEuclidean m n B) = Matrix.trace (Aᴴ * B) := by
  rw [frobeniusEquivEuclidean_apply, frobeniusEquivEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact Matrix.star_vec_dotProduct_vec A B


#print axioms Matrix.inner_frobeniusEquivEuclidean
end Matrix
