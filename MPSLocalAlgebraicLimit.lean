import MPSLocalStarAlgebraEmbedding
import Mathlib.Algebra.Colimit.DirectLimit

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalStarAlgebraEmbedding
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

abbrev LocalMat (σ : Type*) [Fintype σ] (n : ℕ) :=
  Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ

def transition (i j : ℕ) (h : i≤j) : LocalMat σ i →⋆ₐ[ℂ] LocalMat σ j :=
  Nat.leRecOn h (fun {k} f => (centeredHom k).comp f) (StarAlgHom.id ℂ _)

@[simp] theorem transition_self (i : ℕ) : transition (σ:=σ) i i le_rfl=StarAlgHom.id ℂ _ :=
  Nat.leRecOn_self _

theorem transition_step (i j : ℕ) (h : i≤j) :
    transition (σ:=σ) i (j+1) (h.trans (Nat.le_succ j))=(centeredHom j).comp (transition i j h) :=
  Nat.leRecOn_succ h _

theorem transition_injective (i j : ℕ) (h : i≤j) :
    Function.Injective (transition (σ:=σ) i j h) := by
  induction j,h using Nat.le_induction with
  | base => simpa using (Function.injective_id : Function.Injective (id : LocalMat σ i → _))
  | succ j h ih => rw [transition_step i j h]; exact (centeredHom_injective j).comp ih

theorem transition_trans (i j k : ℕ) (hij : i≤j) (hjk : j≤k) :
    (transition (σ:=σ) j k hjk).comp (transition i j hij)=transition i k (hij.trans hjk) := by
  induction k,hjk using Nat.le_induction with
  | base => simp
  | succ k h ih => rw [transition_step j k h,transition_step i k (hij.trans h),← ih]; rfl

instance : DirectedSystem (LocalMat σ) (fun i j h => transition (σ:=σ) i j h) where
  map_self := by intro i x; simp
  map_map := by
    intro k j i hij hjk x
    exact DFunLike.congr_fun (transition_trans i j k hij hjk) x

theorem transition_norm (i j : ℕ) (h : i≤j) (B : LocalMat σ i) :
    ‖transition i j h B‖=‖B‖ := NonUnitalStarAlgHom.norm_map _ (transition_injective i j h) B

abbrev LocalAlg (σ : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ] :=
  DirectLimit (LocalMat σ) (transition (σ:=σ))

/-- The genuine algebraic direct limit, not a product of local algebras. -/
def localInclusion (n : ℕ) : LocalMat σ n →⋆ₐ[ℂ] LocalAlg σ where
  __ := DirectLimit.Algebra.of (LocalMat σ) (transition (σ:=σ)) n
  map_star' _ := rfl

theorem localInclusion_injective (n : ℕ) : Function.Injective (localInclusion (σ:=σ) n) :=
  DirectLimit.mk_injective _ (fun i j h => transition_injective i j h) n

theorem localInclusion_compatible (i j : ℕ) (h : i≤j) (B : LocalMat σ i) :
    localInclusion j (transition i j h B)=localInclusion (σ:=σ) i B :=
  DirectLimit.Algebra.of_f (G:=LocalMat σ) (f:=transition (σ:=σ)) h B

def limitNorm : LocalAlg σ → ℝ :=
  DirectLimit.lift (transition (σ:=σ)) (fun _ B => ‖B‖)
    (fun i j h B => (transition_norm i j h B).symm)

instance : Norm (LocalAlg σ) := ⟨limitNorm⟩

@[simp] theorem localInclusion_norm (n : ℕ) (B : LocalMat σ n) :
    ‖localInclusion n B‖=‖B‖ := rfl

theorem limitNormedCore : NormedSpace.Core ℂ (LocalAlg σ) where
  norm_nonneg := DirectLimit.induction _ (fun n B => norm_nonneg B)
  norm_smul c := DirectLimit.induction _ (fun n B => by
    change ‖localInclusion n (c • B)‖=‖c‖*‖localInclusion n B‖
    simp only [localInclusion_norm,norm_smul])
  norm_triangle := DirectLimit.induction₂ _ (fun n B C => by
    rw [DirectLimit.add_def]
    change ‖localInclusion n (B+C)‖≤‖localInclusion n B‖+‖localInclusion n C‖
    simp only [localInclusion_norm]; exact norm_add_le B C)
  norm_eq_zero_iff := DirectLimit.induction _ (fun n B => by
    change ‖localInclusion n B‖=0 ↔ localInclusion n B=0
    rw [localInclusion_norm,norm_eq_zero]
    exact ⟨fun h => by rw [h,map_zero],fun h => localInclusion_injective n (h.trans (map_zero _).symm)⟩)

instance : NormedAddCommGroup (LocalAlg σ) := NormedAddCommGroup.ofCore limitNormedCore
instance : NormedSpace ℂ (LocalAlg σ) := NormedSpace.ofCore limitNormedCore

instance : NormedRing (LocalAlg σ) where
  __ : Ring (LocalAlg σ) := inferInstance
  __ : NormedAddCommGroup (LocalAlg σ) := inferInstance
  norm_mul_le := DirectLimit.induction₂ _ (fun n B C => by
    rw [DirectLimit.mul_def]
    change ‖localInclusion n (B*C)‖≤‖localInclusion n B‖*‖localInclusion n C‖
    simp only [localInclusion_norm]; exact norm_mul_le B C)

instance : NormedAlgebra ℂ (LocalAlg σ) where
  norm_smul_le c x := (norm_smul c x).le

instance : CStarRing (LocalAlg σ) where
  norm_mul_self_le := DirectLimit.induction _ (fun n B => by
    rw [DirectLimit.star_def,DirectLimit.mul_def]
    change ‖localInclusion n B‖*‖localInclusion n B‖≤‖localInclusion n (star B*B)‖
    simp only [localInclusion_norm]; exact CStarRing.norm_mul_self_le B)

theorem localInclusion_isometry (n : ℕ) : Isometry (localInclusion (σ:=σ) n) :=
  AddMonoidHomClass.isometry_of_norm _ (localInclusion_norm n)

theorem limit_cstar_identity (a : LocalAlg σ) : ‖star a*a‖=‖a‖*‖a‖ := CStarRing.norm_star_mul_self

#print axioms limit_cstar_identity
#print axioms transition_trans
#print axioms transition_norm
#print axioms localInclusion_injective
#print axioms localInclusion_compatible
#print axioms limitNormedCore
#print axioms localInclusion_isometry
end B22Continuation.MPSLocalAlgebraicLimit
