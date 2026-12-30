import MPSWhitenedGroundProjection
import MPSPhysicalBufferAnnihilation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSDisjointPadding
open B22Continuation.MPSWhitenedGroundProjection B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWhiteningPullback B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSRightBufferBound
open B22Continuation.MPSTensorBlockPlacement
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def tripleSplit (ell k : ℕ) : Word σ (ell+(k+ell)) ≃ ((Word σ ell×Word σ k)×Word σ ell) :=
  ((Fin.appendEquiv ell (k+ell)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv k ell).symm)).trans (Equiv.prodAssoc _ _ _).symm

def oldU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (ell k : ℕ) :=
  (((actualU A rho ell ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ actualU A rho ell).submatrix
    (tripleSplit ell k) id)

def oldV (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (ell k : ℕ) :=
  (((leftInverse (actualU A rho ell) ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ
    leftInverse (actualU A rho ell)).submatrix id (tripleSplit ell k))

theorem oldVU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ell k : ℕ) (hs : wordSpan A ell=⊤) : oldV A rho ell k*oldU A rho ell k=1 := by
  have hLU := leftInverse_mul _ (actualU_injective A rho hrho ell hs)
  dsimp [oldU,oldV]
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hLU,
    Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_kronecker_one]
  rfl

theorem oldUV (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (ell k : ℕ) (hs : wordSpan A ell=⊤) :
    oldU A rho ell k*oldV A rho ell k=
      (((groundProjection A ell ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ groundProjection A ell).submatrix
        (tripleSplit ell k) (tripleSplit ell k)) := by
  dsimp [oldU,oldV]
  rw [← Matrix.submatrix_mul _ _ (tripleSplit ell k) id (tripleSplit ell k) Function.bijective_id,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    actualU_projector A rho hrho ell hs,Matrix.one_mul]


theorem tail_pair (ell k : ℕ) (u v : Word σ (ell+(k+ell))) :
    segmentWord ell (k+ell) (by omega) u=segmentWord ell (k+ell) (by omega) v ↔
      ((tripleSplit ell k u).1.2,(tripleSplit ell k u).2)=
      ((tripleSplit ell k v).1.2,(tripleSplit ell k v).2) := by
  change _ ↔ (Fin.appendEquiv k ell).symm (segmentWord ell (k+ell) (by omega) u)=
    (Fin.appendEquiv k ell).symm (segmentWord ell (k+ell) (by omega) v)
  exact ⟨congrArg _,fun hh => (Fin.appendEquiv k ell).symm.injective hh⟩

theorem head_pair (ell k : ℕ) (u v : Word σ (ell+(k+ell))) :
    takeWord (k+ell) (by omega) u=takeWord (k+ell) (by omega) v ↔
      (tripleSplit ell k u).1=(tripleSplit ell k v).1 := by
  constructor
  · intro hh
    apply Prod.ext
    · funext i
      exact congrFun hh ⟨i.val,by omega⟩
    · funext i
      exact congrFun hh ⟨ell+i.val,by omega⟩
  · intro hh
    funext i
    by_cases hi : i.val<ell
    · exact congrFun (congrArg Prod.fst hh) ⟨i.val,hi⟩
    · have hc := congrFun (congrArg Prod.snd hh) ⟨i.val-ell,by omega⟩
      change u ⟨ell+(i.val-ell),_⟩=v ⟨ell+(i.val-ell),_⟩ at hc
      change u ⟨i.val,by omega⟩=v ⟨i.val,by omega⟩
      have hi' : ell+(i.val-ell)=i.val := by omega
      simpa only [hi'] using hc

theorem last_part (ell k : ℕ) (u : Word σ (ell+(k+ell))) :
    segmentWord (k+ell) ell (by omega) u=(tripleSplit ell k u).2 := by
  funext i
  apply congrArg u
  apply Fin.ext
  change k+ell+i.val=ell+(k+i.val)
  omega

theorem rightPad_triple_entry (ell k : ℕ) (B : Matrix (Word σ ell) (Word σ ell) ℂ) (u v : Word σ (ell+(k+ell))) :
    rightPad B (k+ell) u v=
      if ((tripleSplit ell k u).1.2,(tripleSplit ell k u).2)=
          ((tripleSplit ell k v).1.2,(tripleSplit ell k v).2)
      then B (tripleSplit ell k u).1.1 (tripleSplit ell k v).1.1 else 0 := by
  rw [rightPad_entry]
  simp only [tail_pair]
  rfl

theorem leftPad_triple_entry (ell k : ℕ) (B : Matrix (Word σ ell) (Word σ ell) ℂ) (u v : Word σ (ell+(k+ell))) :
    leftPad B (k+ell) u v=
      if (tripleSplit ell k u).1=(tripleSplit ell k v).1
      then B (tripleSplit ell k u).2 (tripleSplit ell k v).2 else 0 := by
  rw [leftPad_entry]
  simp only [head_pair,last_part]

/-- Exact coordinate formula for both disjoint physical end ground spaces. -/
theorem physical_filter_factor (A : σ → Matrix b b ℂ) (ell k : ℕ) :
    rightPad (groundProjection A ell) (k+ell)*leftPad (groundProjection A ell) (k+ell)=
      (((groundProjection A ell ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ groundProjection A ell).submatrix
        (tripleSplit ell k) (tripleSplit ell k)) := by
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [rightPad_triple_entry,leftPad_triple_entry]
  rw [← (tripleSplit ell k).symm.sum_comp]
  by_cases hc : (tripleSplit ell k u).1.2=(tripleSplit ell k v).1.2
  · simp [Fintype.sum_prod_type,Prod.mk.injEq,ite_and,apply_ite,
      Matrix.kronecker_apply,Matrix.one_apply,hc]
  · simp [Fintype.sum_prod_type,Prod.mk.injEq,ite_and,apply_ite,
      Matrix.kronecker_apply,Matrix.one_apply,hc]

#print axioms tail_pair
#print axioms head_pair
#print axioms last_part
#print axioms rightPad_triple_entry
#print axioms leftPad_triple_entry
#print axioms oldVU
#print axioms oldUV
#print axioms physical_filter_factor
end B22Continuation.MPSTwoBufferWhitening
