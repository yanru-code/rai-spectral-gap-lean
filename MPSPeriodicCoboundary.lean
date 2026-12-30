import MPSPeriodicBlockRotation

noncomputable section
open Matrix
set_option maxHeartbeats 120000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicCoboundary
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPeriodicBlockRotation B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPaddingTransport
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSLocalParent
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem periodicSum_sub {r : ℕ} (B C : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : r≤N) :
    periodicSum (B-C) N hN hfit=periodicSum B N hN hfit-periodicSum C N hN hfit := by
  ext u v
  simp only [periodicSum,periodicPlacement,blockWindow,← placementHom_apply,← castHom_apply,
    map_sub,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.sub_apply,Finset.sum_sub_distrib]

theorem periodicSum_sum {r : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ r) (Word σ r) ℂ) (N : ℕ) (hN : 2≤N) (hfit : r≤N) :
    periodicSum (∑ j,B j) N hN hfit=∑ j,periodicSum (B j) N hN hfit := by
  ext u v
  simp only [periodicSum,periodicPlacement,blockWindow_sum,Matrix.sum_apply,Matrix.submatrix_apply]
  exact Finset.sum_comm

theorem periodicSum_cast {r t : ℕ} (e : r=t) (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hfit : t≤N) :
    periodicSum (castMat e B) N hN hfit=periodicSum B N hN (by omega) := by
  cases e
  rfl

/-- Every inner translate has the same literal cyclic operator sum.
The index substitution is the bijection i -> i+j on Fin N. -/
theorem periodicSum_window {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ) (hr : 0<r)
    (k : ℕ) (j : Fin (k+1)) (N : ℕ) (hN : 2≤N) (hfit : r+k≤N) :
    periodicSum (window B k j) N hN hfit=periodicSum B N hN (by omega) := by
  letI : NeZero N := ⟨by omega⟩
  have hj : j.val<N := by have:=j.isLt; omega
  let q : Fin N := ⟨j.val,hj⟩
  have he (i : Fin N) := periodic_internal_window B k j N hN hfit i hj
  unfold periodicSum
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addRight q) (fun i => periodicPlacement B N hN (by omega) i)

/-- Exact OPERATOR cancellation of D*Y=I tensor Y-Y tensor I on the
physical periodic Word(N) space. No trace or Hermitian restriction. -/
theorem periodic_coboundary_zero {r : ℕ} (Y : Matrix (Word σ r) (Word σ r) ℂ) (hr : 0<r)
    (N : ℕ) (hN : 2≤N) (hfit : r+1≤N) :
    periodicSum (embedLeft Y-embedRight Y) N hN hfit=0 := by
  have hL : embedLeft Y=window Y 1 (1 : Fin 2) := rfl
  have hR : embedRight Y=window Y 1 (0 : Fin 2) := rfl
  rw [periodicSum_sub,hL,hR,periodicSum_window Y hr 1 (1 : Fin 2),
    periodicSum_window Y hr 1 (0 : Fin 2),sub_self]

#print axioms periodicSum_sub
#print axioms periodicSum_sum
#print axioms periodicSum_cast
#print axioms periodicSum_window
#print axioms periodic_coboundary_zero
end B22Continuation.MPSPeriodicCoboundary
