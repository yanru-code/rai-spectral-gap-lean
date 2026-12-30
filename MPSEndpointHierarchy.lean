import MPSRawMPSLevelEquivalence

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace B22Continuation.MPSEndpointHierarchy
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSPeriodicPolynomialGeometry B22Continuation.MPSPeriodicOBCRestriction
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPaddingTransport
open B22Continuation.MPSBufferProjectionAlgebra
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

def endpointJ (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :=
  cutoffJ h n hn+
    (physicalWindow h n (by omega) 0*physicalWindow h n (by omega) ⟨n-2,by omega⟩+
     physicalWindow h n (by omega) ⟨n-2,by omega⟩*physicalWindow h n (by omega) 0)

def endpointSlack (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n)
    (delta : ℝ) (Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ) :=
  endpointJ h n hn-(delta : ℂ) • physicalWindow h n (by omega) 0+
    castMat (show (n-1)+1=n by omega) (embedLeft Y-embedRight Y)

def endpointValues (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) : Set ℝ :=
  {delta | ∃ Y : Matrix (Word σ (n-1)) (Word σ (n-1)) ℂ,Y.IsHermitian ∧ (endpointSlack h n hn delta Y).PosSemidef}

def endpointOptimum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) : ℝ :=
  sSup (endpointValues h n hn)

theorem endpoint_extra_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 4≤n) : (endpointJ h n hn-cutoffJ h n hn).PosSemidef := by
  letI : NeZero n := ⟨by omega⟩
  have hp := separated_periodic_product_psd h hh n (by omega) (n-2) (by omega) (by omega) 0
  have hfirst : periodicBond h n (by omega) (0 : Fin n)=physicalWindow h n (by omega) 0 :=
    periodicBond_eq_window h n (by omega) 0
  have hlast : periodicBond h n (by omega) ⟨n-2,by omega⟩=physicalWindow h n (by omega) ⟨n-2,by omega⟩ :=
    periodicBond_eq_window h n (by omega) ⟨n-2,by omega⟩
  rw [zero_add,hfirst,hlast] at hp
  have hcomm : physicalWindow h n (by omega) ⟨n-2,by omega⟩*physicalWindow h n (by omega) 0=
      physicalWindow h n (by omega) 0*physicalWindow h n (by omega) ⟨n-2,by omega⟩ := by
    simpa only [Matrix.conjTranspose_mul,(physicalWindow_psd h hh n (by omega) 0).isHermitian.eq,
      (physicalWindow_psd h hh n (by omega) ⟨n-2,by omega⟩).isHermitian.eq] using hp.isHermitian.eq
  simpa only [endpointJ,add_sub_cancel_left,hcomm] using hp.add hp

theorem cutoff_endpoint_padding (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 4≤n) :
    cutoffJ h (n+1) (by omega)=embedRight (endpointJ h n hn) := by
  have hprefix (j : Fin (n-2+1)) : rightHom n (physicalWindow h n (by omega) j)=
      physicalWindow h (n+1) (by omega) ⟨j.val,by have:=j.isLt;omega⟩ :=
    physicalWindow_prefix_pad h n 1 (by omega) j
  have hsplit (f : Fin ((n+1)-3) → Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
      (∑ j,f j)=(∑ j : Fin (n-3),f ⟨j.val,by have:=j.isLt;omega⟩)+f ⟨n-3,by omega⟩ := by
    let e := finCongr (show (n-3)+1=(n+1)-3 by omega)
    calc
      _=(∑ j : Fin ((n-3)+1),f (e j)) := (e.sum_comp f).symm
      _=(∑ j : Fin (n-3),f (e j.castSucc))+f (e (Fin.last (n-3))) := Fin.sum_univ_castSucc _
      _=_ := rfl
  change cutoffJ h (n+1) (by omega)=rightHom n (endpointJ h n hn)
  dsimp only [endpointJ,cutoffJ]
  simp only [map_add,map_mul,map_sum,hprefix]
  rw [hsplit]
  have hi : n-3+1=n-2 := by omega
  simp only [Fin.val_mk,Fin.val_zero,hi,add_assoc]
  rfl

theorem endpoint_certificate_padding (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ) :
    conservativeSlack h (n+2) (by omega) delta (embedRight Y)=
      embedRight (endpointSlack h (n+1) (by omega) delta Y) := by
  change cutoffJ h (n+2) (by omega)-(delta : ℂ) • physicalWindow h (n+2) (by omega) 0+
      (embedLeft (embedRight Y)-embedRight (embedRight Y))=
    rightHom (n+1) (endpointJ h (n+1) (by omega)-(delta : ℂ) • physicalWindow h (n+1) (by omega) 0+
      (embedLeft Y-embedRight Y))
  rw [map_add,map_sub,map_smul,map_sub,cutoff_endpoint_padding h (n+1) (by omega)]
  have hp : rightHom (n+1) (physicalWindow h (n+1) (by omega) 0)=physicalWindow h (n+2) (by omega) 0 :=
    physicalWindow_prefix_pad h (n+1) 1 (by omega) 0
  rw [hp]
  change _+(embedLeft (embedRight Y)-embedRight (embedRight Y))=
    _+(embedRight (embedLeft Y)-embedRight (embedRight Y))
  rw [embed_commute] <;> rfl

#print axioms endpoint_extra_psd
#print axioms cutoff_endpoint_padding
#print axioms endpoint_certificate_padding
end B22Continuation.MPSEndpointHierarchy
