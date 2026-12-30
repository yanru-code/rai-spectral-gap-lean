import MPSLocalGroundCriterion

noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 40000
namespace B22Continuation.MPSResolventGraphCoreCriterion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A genuine graph-core criterion, stated as a helper only. The density
premise is density of the RESOLVENT RANGE, not norm density of the local
domain. No assertion supplies these premises for the physical generator. -/
theorem graph_core_of_dense_resolvent_range
    (G S : Set (E × E)) (hGS : G⊆S) (lambda : ℂ) (R : E →L[ℂ] E)
    (hR : ∀ p ∈ S,R (lambda • p.1-p.2)=p.1)
    (hdense : Dense ((fun p : E × E => lambda • p.1-p.2) '' G)) :
    S⊆closure G := by
  let J : E × E → E := fun p => lambda • p.1-p.2
  let T : E → E × E := fun y => (R y,lambda • R y-y)
  have hT : Continuous T := R.continuous.prodMk ((continuous_const_smul lambda).comp R.continuous |>.sub continuous_id)
  have hTJ : ∀ p ∈ S,T (J p)=p := by
    intro p hp
    apply Prod.ext
    · exact hR p hp
    · change lambda • R (lambda • p.1-p.2)-(lambda • p.1-p.2)=p.2
      rw [hR p hp]
      abel
  intro p hp
  have hy : J p∈closure (J '' G) := hdense.closure_eq ▸ Set.mem_univ _
  have him : T (J p)∈closure (T '' (J '' G)) :=
    (image_closure_subset_closure_image hT) ⟨J p,hy,rfl⟩
  have hs : T '' (J '' G)⊆G := by
    rintro _ ⟨y,⟨g,hg,rfl⟩,rfl⟩
    rw [hTJ g (hGS hg)]
    exact hg
  rw [hTJ p hp] at him
  exact closure_mono hs him

set_option pp.fullNames true in
#print axioms graph_core_of_dense_resolvent_range
end B22Continuation.MPSResolventGraphCoreCriterion
