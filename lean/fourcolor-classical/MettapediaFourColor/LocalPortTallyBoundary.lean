import MettapediaFourColor.LocalPortTallyJump

/-!
# Even incidence at every vertex
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {X Y : W → Prop} {x i j : W}
variable [G.LocallyFinite] {R : Data G} {z : W → F2}



/-- Count a selected unoriented edge in exactly one of its directions. -/
structure Orient (G : SimpleGraph W) (X : W → Prop) (E : Finset G.Dart) : Prop where
  ends : ∀ d ∈ E, X d.fst ∧ X d.snd
  total : ∀ d : G.Dart, X d.fst → X d.snd → d ∈ E ∨ d.symm ∈ E
  once : ∀ d ∈ E, d.symm ∉ E

variable {E : Finset G.Dart}

def term (R : Data G) (X : W → Prop) (z v : W → F2) (d : G.Dart) :=
  if X d.fst then read R X z d * v d.fst else 0

theorem distribute (t : Triangular R) (s : Sparse G X) (o : Orient G X E)
    (flat : Steady G (fun i => ¬ X i) z) (v : W → F2) (d : G.Dart) :
    (if d ∈ E then jump R z d * v d.fst else 0) +
    (if d.symm ∈ E then jump R z d.symm * v d.fst else 0) =
    term R X z v d + term R X z v (R.vertexRotation.symm d) := by
  rw [flip,term,term,previous_fst]
  by_cases a : X d.fst
  · rw [ite_eq_left a,ite_eq_left a,← add_mul,incident t s flat d a]
    by_cases b : X d.snd
    · rw [ite_eq_left b]
      rcases o.total d a b with h | h
      · rw [ite_eq_left h,ite_eq_right (o.once _ h),add_zero]
      rw [ite_eq_right (show d ∉ E from fun c => o.once d c h),ite_eq_left h,zero_add]
    rw [ite_eq_right b,zero_mul,ite_eq_right (show d ∉ E from fun c => b (o.ends _ c).2),
      ite_eq_right (show d.symm ∉ E from fun c => b (o.ends _ c).1),zero_add]
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right (show d ∉ E from fun c => a (o.ends _ c).1),
    ite_eq_right (show d.symm ∉ E from fun c => a (o.ends _ c).2)]

theorem orthogonal [Finite W] (t : Triangular R) (s : Sparse G X) (o : Orient G X E)
    (flat : Steady G (fun i => ¬ X i) z) (v : W → F2) :
    ∑ d ∈ E, jump R z d * (v d.fst + v d.snd) = 0 := by
  let _ := Fintype.ofFinite W
  let rev : Equiv.Perm G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  let g : G.Dart → F2 := fun d => if d ∈ E then jump R z d * v d.snd else 0
  have eq : Finset.univ.filter (fun d => d ∈ E) = E := by ext; simp
  simp only [mul_add,Finset.sum_add_distrib]
  conv_lhs => lhs; rw [← eq,Finset.sum_filter]
  conv_lhs => rhs; rw [← eq,Finset.sum_filter]
  rw [← Equiv.sum_comp rev g,← Finset.sum_add_distrib]
  have atd (d : G.Dart) :
      (if d ∈ E then jump R z d * v d.fst else 0) + g (rev d) =
      term R X z v d + term R X z v (R.vertexRotation.symm d) :=
    distribute t s o flat v d
  simp_rw [atd]
  rw [Finset.sum_add_distrib,Equiv.sum_comp]
  exact (show ∀ x : F2, x+x=0 by decide) _

end
end FourColor.Augment.Local.Port.Vertex.Tally
