import MettapediaFourColor.LocalPortTallySphere

/-!
# The exact multiplicity of one physical edge assignment
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

open Binary
variable {y : W} {v : Fin 6 → W} {u : W → Ink}


theorem single_outside (r : PairPatch G x y v) (con : G.Connected)
    (flat : Flat (away2 G x y) u) (ix : i ≠ x) (iy : i ≠ y) : u i = u (v 0) := by
  have t (j) : u (v j) = u (v 0) := by
    have e0 : u (v 0) = u (v 1) := flat (r.ring 0)
    have e1 : u (v 1) = u (v 2) := flat (r.ring 1)
    have e2 : u (v 2) = u (v 3) := flat (r.ring 2)
    have e3 : u (v 3) = u (v 4) := flat (r.ring 3)
    have e4 : u (v 4) = u (v 5) := flat (r.ring 4)
    fin_cases j
    · rfl
    · exact e0.symm
    · exact e1.symm.trans e0.symm
    · exact e2.symm.trans (e1.symm.trans e0.symm)
    · exact e3.symm.trans (e2.symm.trans (e1.symm.trans e0.symm))
    exact e4.symm.trans (e3.symm.trans (e2.symm.trans (e1.symm.trans e0.symm)))
  have road := con x i
  rw [reachable_iff_reflTransGen] at road
  induction road with
  | refl => exact (ix rfl).elim
  | @tail j i _ edge ih =>
    by_contra n
    have f (k) : u i ≠ (u ∘ v) k := fun e => n (e.trans (t k))
    by_cases h : j = x
    · subst j
      exact (r.first u (u i)).mpr ⟨f 0,f 1,f 2,f 3⟩ i ⟨r.edge.ne,iy,edge⟩ rfl
    by_cases k : j = y
    · subst j
      exact (r.second u (u i)).mpr ⟨f 3,f 4,f 5,f 0⟩ i ⟨r.edge.ne.symm,ix,edge⟩ rfl
    exact n ((flat ⟨ix,h,iy,k,edge.symm⟩).trans (ih h k))

def pad (x y : W) (u : Ink × Ink × Ink) (j : W) :=
  if j = x then u.1 else if j = y then u.2.1 else u.2.2

theorem gaps [Fintype W] (r : PairPatch G x y v) (con : G.Connected) :
    (levels (away2 G x y)).card = 64 := by
  rw [← show (Finset.univ : Finset (Ink × Ink × Ink)).card = 64 by rw [Finset.card_univ]; decide]
  symm
  refine Finset.card_bij (fun u _ => pad x y u) ?_ ?_ ?_
  · intro u _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i j ij
    simp [pad,ij.1,ij.2.1,ij.2.2.1,ij.2.2.2.1]
  · intro u _ w _ h
    have a := congrFun h x
    have b := congrFun h y
    have c := congrFun h (v 0)
    simp only [pad,ite_true,ite_eq_right r.edge.ne.symm,ite_eq_right (r.free 0).1,
      ite_eq_right (r.free 0).2] at a b c
    exact Prod.ext a (Prod.ext b c)
  intro u h
  have f := (Finset.mem_filter.mp h).2
  refine ⟨(u x,u y,u (v 0)),Finset.mem_univ _,?_⟩
  funext i
  by_cases a : i = x
  · simp [pad,a]
  by_cases b : i = y
  · simp [pad,b,r.edge.ne.symm]
  rw [pad,ite_eq_right a,ite_eq_right b]
  exact (single_outside r con f a b).symm

end
end FourColor.Augment.Local.Port.Vertex.Tally
