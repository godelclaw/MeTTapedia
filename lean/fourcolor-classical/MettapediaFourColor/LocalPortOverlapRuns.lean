import MettapediaFourColor.LocalPortOverlapMove

/-!
# Two runs of three

With boundary bits 110001, try to add 0 to the part containing
234 and 3 to the part containing 501. Each test changes just one
bit of the partition. If both succeed, the two enlarged parts
give the cover. Failure requires an odd path at one of the roots.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


def runs : Fin 6 → F2 := ![1,1,0,0,0,1]

/-- Change which pairs of colours constitute a part. -/
def rename (u : Ink) : Ink := (u.1, u.1 + u.2 + 1)

theorem relabel (ok : Vertex.Proper H p) (e : p ∘ z = meet) :
    Lift H (low (rename ∘ p)) (rename ∘ p) ∧ low (rename ∘ p) ∘ z = runs := by
  refine ⟨⟨fun i j t eq => ok t ((show ∀ u v : Ink, rename u = rename v → u = v
    by decide +kernel) _ _ eq),fun _ => rfl⟩,?_⟩
  change bit (ink 2) ∘ rename ∘ (p ∘ z) = runs
  rw [e]
  decide +kernel

theorem injective (disk : PlanarCuts H z) (no : Stuck H z) (ok : Vertex.Proper H p)
    [Finite W] : Function.Injective z := by
  obtain ⟨l,r,u,v⟩ := both disk no ok
  have sep (a : Bool) : Function.Injective (Bend.ends z a) := by
    cases a
    · exact fun i j h => apart disk.divides v i j (h ▸ Reachable.rfl)
    exact fun i j h => apart disk.divides u i j (h ▸ Reachable.rfl)
  intro i j
  obtain ⟨a,t,rfl⟩ := index_split i
  obtain ⟨d,k,rfl⟩ := index_split j
  intro eq
  have h := (Bend.read u.2.1 a t).symm.trans ((congrArg l eq).trans (Bend.read u.2.1 d k))
  have same := (show ∀ a d : Bool, code a = code d → a = d by decide) _ _ h
  subst d
  rw [sep a eq]

theorem extend_both (inj : Function.Injective z) (e : b ∘ z = runs)
    (l : Viable H (move b (z 0))) (r : Viable H (move b (z 3))) :
    Cover H z (move b (z 0)) (move b (z 3)) := by
  have lab (i : Fin 6) : b (z i) = runs i := congrFun e i
  refine ⟨l,r,?_,?_,?_⟩
  · funext i
    simp only [Function.comp_apply,move,inj.eq_iff,lab]
    fin_cases i <;> decide +kernel
  · funext i
    simp only [Function.comp_apply,move,inj.eq_iff,lab]
    fin_cases i <;> decide +kernel
  intro i
  by_cases a : i = z 0
  · subst i
    left
    simp only [move,ite_true,lab]
    decide +kernel
  by_cases d : i = z 3
  · subst i
    right
    simp only [move,ite_true,lab]
    decide +kernel
  simp only [move,ite_eq_right a,ite_eq_right d]
  exact (show ∀ t : F2, t = 0 ∨ t = 1 by decide +kernel) _

theorem blocked [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (e : b ∘ z = runs) (hp : Lift H b p) : Bar H b (z 0) p ∨ Bar H b (z 3) p := by
  by_contra! h
  have u := extend_both (injective disk no hp.1) e
    ((move_iff hp).mpr h.1) ((move_iff hp).mpr h.2)
  obtain ⟨q,f,d⟩ := restore disk u
  exact no q f d

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
