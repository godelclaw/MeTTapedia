import MettapediaFourColor.LocalPortPersistPack

/-!
# The first vacancy on an arbitrary Kempe route
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

def Exit (G : SimpleGraph W) (x : W) (N : Finset W) (p : W → Ink) :=
  ∃ k q r d m, Walk G x N p k q ∧ Round (Hole G x) q r d ∧ ∀ i ∈ N, r i ≠ m

theorem first_exit (ok : Vertex.Proper (Hole G x) p) (h : Saturated N p)
    (path : Vertex.Route (Hole G x) p q) :
    (∃ k, Walk G x N p k q) ∨ Exit G x N p := by
  induction path with
  | refl => exact .inl ⟨0,.start ok h⟩
  | @tail a b _ step ih =>
    rcases ih with ⟨k,w⟩|done
    · obtain ⟨d,nz,i,rfl⟩ := step
      have t := Round.single (x := i) (target w).1 nz
      by_cases good : Saturated N (Vertex.flip (Hole G x) a d i)
      · exact .inl ⟨k+1,.next w t good⟩
      unfold Saturated at good
      push Not at good
      obtain ⟨m,hm⟩ := good
      exact .inr ⟨k,_,_,_,m,w,t,hm⟩
    exact .inr done

theorem exit_iff [Finite W] (ok : Vertex.Proper (Hole G x) p)
    (h : Saturated N p) : Exit G x N p ↔
      ∃ q, Vertex.Route (Hole G x) p q ∧ ¬ Saturated N q := by
  constructor
  · rintro ⟨k,a,b,d,v,w,t,no⟩
    have path : Vertex.Route (Hole G x) p a := by
      clear no t
      induction w with
      | start => exact .refl
      | next _ u _ ih => exact ih.trans u.route
    refine ⟨b,path.trans t.route,fun sat => ?_⟩
    obtain ⟨z,hz,eq⟩ := sat v
    exact no z hz eq
  rintro ⟨q,path,bad⟩
  exact (first_exit ok h path).resolve_left fun ⟨_,w⟩ => bad (target w).2

theorem mark (ring : Ring G x N) (ok : Vertex.Proper (Hole G x) p)
    (mem : y ∈ choices N p) : Moment.Defect G x y (put x p (p y)) := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp mem
  have ne := ((ring y).mp a).ne
  refine ⟨by simp [put,ne.symm],?_⟩
  intro i j e eq
  by_contra! h
  exact at_spoke ring ok b (show (Spoke G x y).Adj i j from
    ⟨e,fun l r => h.1 l r,fun l r => h.2 r l⟩) eq

end
end FourColor.Augment.Local.Port.Dual.Persist
