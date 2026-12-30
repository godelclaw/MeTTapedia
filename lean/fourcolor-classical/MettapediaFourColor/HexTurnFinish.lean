import MettapediaFourColor.HexTurnProcess

/-!
# Exact factorisation for arbitrary triangle-free sets of pentagons
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

theorem HalfField.complete (a : HalfField G r 0) (b : HalfField G r 1) :
    ∃ p, Proper G p ∧ ∀ x, (p x).1 = r x := by
  obtain ⟨p,hp⟩ := a.shades
  obtain ⟨q,hq⟩ := b.shades
  refine ⟨fun x => (r x, if r x = 0 then p x else q x),?_,fun _ => rfl⟩
  intro x y e eq
  have v : r x = r y := congrArg Prod.fst eq
  have w : (if r x = 0 then p x else q x) = (if r y = 0 then p y else q y) :=
    congrArg Prod.snd eq
  rcases one_of_two zero_ne_one (r x) with u|u
  · exact hp e u (v.symm.trans u) (by simpa only [← v,ite_eq_left u] using w)
  have n : r x ≠ 0 := fun j => one_ne_zero (u.symm.trans j)
  exact hq e u (v.symm.trans u) (by simpa only [← v,ite_eq_right n] using w)

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (disks : DiskCuts R)
include geo disks

theorem Wires.finish (h : Wires G l r) (s : HalfField G l 0) (best : Nearest G l r) :
    HalfField G r 0 := by
  let _ := Fintype.ofFinite V
  obtain ⟨_,p⟩ := s.shades
  obtain ⟨q,a,b⟩ := h.process geo disks best p Finset.univ
  have alt : AlternatingOn G l r r := fun _ _ dx dy e => h.stripe geo dx dy e
  obtain ⟨v,hv,_⟩ := fill_shades a (fun _ _ => rfl) alt (fun x => b x (Finset.mem_univ _))
  exact ⟨h.t,v,hv⟩

/-- Two half fields differing only on a triangle-free set of
degree-five vertices suffice. Every original agreement survives.
There need be no bound on how many changes are connected. -/
theorem merge_paths (a : HalfField G l 0) (b : HalfField G r 1)
    (five : ∀ x, Mark l r x → G.degree x = 5) (no : NoTriple G (Mark l r)) :
    Reserved G (Mark l r) l := by
  obtain ⟨w,best,sub⟩ := nearest l b
  have h : Wires G l w :=
    ⟨a.1,best.1.1,fun x d => five x (sub _ d),
      fun _ _ _ u v z => no (sub _ u) (sub _ v) (sub _ z)⟩
  obtain ⟨p,hp,eq⟩ := (h.finish geo disks a best).complete best.1
  refine ⟨p,hp,?_⟩
  intro x off
  exact (eq x).trans (Eq.symm (Classical.byContradiction fun n => off (sub x n)))

/-- The two projected extension problems suffice on any such set.
The exterior palette bits may be prescribed arbitrarily. -/
theorem halves_paths {D : V → Prop}
    (five : ∀ x, D x → G.degree x = 5) (no : NoTriple G D) :
    Reserved G D l ↔ HalfExtension G D l 0 ∧ HalfExtension G D l 1 := by
  refine ⟨fun h => ⟨h.half _,h.half _⟩,?_⟩
  rintro ⟨⟨u,eu,a⟩,v,ev,b⟩
  have sub (x) (dx : Mark u v x) : D x :=
    Classical.byContradiction fun n => dx ((eu x n).symm.trans (ev x n))
  obtain ⟨p,hp,e⟩ := merge_paths geo disks a b (fun x t => five x (sub x t))
    (fun _ _ _ i j k => no (sub _ i) (sub _ j) (sub _ k))
  exact ⟨p,hp,fun x w => (e x (fun d => w (sub _ d))).trans (eu x w).symm⟩

end
end FourColor.HexTurn
