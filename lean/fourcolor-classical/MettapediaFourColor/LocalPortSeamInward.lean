import MettapediaFourColor.LocalPortSeamAlign

/-!
# Paths avoiding the terminal components

The same two complete lifts work for all the directed paths. Delete
every vertex reached from the six terminals by edges belonging to
both low graphs. No directed requirement can use a deleted vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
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

abbrev Inward (H : SimpleGraph W) (z : Fin 6 → W) (b c : W → F2) :=
  SimpleGraph.fromRel (fun i j => H.Adj i j ∧
    ¬ Anchored H z b c i ∧ ¬ Anchored H z b c j)

theorem change_free (l : Tight H z b c) (dx : b x ≠ c x) : ¬ Anchored H z b c x := by
  rintro ⟨i,path⟩
  exact dx ((mono (path.mono inf_le_left)).symm.trans
    ((same_rim l.left.2.1 l.right.2.1 i).trans (mono (path.mono inf_le_right))))

theorem inward (l : Tight H z b c) (disk : Divides H z)
    (dx : b x ≠ c x) (dy : b y ≠ c y) : (Inward H z b c).Reachable x y := by
  obtain ⟨p,q,hp,hq,eq⟩ := together l disk
  have route := force l hp hq dx dy
  rw [reachable_iff_reflTransGen]
  clear dy
  induction route with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨u,v⟩ := missed hp.1 hq.1 e
    exact ih.tail ⟨e.1.ne,.inl ⟨e.1,fun t => u (eq _ t),fun t => v (eq _ t)⟩⟩

theorem flip_tight (l : Tight H z b c) (hp : Lift H b p) (hq : Lift H c q)
    (dx : b x ≠ c x) (dy : b y ≠ c y) : Route H q p x y := by
  have path := force l hp hq dy dx
  clear dx dy
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact Relation.ReflTransGen.head ⟨e.1.symm,e.2.symm⟩ ih


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
