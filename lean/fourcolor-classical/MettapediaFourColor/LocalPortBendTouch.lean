import MettapediaFourColor.LocalPortBendFlank

/-!
# Terminals seen by a heptagon exchange have the same colour

Work on the triple blocked before the exchange. One common
neighbour w of x and y has its bit. It reaches a terminal along a
path present in both partitions. A terminal seeing y is connected
to w after the exchange, hence is that very terminal. The path
transports equality of their colours back to the first partition.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}
variable {v : Fin 7 → W} {j' : Fin 3}

theorem bridge (h : Swap H z a b c x y) (wheel : Wheel H x v) (zero : v 0 = y) :
    ∃ w, H.Adj x w ∧ H.Adj y w ∧ b w = code a := by
  have ne (i : Fin 7) (e : i ≠ 0) : v i ≠ y := by
    rw [← zero]
    exact wheel.inj.ne e
  have alt (i : Fin 7) (i0 : i ≠ 0) (i6 : i ≠ 6) : b (v i) ≠ b (v (i+1)) :=
    h.neighbours (wheel.base i) (wheel.base (i+1)) (wheel.next i)
      (ne _ i0) (ne _ ((show ∀ j : Fin 7, j ≠ 6 → j + 1 ≠ 0 by decide) i i6))
  have diff : b (v 1) ≠ b (v 6) :=
    (show ∀ a b c d f g : F2, a ≠ b → b ≠ c → c ≠ d → d ≠ f → f ≠ g →
      a ≠ g by decide +kernel) _ _ _ _ _ _ (alt 1 (by decide) (by decide))
      (alt 2 (by decide) (by decide)) (alt 3 (by decide) (by decide))
      (alt 4 (by decide) (by decide)) (alt 5 (by decide) (by decide))
  by_cases eq : b (v 1) = code a
  · exact ⟨_,wheel.base 1,zero ▸ wheel.next 0,eq⟩
  have other := (bits a _).resolve_left eq
  have last : H.Adj (v 0) (v 6) := (wheel.next 6).symm
  exact ⟨_,wheel.base 6,zero ▸ last,
    (bits a _).resolve_right (fun k => diff (other.trans k.symm))⟩

theorem equal_neighbours (hp : Lift H b p) (e : H.Adj x i) (f : H.Adj x j)
    (a : b x = b i) (c : b x = b j) : p i = p j := by
  have u : (graph H b).Adj x i := ⟨e,a⟩
  have v : (graph H b).Adj x j := ⟨f,c⟩
  rw [← underlying hp] at u v
  exact add_left_cancel (u.2.trans v.2.symm)

def Touch (H : SimpleGraph W) (x y i : W) := H.Adj x i ∨ H.Adj y i

theorem paint (h : Swap H z a b c x y) (disk : Divides H z)
    (wheel : Wheel H x v) (adj : H.Adj x y) (hp : Lift H b p)
    (xw : H.Adj x w) (yw : H.Adj y w) (tag : b w = code a)
    (j : Fin 3) (hit : Touch H x y (ends z a j)) : p (ends z a j) = p w := by
  rcases hit with e | e
  · exact equal_neighbours hp e xw (h.bx.trans (read h.before.2.1 _ _).symm)
      (h.bx.trans tag.symm)
  obtain ⟨r,_,_,all⟩ := triple h.rev disk wheel le_rfl adj
  rw [Bool.not_not] at all
  obtain ⟨l,rfl⟩ := all _ xw tag
  have trace := h.routes disk r all
  obtain ⟨t,path⟩ := trace.route l
  have cw := h.stay _ xw.ne.symm tag
  have ty : (graph H c).Adj (ends z a j) y := ⟨e.symm,(read h.after.2.1 _ _).trans h.cy.symm⟩
  have wt : (graph H c).Adj y (r l) := ⟨yw,h.cy.trans cw.symm⟩
  have jt := even_apart h disk j t ((ty.reachable.trans wt.reachable).trans
    (path.mono inf_le_right).symm)
  obtain ⟨q,hq⟩ := h.after.1
  subst t
  have same := equal_neighbours hq e yw (h.cy.trans (read h.after.2.1 _ _).symm)
    (h.cy.trans cw.symm)
  have both := phase hp hq path
  rw [same] at both
  exact add_right_cancel both

theorem cannot_touch (h : Swap H z a b c x y) (disk : Divides H z)
    (wheel : Wheel H x v) (zero : v 0 = y) (ne : j' ≠ 0)
    (first : Touch H x y (ends z a 0)) (second : Touch H x y (ends z a j')) : False := by
  obtain ⟨w,xw,yw,tag⟩ := bridge h wheel zero
  obtain ⟨p,hp⟩ := h.before.1
  have xy : H.Adj x y := zero ▸ wheel.base 0
  have same := paint h disk wheel xy hp xw yw tag
  exact root h.before _ ne p hp ((same 0 first).trans (same _ second).symm)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
