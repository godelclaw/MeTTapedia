import MettapediaFourColor.LocalPortBendCorner

/-!
# Where the two triples attach

Each of the three terminals of one parity reaches its own
neighbour of x, along paths common to both partitions. Looking
back from the other partition gives the other three neighbours.
The two available neighbours of k on the s,t side are separated.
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

variable {u m o l : W}

theorem Swap.routes (disk : Divides H z) (h : Swap H z a b c x y)
    (v : Fin 3 → W) (cover : ∀ i, H.Adj x i → b i = code a → ∃ j, v j = i) :
    Arms H b c (ends z a) v := by
  have split := apart disk h.after
  rw [Bool.not_not] at split
  apply arms (x := x) (span h.before) split
  · intro i
    rw [h.bx,read h.before.2.1,read h.after.2.1]
    exact ⟨rfl,rfl⟩
  · intro i e ne
    exact (h.stay _ ne (e.trans h.bx)).trans h.bx.symm
  exact fun i e same => cover i e (same.trans h.bx)

variable (g : Corner H z x y k s u m o w t l)
  (h : Swap H z a b c x y) (f : Colours a b c k s u m o w t)

include g h f in
theorem incoming (disk : Divides H z) :
    Arms H b c (ends z a) ![s,m,w] := by
  apply h.routes disk
  intro i e tag
  rcases g.atX i e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (distinct a (tag.symm.trans h.by')).elim
  · exact (distinct a (tag.symm.trans f.k1)).elim
  · exact ⟨0,rfl⟩
  · exact (distinct a (tag.symm.trans f.u1)).elim
  · exact ⟨1,rfl⟩
  · exact (distinct a (tag.symm.trans f.o1)).elim
  exact ⟨2,rfl⟩

include g h f in
theorem outgoing (disk : Divides H z) :
    Arms H c b (ends z (!a)) ![k,u,o] := by
  apply h.rev.routes disk
  intro i e tag
  rcases g.atX i e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (distinct a (h.cy.symm.trans tag)).elim
  · exact ⟨0,rfl⟩
  · exact (distinct a (f.s2.symm.trans tag)).elim
  · exact ⟨1,rfl⟩
  · exact (distinct a (f.m2.symm.trans tag)).elim
  · exact ⟨2,rfl⟩
  exact (distinct a (f.w2.symm.trans tag)).elim

include g h f in
theorem gap (disk : Divides H z) : ¬ (graph H c).Reachable s t := by
  intro path
  have ty : (graph H c).Adj t y := ⟨g.yt.symm,f.t2.trans h.cy.symm⟩
  have yw : (graph H c).Adj y w := ⟨g.wy.symm,h.cy.trans f.w2.symm⟩
  exact (show (0 : Fin 3) ≠ 2 by decide) ((incoming g h f disk).separate 0 2
    ((path.trans ty.reachable).trans yw.reachable))

include g h f in
theorem far (disk : Divides H z) : c l = code (!a) := by
  apply (bits a _).resolve_left
  intro tag
  have sl : (graph H c).Adj s l := ⟨g.sl,f.s2.trans tag.symm⟩
  have lt : (graph H c).Adj l t := ⟨g.lt,tag.trans f.t2.symm⟩
  exact gap g h f disk (sl.reachable.trans lt.reachable)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
