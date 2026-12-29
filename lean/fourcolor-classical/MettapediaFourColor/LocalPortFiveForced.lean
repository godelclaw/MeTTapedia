import MettapediaFourColor.LocalPortFiveEnds

/-!
# The centre between equal flanks cannot change colour

If a pentagonal hole is permanently saturated and the colours on
either side of one spoke agree, the tip of that spoke is forced. It
has to see all three other colours in the graph still present.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t : Finset W} {z : W → Fin 5 → W} {x h : W} {p q : W → Ink}

theorem recolour [DecidableEq W] {a : Ink} (free : ∀ ⦃v⦄, G.Adj h v → p v ≠ a) :
    Vertex.Route G p (Function.update p h a) := by
  by_cases eq : a = p h
  · rw [eq,Function.update_eq_self]
    exact .refl
  let c := p h + a
  have n : c ≠ 0 := fun l => eq ((ink_zero _ _).mp l).symm
  refine Relation.ReflTransGen.single ⟨c,n,h,?_⟩
  funext i
  by_cases e : i = h
  · subst i
    rw [Function.update_self,Vertex.flip,ite_eq_left Reachable.rfl]
    exact (show ∀ x y : Ink, y = x + (x+y) by decide +kernel) _ _
  rw [Function.update_of_ne e,Vertex.flip,ite_eq_right]
  intro walk
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact e rfl
  | tail _ l ih =>
    rename_i j k _
    have same : j = h := of_not_not ih
    subst j
    exact free l.1 (add_left_cancel l.2)

private theorem pinned : ∀ a b c d e : Ink,
    Full ![a,b,a,c,d] → Full ![a,e,a,c,d] → b = e := by
  decide +kernel

theorem fixed_tip [DecidableEq W] (l : Fin 5 → W) (inj : Function.Injective l)
    (tie : q (l 0) = q (l 2)) (first : Full (q ∘ l)) {a : Ink}
    (after : Full (Function.update q (l 1) a ∘ l)) : q (l 1) = a := by
  apply pinned (q (l 0)) _ (q (l 3)) (q (l 4))
  · have eq : ![q (l 0),q (l 1),q (l 0),q (l 3),q (l 4)] = q ∘ l := by
      funext i
      fin_cases i
      exacts [rfl,rfl,tie,rfl,rfl]
    rwa [eq]
  · have eq : ![q (l 0),a,q (l 0),q (l 3),q (l 4)] =
        Function.update q (l 1) a ∘ l := by
      funext i
      fin_cases i <;> simp [Function.update,inj.eq_iff,tie]
    rwa [eq]

variable [DecidableEq W]

theorem Family.blocked (f : Family R t z) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (dead : ¬Fill G t p) (x) (hx : x ∈ t) (w : Vertex.Route (erase G (· ∈ t)) p q) :
    Full (q ∘ z x) := by
  by_contra miss
  obtain ⟨r,u,b⟩ := f.put hx (Vertex.route_proper ok w) miss
  exact dead ⟨x,hx,r,w.trans u,b⟩

theorem Family.forced (f : Family R t z) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (dead : ¬Fill G t p) (x) (hx : x ∈ t) (w : Vertex.Route (erase G (· ∈ t)) p q)
    (tie : q (z x 0) = q (z x 2)) (a : Ink) (ne : a ≠ q (z x 1)) :
    ∃ v, (erase G (· ∈ t)).Adj (z x 1) v ∧ q v = a := by
  by_contra! h
  have move := recolour (G := erase G (· ∈ t)) (h := z x 1) (a := a)
    (p := q) (fun _ e => h _ e)
  exact ne (fixed_tip (z x) (f.rim x hx).dist tie (f.blocked ok dead x hx w)
    (f.blocked ok dead x hx (w.trans move))).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
