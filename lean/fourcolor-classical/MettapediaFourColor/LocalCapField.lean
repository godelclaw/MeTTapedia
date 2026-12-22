import MettapediaFourColor.LocalCapEnds

/-!
# Closing an exterior path along the inner rail

Send one nonzero colour down the exterior path and back along the
boundary. Conservation makes this a closed field. Only its endpoint
ports carry that colour. Every other exterior component sees zero
across all its edges, and also across every edge at an internal vertex.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G F H A : SimpleGraph V} {x y u v i j : V}
  [DecidableRel G.Adj]

theorem through_end (g : Geometry G) {f : Sym2 V → Ink} {a : Ink}
    (t : Thread G A i j a f) (ne : i ≠ j) (e : A.Adj i v)
    (endpt : ∃! k, A.Adj i k) (s : A ≤ G) :
    f s(i,v) = a := by
  obtain ⟨b,c,h,l,vb,vc,bc⟩ := arms g (s e)
  have cut (w : V) (nw : v ≠ w) : f s(i,w) = 0 :=
    (t.support i w).resolve_right (fun k => nw (endpt.unique e k.2.1))
  have p := t.ends i v b c (s e) h l vb vc bc
  simpa [cut b vb,cut c vc,pin,ne] using p

structure Circuit (G A : SimpleGraph V) (i : V) (f : Sym2 V → Ink) : Prop where
  closed : Boundary G f 0
  signal : ∀ v, A.Adj i v → f s(i,v) ≠ 0
  still : ∀ u v, ¬A.Reachable i u → A.Adj u v → f s(u,v) = 0
  quiet : ∀ u v w, ¬A.Reachable i u → A.Adj u v → A.Adj u w → v ≠ w →
    ∀ b, f s(u,b) = 0

/-- Only the common rail component matters for the return. -/
theorem circuit (g : Geometry G) (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (port : Port G F x y i)
    (rail : (G \ F).Reachable y i) (other : (G \ F).Reachable y j)
    (ne : i ≠ j) (path : (exterior G F H x y).Reachable i j) :
    ∃ f, Circuit G (exterior G F H x y) i f := by
  let A := exterior G F H x y
  let a : Ink := (0,1)
  have sub : A ≤ G := fun _ _ h => h.1.1
  have endpt := (leaf_port g p apart i).mpr port
  obtain ⟨w,t⟩ := thread_of_reachable g sub a path
  obtain ⟨b,r⟩ := thread_of_reachable g (H := G \ F) (fun _ _ h => h.1) a
    (rail.symm.trans other)
  have off (u v : V) (e : A.Adj u v) : b s(u,v) = 0 := by
    refine (r.support u v).resolve_right (fun h => ?_)
    exact (e.2.2.resolve_left h.2.1.2).1 (.inr (rail.trans h.2.2))
  have unused (u v : V) (n : ¬A.Reachable i u) : w s(u,v) = 0 :=
    (t.support u v).resolve_right fun h => n h.2.2
  refine ⟨w+b,?_,?_,?_,?_⟩
  · have l := t.ends.add r.ends
    have d : pin i a + pin j a + (pin i a + pin j a) = 0 := funext fun _ => ink_twice _
    rwa [d] at l
  · intro v e
    rw [Pi.add_apply,through_end g t ne e endpt sub,off _ _ e,add_zero]
    decide +kernel
  · intro u v n e
    rw [Pi.add_apply,unused _ _ n,off _ _ e,add_zero]
  intro u v d n e h k m
  have out : ¬either G F x y u := fun onCap =>
    k (p.first.unique (e.2.2.resolve_right fun z => z.1 onCap)
      (h.2.2.resolve_right fun z => z.1 onCap))
  have zero := (r.support u m).resolve_right fun z => out (.inr (rail.trans z.2.2))
  rw [Pi.add_apply,unused _ _ n,zero,add_zero]

end
end FourColor.Augment.Local.Cap
