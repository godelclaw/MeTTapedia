import MettapediaFourColor.LocalPortShoreTight

/-!
# All optimal choices respect the same cut
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

theorem Tight.other (t : Tight G p a R) : Tight G p (a+1) Rᶜ := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i n
    rw [Finset.mem_compl,t.1.fixed i n]
    exact (show ∀ x y : F2, x ≠ y ↔ x = y+1 by decide +kernel) _ _
  · intro i j e u v
    have r := Finset.notMem_compl.mp v
    have f := Finset.mem_compl.mp u
    have z := t.1.out j i e.symm r f
    have k := t.1.crossing j i e.symm r f
    exact (show ∀ x y : F2, x ≠ y → x = y+1 by decide +kernel) _ _
      fun b => k ⟨e.symm,z.trans b.symm⟩
  rw [Dual.Moment.Phase.Region.Splice.Barrier.flip,t.2]

theorem Tight.sign (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (f : Free M x) (m : x ∈ R) : p x ≠ a := by
  intro b
  exact ((t.forced_split g s r).2.2.not_gt (Finset.card_pos.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,b⟩,f⟩⟩))

theorem Tight.side (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (f : Free M x) : x ∈ R ↔ p x ≠ a := by
  refine ⟨t.sign g s r f,fun n => ?_⟩
  by_contra b
  exact t.other.sign g s r f (Finset.mem_compl.mpr b)
    ((show ∀ x y : F2, x ≠ y → x = y+1 by decide +kernel) _ _ n)

theorem Tight.all_sites (t : Tight G p a R) (g : Geometry G) (n : Narrow G p D)
    (v : x ∈ D) : x ∈ R ↔ p x ≠ a := by
  obtain ⟨M,s,k,f⟩ := (n.core.single x).mpr v
  exact t.side g s (k.trans n.small) (f x (Finset.mem_singleton_self _))

theorem Tight.closed (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (e : M.Adj x y) : x ∈ R ↔ y ∈ R := by
  have k := (no_ports _ _).mp (t.forced_split g s r).1
  exact ⟨k e,k e.symm⟩

theorem Tight.surplus (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) :
    (plus p a R).card + 1 = (minus p a R).card + size (req G p) := by
  have c := t.1.width g (good s)
  have := t.2
  rw [pin_total g s r] at c
  omega

theorem Tight.per_colour (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full G B) :
    ports B R + touches B p a R + 1 = size (req G p) := by
  have := t.surplus g s r
  have := full_count t.1 b (good s)
  omega

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem lift_full (b : Full (G \ M) B) : Full G B :=
  ⟨⟨b.sub.trans sdiff_le,b.unique⟩,b.hit⟩

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem avoids (s : State G M p) (b : Full (G \ M) B) (a : F2) (R : Finset V) :
    touches B p a R = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  apply (Finset.mem_filter.mp h).2
  intro j e
  exact (b.sub e.1).2 (forced s ⟨(b.sub e.1).1,e.2⟩)

theorem Tight.disjoint_count (t : Tight G p a R) (g : Geometry G) (s : State G M p)
    (r : rank M = 2) (b : Full (G \ M) B) :
    ports B R + 1 = size (req G p) := by
  simpa only [avoids s b,add_zero] using t.per_colour g s r (lift_full b)

end Shore

end
end FourColor.Augment.Local.Port.Height
