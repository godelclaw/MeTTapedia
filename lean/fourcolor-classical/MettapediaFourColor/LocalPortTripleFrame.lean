import MettapediaFourColor.LocalPortTriplePath
import MettapediaFourColor.LocalPortMomentGrowth

/-!
# Opening a path of three fives in a graph

The three centres x,y,u have common neighbour z₀. All other
incidences at those centres are specified by the path and the
ordered seven-site boundary. Keep all other edges, including chords.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}

abbrev off (G : SimpleGraph W) (x y u : W) := erase G (Triangle.inside x y u)

structure Frame (G : SimpleGraph W) (x y u : W) (z : Fin 7 → W) : Prop where
  far : ∀ i, ¬ Triangle.inside x y u (z i)
  ends : x ≠ u
  start : ∀ i, G.Adj x i ↔ i = y ∨ i = z 0 ∨ i = z 1 ∨ i = z 2 ∨ i = z 3
  mid : ∀ i, G.Adj y i ↔ i = x ∨ i = u ∨ i = z 0 ∨ i = z 3 ∨ i = z 4
  stop : ∀ i, G.Adj u i ↔ i = y ∨ i = z 0 ∨ i = z 4 ∨ i = z 5 ∨ i = z 6

namespace Frame
variable (f : Frame G x y u z)
include f

theorem xy : G.Adj x y := (f.start _).mpr (.inl rfl)
theorem yu : G.Adj y u := (f.mid _).mpr (.inr (.inl rfl))
theorem yr : G.Adj y (z 0) := (f.mid _).mpr (.inr (.inr (.inl rfl)))

theorem closes (ext : Vertex.Proper (off G x y u) p)
    (pa : path (p ∘ z) (p x) (p y) (p u))
    (fresh : free (p ∘ z) (p x) (p y) (p u) (p (z 0))) : Vertex.Proper G p := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,g⟩,t,k,l,m⟩ := pa
  obtain ⟨_,_,r,w,o⟩ := fresh
  have check {i j} (h : Triangle.inside x y u i) (edge : G.Adj i j) : p i ≠ p j := by
    rcases h with rfl|rfl|rfl
    · rcases (f.start _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [d.symm,r.symm,a,b,c]
    · rcases (f.mid _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [d,t.symm,w.symm,e,g]
    rcases (f.stop _).mp edge with rfl|rfl|rfl|rfl|rfl
    exacts [t,o.symm,k,l,m]
  intro i j edge
  by_cases a : Triangle.inside x y u i
  · exact check a edge
  by_cases b : Triangle.inside x y u j
  · exact (check b edge.symm).symm
  exact ext ⟨a,b,edge⟩

theorem defect (dist : Function.Injective z) :
    Defect G y (z 0) p ↔ Vertex.Proper (off G x y u) p ∧
      path (p ∘ z) (p x) (p y) (p u) ∧ opening (p ∘ z) (p x) (p y) (p u) := by
  constructor
  · intro h
    have ax (i) (e : G.Adj x i) : p x ≠ p i := fun same =>
      (h.2 e same).elim (fun k => f.xy.ne k.1) (fun k => f.far 0 (.inl k.1.symm))
    have au (i) (e : G.Adj u i) : p u ≠ p i := fun same =>
      (h.2 e same).elim (fun k => f.yu.symm.ne k.1) (fun k => f.far 0 (.inr (.inr k.1.symm)))
    have ay (i) (e : i ≠ (0 : Fin 7)) (j : G.Adj y (z i)) : p y ≠ p (z i) := fun same =>
      (h.2 j same).elim (fun k => e (dist k.2)) (fun k => f.yr.ne k.1)
    refine ⟨h.outside (I := Triangle.inside x y u) (.inr (.inl rfl)) (fun _ _ => rfl),
      ⟨⟨ax _ ?_,ax _ ?_,ax _ ?_⟩,⟨(ax _ f.xy).symm,ay 3 (by decide) ?_,ay 4 (by decide) ?_⟩,
        au _ f.yu.symm,au _ ?_,au _ ?_,au _ ?_⟩,(ax _ ?_).symm,h.1.symm,(au _ ?_).symm⟩
    all_goals simp [f.start,f.mid,f.stop]
  rintro ⟨ext,⟨⟨a,b,c⟩,⟨d,e,g⟩,t,k,l,m⟩,r,s,o⟩
  have check {i j} (h : Triangle.inside x y u i) (edge : G.Adj i j) (eq : p i = p j) :
      i = y ∧ j = z 0 := by
    rcases h with rfl|rfl|rfl
    · rcases (f.start _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [False.elim (d.symm eq),False.elim (r.symm eq),False.elim (a eq),
        False.elim (b eq),False.elim (c eq)]
    · rcases (f.mid _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [False.elim (d eq),False.elim (t.symm eq),⟨rfl,rfl⟩,False.elim (e eq),
        False.elim (g eq)]
    rcases (f.stop _).mp edge with rfl|rfl|rfl|rfl|rfl
    exacts [False.elim (t eq),False.elim (o.symm eq),False.elim (k eq),False.elim (l eq),
      False.elim (m eq)]
  refine ⟨s.symm,?_⟩
  intro i j edge eq
  by_cases a : Triangle.inside x y u i
  · exact .inl (check a edge eq)
  by_cases b : Triangle.inside x y u j
  · exact .inr (check b edge.symm eq.symm).symm
  exact False.elim (ext ⟨a,b,edge⟩ eq)

end Frame
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
