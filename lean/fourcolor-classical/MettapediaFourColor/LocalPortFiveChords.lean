import MettapediaFourColor.LocalPortFiveFraction

/-!
# Testing one diagonal in each of several pentagons

Removing independent centres can leave overlapping rims. A diagonal in
any earlier hole lifts to two original spokes through its centre. For a
two-colour cut, copy the first endpoint to that centre. A separator for
the original rotation then separates the modified graph as well.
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
  {s t : Finset W} {z : W → Fin 5 → W} {x : W}

structure Family (R : Data G) (s : Finset W) (z : W → Fin 5 → W) : Prop where
  rim : ∀ x ∈ s, RimAt R x (z x)
  away : ∀ x ∈ s, ∀ i, z x i ∉ s

def net (G : SimpleGraph W) (s : Finset W) (z : W → Fin 5 → W) (t : Finset W) :
    SimpleGraph W where
  Adj u v := (erase G (· ∈ s)).Adj u v ∨ (u ≠ v ∧ ∃ x ∈ t,
    (u = z x 0 ∧ v = z x 2) ∨ (u = z x 2 ∧ v = z x 0))
  symm := by
    constructor
    rintro u v (e|⟨d,x,h,r⟩)
    · exact .inl e.symm
    refine .inr ⟨d.symm,x,h,?_⟩
    exact r.elim (fun a => .inr a.symm) fun a => .inl a.symm
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) fun e => e.1 rfl⟩

theorem sub_net : erase G (· ∈ s) ≤ net G s z t := fun _ _ e => .inl e

theorem Family.proper (f : Family R s z) (sub : t ⊆ s) (p : W → Ink) :
    Vertex.Proper (net G s z t) p ↔
      Vertex.Proper (erase G (· ∈ s)) p ∧ ∀ x ∈ t, p (z x 0) ≠ p (z x 2) := by
  constructor
  · intro h
    refine ⟨fun _ _ e => h (sub_net e), fun x hx => h ?_⟩
    exact .inr ⟨(f.rim x (sub hx)).dist.ne (by decide : (0 : Fin 5) ≠ 2),
      x,hx,.inl ⟨rfl,rfl⟩⟩
  rintro ⟨h,a⟩ u v (e|⟨_,x,hx,r⟩)
  · exact h e
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a x hx
  exact (a x hx).symm

variable [G.LocallyFinite]

theorem Family.edges (f : Family R s z) (d : Triple.Atlas R) (hx : x ∈ s) (i) :
    (net G s z t).Adj (z x i) (z x (i + 1)) :=
  .inl ⟨f.away x hx i, f.away x hx _, (f.rim x hx).edge d.geo.triangular i⟩

theorem Family.divides (f : Family R s z) (d : Triple.Atlas R) (sub : t ⊆ s)
    (hx : x ∈ s) (fresh : x ∉ t) (k : Fin 5) :
    Divides (net G s z t) (fun j => z x (j + k)) := by
  classical
  intro p a i turn
  let q := fun y => if y ∈ t then p (z y 0) else p y
  have same {u} (hu : u ∉ s) : q u = p u := ite_eq_right fun h => hu (sub h)
  let l := fun j => z x (j+k)
  have read : q ∘ l = p ∘ l := funext fun _ => same (f.away x hx _)
  have tr : Turn (q ∘ l) a i := read.symm ▸ (show Turn (p ∘ l) a i from turn)
  obtain ⟨j,ne,other,b,sep,whole⟩ := d.five ((f.rim x hx).add k) q a i tr
  change Turn (q ∘ l) a j at other
  rw [read] at other
  refine ⟨j,ne,other,b,?_,whole⟩
  have on {u} (hu : u ∉ s) : u ≠ x := fun e => hu (e.symm ▸ hx)
  have span (y) (hy : y ∈ t) (h : bit a (p (z y 0)) = bit a (p (z y 2))) :
      b (z y 0) = b (z y 2) := by
    have e (i) : (erase G (· = x)).Adj y (z y i) :=
      ⟨fun eq => fresh (eq ▸ hy),on (f.away y (sub hy) i),(f.rim y (sub hy)).spoke i⟩
    have qy : q y = p (z y 0) := ite_eq_left hy
    exact (sep (e 0) (by rw [qy,same (f.away y (sub hy) 0)])).symm.trans
      (sep (e 2) (by rw [qy,same (f.away y (sub hy) 2)]; exact h))
  rintro u v (e|⟨_,y,hy,r⟩) eq
  · exact sep ⟨on e.1,on e.2.1,e.2.2⟩ (by rw [same e.1,same e.2.1]; exact eq)
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact span y hy eq
  exact (span y hy eq.symm).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
