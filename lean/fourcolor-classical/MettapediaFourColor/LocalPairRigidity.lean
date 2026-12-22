import MettapediaFourColor.LocalSiteBelt
import MettapediaFourColor.LocalPartnerCode

/-!
# When the new mark determines the whole partner

Suppose deleting a perfect matching leaves just the two components at
the marked ends. A new mark must run between those components. At either
end the matching decision propagates all the way around its component.
Thus there is no spare phase, even when the new mark is chosen freely.

A list of partners indexed by the crossing edges can now certify a
lower bound against *all* changes of partner. It can also certify that
every change of mark makes a second, successful exchange available.
-/

namespace FourColor.Augment.Local
open SimpleGraph Partner Belt
variable {V : Type} {G F H K : SimpleGraph V} {x y i j : V}

def TwoCycles (G F : SimpleGraph V) (x y : V) : Prop :=
  ¬(G \ F).Reachable x y ∧ ∀ v, (G \ F).Reachable x v ∨ (G \ F).Reachable y v

theorem TwoCycles.move [Finite V] (t : TwoCycles G F x y) (p : Partner G F H x y)
    (q : Partner G F K i j) : TwoCycles G F i j := by
  rcases (p.link t.1 q).2 with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨fun h => t.1 (l.trans (h.trans r.symm)),fun v => ?_⟩
    exact (t.2 v).imp (fun h => l.symm.trans h) (fun h => r.symm.trans h)
  refine ⟨fun h => t.1 (l.trans (h.symm.trans r.symm)),fun v => ?_⟩
  exact ((t.2 v).imp (fun h => l.symm.trans h) (fun h => r.symm.trans h)).symm

variable [Fintype V] [DecidableRel G.Adj]

theorem TwoCycles.rigid (t : TwoCycles G F x y) (g : Geometry G)
    (p : Partner G F H x y) (q : Partner G F K x y) : H = K := by
  have keep : H ≤ K := by
    intro u v e
    by_contra off
    have a := p.compatible_of_avoid g q (show G \ K ≤ G \ K from le_rfl)
    have h : (G \ K).Adj u v := ⟨p.second.sub e,off⟩
    rcases t.2 u with b|b
    · exact a.1 ⟨u,v,h,e,b.symm⟩
    exact a.2.1 ⟨u,v,h,e,b.symm⟩
  apply le_antisymm keep
  intro u v e
  obtain ⟨w,h⟩ := p.second.hit u
  rw [q.second.unique e (keep h)]
  exact h

theorem TwoCycles.pinned (g : Geometry G) (p : Partner G F H x y)
    (a : TwoCycles G F x y) (b : TwoCycles G H x y) (path : Pinned G x y F K) :
    K = F ∨ K = H := by
  apply path.closed (C := fun M => M = F ∨ M = H) _ (.inl rfl)
  rintro A B (rfl|rfl) h
  · exact .inr (a.rigid g h p)
  exact .inl (b.rigid g h p.symm)

def NeedsTwo (G F : SimpleGraph V) (x y : V) : Prop :=
  ¬Success G F ∧ ∀ i j K, Partner G F K i j → s(i, j) ≠ s(x, y) → Success G K

/-- A row is a whole partner, together with a cut separating its
marked ends. Every possible link must be represented. -/
theorem TwoCycles.classify {A : Type} (t : TwoCycles G F x y) (g : Geometry G)
    (p : Partner G F H x y) {a b : A → V} {N : A → SimpleGraph V}
    (rows : ∀ u, Partner G F (N u) (a u) (b u))
    (all : ∀ i j, Link G F x y i j → ∃ u, s(i, j) = s(a u, b u))
    (q : Partner G F K i j) : ∃ u, s(i, j) = s(a u, b u) ∧ K = N u := by
  obtain ⟨u,e⟩ := all i j (p.link t.1 q)
  refine ⟨u,e,(t.move p q).rigid g q ?_⟩
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rows u
  exact (rows u).rev

theorem TwoCycles.two {A : Type} (t : TwoCycles G F x y) (g : Geometry G)
    (p : Partner G F H x y) {a b : A → V} {N : A → SimpleGraph V}
    (rows : ∀ u, Partner G F (N u) (a u) (b u))
    (all : ∀ i j, Link G F x y i j → ∃ u, s(i, j) = s(a u, b u))
    (apart : ∀ u, ¬(G \ N u).Reachable (a u) (b u))
    (exit : ∀ u, s(a u, b u) ≠ s(x, y) → Success G (N u)) : NeedsTwo G F x y := by
  constructor
  · rintro ⟨i,j,K,q,h⟩
    cases h with
    | here h => exact (t.move p q).1 h
    | step r e =>
      obtain ⟨u,s,rfl⟩ := t.classify g p rows all r
      cases e with
      | here h =>
        rcases Sym2.eq_iff.mp s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact apart u h
        exact apart u h.symm
  intro i j K q d
  obtain ⟨u,e,rfl⟩ := t.classify g p rows all q
  exact exit u (fun h => d (e.trans h))

end FourColor.Augment.Local
