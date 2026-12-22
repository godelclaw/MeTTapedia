import MettapediaFourColor.LocalCapLaw
import MettapediaFourColor.LocalCapLeaves

/-!
# Reading the exterior ends from the two marked cycles

A vertex on either marked cycle is a port precisely when its F-edge
is not a spoke between the cycles. This test is independent of every
choice the partner makes off the cap.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local instance 2100] Subtype.fintype
variable {V : Type} [Fintype V] {G F H : SimpleGraph V} {x y u v : V}

def Port (G F : SimpleGraph V) (x y u : V) :=
  either G F x y u ∧ ∃ v, F.Adj u v ∧ ¬Link G F x y u v

/-- An ordered enumeration of all ports on the two cycles. -/
structure Ends (G F : SimpleGraph V) (x y : V) (t : Ports) (z : ℕ → V) : Prop where
  inj : ∀ i j, i < t.n → j < t.n → z i = z j → i = j
  list : ∀ u, Port G F x y u ↔ ∃ i, i < t.n ∧ z i = u

variable [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem outside [Finite V] (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)
    (out : ¬either G F x y u) :
    (exterior G F H x y).Adj u v ↔ (G \ H).Adj u v := by
  refine ⟨fun h => h.1,fun e => ⟨e,?_,?_⟩⟩
  · rintro ⟨K,q⟩
    rcases (p.link apart q).2 with ⟨h,_⟩|⟨_,h⟩
    · exact out (.inl h)
    exact out (.inr h)
  by_cases f : F.Adj u v
  · exact .inl f
  have r : (G \ F).Reachable v u := (show (G \ F).Adj u v from ⟨e.1,f⟩).symm.reachable
  exact .inr ⟨out,fun h => out (h.imp (·.trans r) (·.trans r))⟩

theorem leaf_port (g : Geometry G) (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (u : V) :
    (∃! v, (exterior G F H x y).Adj u v) ↔ Port G F x y u := by
  constructor
  · intro l
    have onCap : either G F x y u := by
      by_contra out
      simp_rw [outside p apart out] at l
      have d := p.second.two g u
      rw [degree_eq_one_iff_existsUnique_adj.mpr l] at d
      contradiction
    obtain ⟨v,e,_⟩ := l
    have m : (exterior G F H x y).Adj u v := e
    exact ⟨onCap,v,m.2.2.resolve_right (fun k => k.1 onCap),fun a =>
      m.2.1 ((p.sites g apart).mpr a)⟩
  rintro ⟨onCap,v,f,n⟩
  have miss := mt (p.sites g apart).mp n
  have off : ¬H.Adj u v := by
    intro e
    apply miss
    rcases Sym2.eq_iff.mp ((p.shared _ _).mp ⟨f,e⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,p⟩
    exact ⟨_,p.rev⟩
  refine ⟨v,⟨⟨p.first.sub f,off⟩,miss,.inl f⟩,?_⟩
  intro w e
  have m : (exterior G F H x y).Adj u w := e
  exact p.first.unique (m.2.2.resolve_right (fun k => k.1 onCap)) f

variable {t : Ports} {z : ℕ → V}

theorem Ends.pair (b : Ends G F x y t z) (g : Geometry G)
    (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)
    (i : ℕ) (hi : i < t.n) :
    ∃! j, j < t.n ∧ j ≠ i ∧ (exterior G F H x y).Reachable (z i) (z j) := by
  let A := exterior G F H x y
  have sub : A ≤ G \ H := fun _ _ e => e.1
  have cap (u : V) : A.degree u ≤ 2 :=
    (A.degree_le_of_le sub).trans_eq (p.second.two g u)
  have leaf (u : V) : A.degree u = 1 ↔ ∃ j, j < t.n ∧ z j = u :=
    degree_eq_one_iff_existsUnique_adj.trans ((leaf_port g p apart u).trans (b.list u))
  obtain ⟨w,⟨ne,d,r⟩,uniq⟩ := other_leaf cap ((leaf (z i)).mpr ⟨i,hi,rfl⟩)
  obtain ⟨j,hj,rfl⟩ := (leaf w).mp d
  refine ⟨j,⟨hj,fun e => ne (congrArg z e),r⟩,?_⟩
  rintro k ⟨hk,n,e⟩
  exact b.inj k j hk hj (uniq (z k)
    ⟨fun h => n (b.inj k i hk hi h),(leaf _).mpr ⟨k,hk,rfl⟩,e⟩)

end
end FourColor.Augment.Local.Cap
