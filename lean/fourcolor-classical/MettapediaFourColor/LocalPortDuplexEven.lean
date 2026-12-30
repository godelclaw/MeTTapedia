import MettapediaFourColor.LocalPortDuplexSupply

/-!
# One shared six-site word forces both single vacancies to have even sign
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

theorem finish (c d : Ink) : c+(c+d) = d :=
  (show ∀ c d : Ink, c+(c+d) = d by decide) _ _

theorem jump (k : Line p q (a + b)) (v : p i = a) : q i = a ∨ q i = b := by
  rcases k i with h|h
  · exact .inl (h.symm.trans v)
  rw [v,finish] at h
  exact .inr h.symm

variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

theorem first_row (m : Names a b c d) (hp : p ∈ fibre S x y z (seed a b c) d d) :
    p ∈ keep (holeAt G x) S ∧ Readout p (cap z y) a b c d := by
  obtain ⟨e,_,v,i⟩ := at_fibre.mp hp
  constructor
  · apply l.attach_y e
    rw [v,i]
    exact ⟨m.cd.symm,m.bd.symm,m.cd.symm,m.ad.symm⟩
  exact ⟨m,congrFun i 0,congrFun i 1,congrFun i 2,congrFun i 3,v⟩

theorem other_row (m : Names a b c d) (hp : p ∈ fibre S x y z (seed a b c) d d) :
    p ∈ keep (holeAt G y) S ∧ Readout p (cap (rot z) x) c b a d := by
  obtain ⟨e,u,_,i⟩ := at_fibre.mp hp
  constructor
  · apply l.attach_x e
    rw [u,i]
    exact ⟨m.ad.symm,m.bd.symm,m.ad.symm,m.cd.symm⟩
  exact ⟨⟨m.bc.symm,m.ac.symm,m.cd,m.ab.symm,m.bd,m.ad⟩,
    congrFun i 3,congrFun i 4,congrFun i 5,congrFun i 0,u⟩

theorem stays (m : Names a b c d) (hp : p ∈ fibre S x y z (seed a b c) d d)
    (hq : q ∈ slice G x (keep (holeAt G x) S) (cap z y) a b c d (p x) 1)
    (k : Line p q (a + b)) : q ∈ fibre S x y z (seed a b c) d d := by
  obtain ⟨j,u,g,_⟩ := mem_slice.mp hq
  obtain ⟨e,h⟩ := Binary.Restore.mem.mp j
  obtain ⟨_,i,_,v⟩ := at_fibre.mp hp
  have yq : q y = d := g.right
  have c5 : q (z 5) = c := by
    have r := (l.patch.second _ _).mp ((attach (by
      rw [Binary.Restore.swap]; exact l.cl.good q e)).mp h)
    have t : q y ≠ q (z 5) := r.2.2.1
    rw [twin m] at k
    exact (jump k (show p (z 5) = c from congrFun v 5)).resolve_right
      (fun r => t (yq.trans r.symm))
  have b4 : q (z 4) = b := by
    rw [add_comm a b] at k
    refine (jump k (show p (z 4) = b from congrFun v 4)).resolve_right fun r => ?_
    apply l.census.misses q e
    have q0 : q (z 0) = a := g.first
    have q1 : q (z 1) = b := g.gap
    have q2 : q (z 2) = a := g.second
    have q3 : q (z 3) = c := g.left
    refine ⟨d,b,m.bd.symm,?_⟩
    simp only [Function.comp_apply,q0,q1,q2,q3,r,c5]
    exact ⟨m.ad.symm,m.bd.symm,m.ad.symm,m.cd.symm,m.bc,m.ab.symm,m.bc,m.ab.symm⟩
  refine at_fibre.mpr ⟨e,u.trans i,yq,?_⟩
  funext t
  fin_cases t
  exacts [g.first,g.gap,g.second,g.left,b4,c5]

theorem even (m : Names a b c d) (hp : p ∈ fibre S x y z (seed a b c) d d) :
    sign G x p a = 0 := by
  obtain ⟨e,g⟩ := first_row l m hp
  by_contra u
  have h : sign G x p a = 1 := by have v : sign G x p a < 2 := Nat.mod_lt _ (by decide); omega
  obtain ⟨q,hq,ne,k⟩ := companion l.small e g h
  obtain ⟨j,w⟩ := other_row l m hp
  obtain ⟨j',w'⟩ := other_row l m (stays l m hp hq k)
  rw [twin m] at k
  apply ne
  symm
  have t := (readout.mp (back w')).2.trans (readout.mp (back w)).2.symm
  exact intact (reverse l.rot.small) j (back w) j' t
    ((mem_slice.mp hq).2.2.1.right.trans (at_fibre.mp hp).2.2.1.symm) k

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
