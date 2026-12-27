import MettapediaFourColor.LocalPortOppositeMatch

/-!
# No triangle among the remaining faces

The cut theorem forces the third face of a dual triangle
to meet an endpoint of its base. Two distinct matching edges
would meet there.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem disjoint (h : Local.Full G F) (e : F.Adj m.fst m.snd)
    (w : F.Adj n.fst n.snd) (x : V)
    (a : x ∈ s(m.fst, m.snd)) (d : x ∈ s(n.fst, n.snd)) :
    m = n ∨ m = n.symm := by
  rcases Sym2.mem_iff.mp a with u|u <;> rcases Sym2.mem_iff.mp d with v|v
  · have eq := u.symm.trans v
    exact .inl (SimpleGraph.Dart.ext _ _ (Prod.ext eq (h.unique e (eq.symm ▸ w))))
  · have eq := u.symm.trans v
    exact .inr (SimpleGraph.Dart.ext _ _ (Prod.ext eq (h.unique e (eq.symm ▸ w.symm))))
  · have eq := u.symm.trans v
    exact .inr (SimpleGraph.Dart.ext _ _ (Prod.ext (h.unique e.symm (eq.symm ▸ w)) eq))
  have eq := u.symm.trans v
  exact .inl (SimpleGraph.Dart.ext _ _ (Prod.ext (h.unique e.symm (eq.symm ▸ w.symm)) eq))

include sphere g in
theorem no_triangle (five : CyclicallyFiveEdgeConnected G) (s : Cover D A)
    (xy : (rest (dualGraph D) A).Adj x y) (xz : (rest (dualGraph D) A).Adj x z)
    (yz : (rest (dualGraph D) A).Adj y z) : False := by
  obtain ⟨_,m,_,rfl,rfl⟩ := xy.1
  obtain ⟨n,a,b,i,u,v⟩ := LowFaces.near sphere g five xz.1 yz.1
  have p := middle_mirrors s
  have e := (p m).mp (iff_of_false xy.2.1 xy.2.2)
  have w := (p n).mp (by rw [a,b]; exact iff_of_false xz.2.1 xz.2.2)
  rcases disjoint (m := m) (n := n) (middle_full sphere g s) e w i u v with eq|eq
  · exact yz.ne (by rw [eq,b])
  exact xy.ne (by rw [eq] at a ⊢; exact a.symm)

include sphere g in
theorem no_clique (five : CyclicallyFiveEdgeConnected G) (s : Cover D A) :
    (rest (dualGraph D) A).CliqueFree 4 := by
  intro t h
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < t.card by rw [h.card_eq]; decide)
  have size : 0 < ((t.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hy⟩),
      Finset.card_erase_of_mem hx,h.card_eq]
    decide
  obtain ⟨z,hz⟩ := Finset.card_pos.mp size
  obtain ⟨zy,zx,hz⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ t by simpa only [Finset.mem_erase] using hz)
  exact no_triangle sphere g five s (h.isClique hx hy ne)
    (h.isClique hx hz zx.symm) (h.isClique hy hz zy.symm)

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
