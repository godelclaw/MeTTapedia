import MettapediaFourColor.LocalPortBridgeEscape
import MettapediaFourColor.LocalPortRegionPair

/-!
# Pinning an independent subset of the neighbours of a vertex

Contract the centre to the chosen neighbours. The other patch
is a singleton. No original exterior edge has both ends identified.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {h j x y : V} {z : Fin 8 → V}
open Region
variable [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  (con : G.Connected) (smaller : Region.Supply G)
include geo con smaller

theorem pin {S : Set V} (near : ∀ i ∈ S, G.Adj h i)
    (apart : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j)
    (chosen : j ∈ S) (anchor : G.Adj h x) (off : x ∉ S) :
    ∃ p, Vertex.Proper (erase G (· = h)) p ∧ ∀ i ∈ S, p i = p j := by
  let K : Set V := {v | v = h ∨ v ∈ S}
  have sub : K ⊆ Wheel.core G h := by
    rintro v (e|s)
    · exact .inl e
    exact .inr (near _ s)
  have f : Region.Patch G h K :=
    ⟨.inl rfl,fun _ e t => (t (sub e)).elim,fun _ e t => (t (sub e)).elim⟩
  have sep : Disjoint K {x} := by
    rw [Set.disjoint_singleton_right]
    exact fun e => e.elim anchor.symm.ne off
  obtain ⟨p,joined⟩ := Region.pair geo con f (Region.singleton x) sep
    ⟨(h,j),near _ chosen⟩ (.inl rfl) (.inr chosen) smaller
  refine ⟨p,?_,fun i hi => joined.left _ (.inr hi) _ (.inr chosen)⟩
  intro u v e
  apply joined.edge e.2.2
  · intro l r
    exact apart u (l.resolve_left e.1) v (r.resolve_left e.2.1) e.2.2
  intro a b
  exact e.2.2.ne ((show u = x from a).trans (show v = x from b).symm)

theorem alternating {r : Fin 6 → V} (row : RimAt R h r) :
    ∃ p, Vertex.Proper (erase G (· = h)) p ∧ p (r 3) = p (r 1) ∧ p (r 5) = p (r 1) := by
  let S : Set V := {v | ∃ i : Fin 6, i.val % 2 = 1 ∧ v = r i}
  have near : ∀ i ∈ S, G.Adj h i := by
    rintro _ ⟨i,_,rfl⟩
    exact row.spoke i
  have apart : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j := by
    rintro _ ⟨i,a,rfl⟩ _ ⟨l,b,rfl⟩
    have ne : ∀ i l : Fin 6, i.val % 2 = 1 → l.val % 2 = 1 → i+1 ≠ l := by decide
    exact row.no_chord geo i l (ne _ _ a b) (ne _ _ b a)
  have off : r 0 ∉ S := by
    rintro ⟨i,u,v⟩
    rw [← row.dist v] at u
    contradiction
  obtain ⟨p,ok,eq⟩ := pin geo con smaller near apart
    (j := r 1) ⟨1,rfl,rfl⟩ (row.spoke 0) off
  exact ⟨p,ok,eq _ ⟨3,rfl,rfl⟩,eq _ ⟨5,rfl,rfl⟩⟩

theorem Rows.finish (f : Rows R h j x y z) (disk : PlanarCuts (erase G (inside h j x y)) z) :
    ∃ q, Vertex.Proper G q := by
  obtain ⟨p,ok,t⟩ := alternating geo con smaller f.hub
  obtain ⟨q,_,done⟩ := f.escape geo disk ok t
  exact ⟨q,done⟩

end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
