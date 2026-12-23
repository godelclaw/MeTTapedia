import MettapediaFourColor.LocalPortDeploy

/-!
# The whole second layer is an induced cycle

An edge there has a common supporting petal. Its triangle with
that petal is facial, hence joins consecutive slots. This permits
contracting independent positions anywhere along the boundary,
including positions which belong to just one petal.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
namespace Layout

def Spaced (A : Set (Fin k)) := ∀ j ∈ A, j + 1 ∉ A

def Takes (A : Set (Fin k)) (w : Word k) (a : Ink) := ∀ j, w j = a ↔ j ∈ A

def Strategy (L : Layout n k) (A : Set (Fin k)) :=
  ∀ w, Proper w → ∀ a, Takes A w a → Reaches L.Ready w

variable (L : Layout n k)
variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "z" => L.z geo d degree profile ord

theorem consecutive (i j : Fin k) (adj : G.Adj (z i) (z j)) : i = j + 1 ∨ j = i + 1 := by
  obtain ⟨fi,a,ha,ax⟩ := L.outermost geo d degree profile ord i
  obtain ⟨fj,b,hb,by_⟩ := L.outermost geo d degree profile ord j
  obtain ⟨f,hf,x,y⟩ := GeometricWheelIndependentHats.shared_neighbour R geo ha hb ax by_ adj
    (fun e => fi (.inr e)) (fun e => fj (.inr e))
  obtain ⟨r,e⟩ := WheelNeighborhood.covers R d geo.cyclic degree hf
  have eq : petal R d (-(-r)) = f := by rw [neg_neg]; exact e
  have uniq := L.separate geo d degree profile ord
  rw [← eq] at x y
  rcases geo.triangle_facial _ _ _ x adj y.symm with c|c
  · obtain ⟨s,t,u⟩ := L.backward geo d degree profile ord _ c fi fj
    left
    rw [uniq t]; exact uniq u
  obtain ⟨s,t,u⟩ := L.backward geo d degree profile ord _ c fj fi
  right
  rw [uniq t]; exact uniq u

def marks (A : Set (Fin k)) := z '' A

theorem spaced_layer {A : Set (Fin k)} (gap : Spaced A) :
    Layer G d.fst (L.marks geo d degree profile ord A) := by
  constructor
  · rintro _ ⟨i,_,rfl⟩
    exact (L.outermost geo d degree profile ord _).1
  · rintro _ ⟨i,_,rfl⟩
    exact (L.outermost geo d degree profile ord _).2
  rintro _ ⟨i,h,rfl⟩ _ ⟨j,g,rfl⟩ adj
  rcases L.consecutive geo d degree profile ord i j adj with t|t
  · exact gap j g (t ▸ h)
  exact gap i h (t ▸ g)

theorem run {A : Set (Fin k)} (gap : Spaced A) (strategy : L.Strategy A)
    (divides : Divides (puncture G d.fst) z) (supply : Supply G d.fst) :
    ∃ p a q, Paint G d.fst (L.marks geo d degree profile ord A) p a ∧
      Vertex.Route (puncture G d.fst) p q ∧
      ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst,
        PhysicalKempeBoundary.palette (full v) = q v := by
  obtain ⟨p,a,h⟩ := supply.paint (L.spaced_layer geo d degree profile ord gap)
  have ok : Vertex.Proper (puncture G d.fst) p := fun {_ _} e =>
    h.proper _ _ e.1 e.2.1 e.2.2
  have entry : Takes A (p ∘ z) a := by
    intro i
    refine ⟨fun eq => ?_,fun hi => h.chosen _ ⟨i,hi,rfl⟩⟩
    have pos := L.outermost geo d degree profile ord i
    by_contra no
    apply h.other _ _ pos.1 pos.2 eq
    rintro ⟨j,hj,e⟩
    exact no ((L.separate geo d degree profile ord e) ▸ hj)
  obtain ⟨q,r,g⟩ := strategy _ (L.proper geo d degree profile ord ok) _ entry divides p ok rfl
  exact ⟨p,a,q,h,r,L.restore geo d degree profile ord (Vertex.route_proper ok r) g⟩

end Layout
end
end FourColor.Augment.Local.Port.Wheel
