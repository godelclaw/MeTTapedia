import MettapediaFourColor.LocalPortBridgeRestore
import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortExpose

/-!
# Escape from an alternating contraction

Start with any proper colouring after deleting h that gives the same
colour to its three alternate neighbours j,0,2. All changes on the
larger exterior are whole component exchanges.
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
namespace Rows

private def name (a b c d : Ink) : Ink :=
  let s := Equiv.swap a 0
  let t := Equiv.swap (s b) A
  Equiv.swap (t (s c)) C (t (s d))

private theorem palette :
    ∀ a b c d, (∀ v : Ink, v = a ∨ v = b ∨ v = c ∨ v = d) →
      name a b c a = 0 ∧ name a b c b = A ∧ name a b c c = C ∧ name a b c d = B := by
  decide +kernel

variable [Finite V] [G.LocallyFinite] (f : Rows R h j x y z) (geo : WheelGeometricDomain.Data R)
  {p : V → Ink}

omit [G.LocallyFinite] in
private theorem naming {H : SimpleGraph V} (ok : Vertex.Proper H p) (a b c : Ink) :
    Vertex.Route H p (name a b c ∘ p) := by
  let s := Equiv.swap a 0
  let t := Equiv.swap (s b) A
  have one : Vertex.Route H p (s ∘ p) := swap_route ok a 0
  have two : Vertex.Route H p (t ∘ s ∘ p) :=
    one.trans (swap_route (Vertex.route_proper ok one) _ _)
  exact two.trans (swap_route (Vertex.route_proper ok two) (t (s c)) C)

include f geo

private theorem begin_at (ok : Vertex.Proper (erase G (· = h)) p)
    (tie : p (z 0) = p j ∧ p (z 2) = p j)
    (all : Moment.Full (p ∘ rowH j x y z)) :
    ∃ q, Vertex.Route (erase G (· = h)) p q ∧ seed (q ∘ z) := by
  have four (v : Ink) : v = p j ∨ v = p (z 1) ∨ v = p x ∨ v = p y := by
    obtain ⟨i,e⟩ := all v
    fin_cases i
    exacts [.inr (.inr (.inl e.symm)),.inl e.symm,.inr (.inr (.inr e.symm)),
      .inl (e.symm.trans tie.1),.inr (.inl e.symm),.inl (e.symm.trans tie.2)]
  let q := name (p j) (p (z 1)) (p x) ∘ p
  have path : Vertex.Route (erase G (· = h)) p q := naming ok _ _ _
  have ext := Vertex.route_proper ok path
  obtain ⟨a,b,c,d⟩ : q j = 0 ∧ q (z 1) = A ∧ q x = C ∧ q y = B :=
    palette _ _ _ _ four
  have t₀ : q (z 0) = 0 := (congrArg (name (p j) (p (z 1)) (p x)) tie.1).trans a
  have t₂ : q (z 2) = 0 := (congrArg (name (p j) (p (z 1)) (p x)) tie.2).trans a
  have ne {v t} (e : G.Adj h v) (eq : q v = t) (i) (l : G.Adj v (z i)) :
      q (z i) ≠ t := by
    rw [← eq]
    exact (ext ⟨e.symm.ne,fun hz => f.far geo i (.inl hz),l⟩).symm
  have miss (i : Fin 8) (l : Fin 8) (edge : G.Adj (z i) (z l)) (u : q (z l) = 0) :
      q (z i) ≠ 0 := by
    rw [← u]
    exact ext ⟨fun hz => f.far geo i (.inl hz),fun hz => f.far geo l (.inl hz),edge⟩
  exact ⟨q,path,t₀,b,t₂,miss 3 2 (f.top.edge geo.triangular 2).symm t₂,
    ne (f.hub.spoke 0) c 3 (f.top.spoke 3),ne (f.hub.spoke 1) a 4 (f.mate.spoke 3),
    ne (f.hub.spoke 0) c 4 (f.top.spoke 4),ne (f.hub.spoke 1) a 5 (f.mate.spoke 4),
    ne (f.hub.spoke 1) a 6 (f.mate.spoke 5),ne (f.hub.spoke 2) d 6 (f.bottom.spoke 2),
    miss 7 0 (f.bottom.edge geo.triangular 3) t₀,ne (f.hub.spoke 2) d 7 (f.bottom.spoke 3)⟩

theorem escape (disk : PlanarCuts (erase G (inside h j x y)) z)
    (ok : Vertex.Proper (erase G (· = h)) p)
    (tie : p (z 0) = p j ∧ p (z 2) = p j) :
    ∃ q, Vertex.Route (erase G (inside h j x y)) p q ∧ Vertex.Proper G q := by
  let H := erase G (inside h j x y)
  have sub : H ≤ erase G (· = h) := fun _ _ e =>
    ⟨fun t => e.1 (.inl t),fun t => e.2.1 (.inl t),e.2.2⟩
  have op : Vertex.Proper H p := fun _ _ e => ok (sub e)
  by_contra no
  have all := f.hub.full ((Stable.orbit H p).larger sub)
    (fun q r v => no ⟨q,r,v⟩) .refl ok
  obtain ⟨q,path,s⟩ := f.begin_at geo ok tie all
  let : Fintype V := Fintype.ofFinite _
  let : DecidableEq V := Classical.typeDecidableEq _
  have pos := (Measure.positive disk op (w := q ∘ z)).mpr
    ⟨q,Vertex.restrict id (fun _ _ e => sub e) ok path,rfl⟩
  obtain ⟨w,hit,able⟩ := solve s pos
  obtain ⟨t,move,rfl⟩ := (Measure.positive disk op).mp hit
  obtain ⟨u,last,endgame,_⟩ := f.restore geo (Vertex.route_proper op move) able
  exact no ⟨u,move.trans last,endgame⟩

end Rows
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
