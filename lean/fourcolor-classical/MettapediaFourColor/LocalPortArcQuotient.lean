import MettapediaFourColor.LocalPortArcRegions

/-!
# Reading a contracted wheel while keeping one petal

No internal pin touches the retained petal. A colouring of one
smaller quotient thus gives a proper exterior colouring even along
the retained edges. The position of that petal and every pinned
slot in its region have the same colour in this single witness.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] {J : Type} {L : Layout n k} {O : Layout n (s + 2)}
namespace Arc

open PhysicalKempeBoundary

variable {a : Partition n (s + 2) J} (v : OpenPins a O) (f : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)
  (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile f.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z
local notation "K" => Partition.patch (extend k a) d.fst (fun i => petal R d (-i)) z

include v con in
theorem start (small : Region.Supply G) :
    ∃ p, Region.Paints G K p ∧ Vertex.Proper (graph G d.fst H) p ∧ a.Entry (p ∘ b) := by
  have g := Partition.read geo f.order d degree profile
  obtain ⟨p,paint,out,_⟩ := Partition.supply (lift_pins v f) g geo con f.order small
  have clear {u} (e : G.Adj H u) (far : ¬ hidden G d.fst H u) : p H ≠ p u := by
    refine paint.diff e ?_
    intro j _ h
    obtain ⟨i,rfl,pin⟩ := Partition.outside g h (outside_hub d far e.ne.symm)
    have bound := inner v pin
    exact avoids f geo d degree profile bound.1 bound.2 e
  have enter (i j) (h : a.pin i = some j) : b i ∈ K j := by
    rcases cases i with rfl|⟨t,le,rfl⟩
    · rw [at_zero]
      exact (Partition.on_rim g _ _).mpr (Option.some.inj (v.kept.symm.trans h))
    rw [at_slot _ _ le]
    exact (Partition.at_pin g _ _).mpr ((pin_at f le _).mpr h)
  refine ⟨p,paint,?_,fun i l j u w => paint.same j _ (enter i j u) _ (enter l j w)⟩
  rintro x y ⟨hx,hy,e⟩
  by_cases xh : x = H
  · subst x
    exact clear e hy
  by_cases yh : y = H
  · subst y
    exact (clear e.symm hx).symm
  exact out ⟨outside_hub d hx xh,outside_hub d hy yh,e⟩

def Repairs (a : Partition n (s + 2) J) (O : Layout n (s + 2)) :=
  ∀ w, Proper w → a.Entry w → Reaches (Ready O) w

include v con in
theorem reopen (small : Region.Supply G) (solve : Repairs a O)
    (divides : Divides (graph G d.fst H) b) :
    ∃ p q, Region.Paints G K p ∧ Vertex.Proper (graph G d.fst H) p ∧ a.Entry (p ∘ b) ∧
      Vertex.Route (graph G d.fst H) p q ∧
      ∃ full : G.Coloring Color, ∀ u, ¬ hidden G d.fst H u → palette (full u) = q u := by
  obtain ⟨p,paint,ok,entry⟩ := start v f geo con d degree profile small
  obtain ⟨q,r,g⟩ := solve _ (proper f geo d degree profile ok) entry divides p ok rfl
  exact ⟨p,q,paint,ok,entry,r,restore f geo d degree profile (Vertex.route_proper ok r) g⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
