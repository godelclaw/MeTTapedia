import MettapediaFourColor.LocalPortArcMirror

/-!
# Keep the edge across a contracted wheel

The retained petal need not belong to the hub region. If it lies
in another region, every pin of the hub differs from it in the
smaller colouring. This constraint holds before any exchange.
The final filling uses the resulting exterior as a whole.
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

def Facing (a : Partition n (s + 2) J) (O : Layout n (s + 2)) (i : Fin (s + 2)) :=
  ∀ w, Proper w → a.Entry w → w 0 ≠ w i → Reaches (Ready O) w

open Crown (ink)

theorem facing_edge (j : Fin (s + 2)) (test : ∀ w, Proper w → a.Entry w →
    w 0 = 0 → w 1 = ink 1 → w 0 ≠ w j → w j ≠ ink 3 → Reaches (Ready O) w) : Facing a O j := by
  intro w ok entry diff W _ H z ring p good e
  let f := relabel (w 0) (w 1) (w j)
  have read : f (w 0) = 0 ∧ f (w 1) = ink 1 ∧ f (w j) ≠ ink 3 ∧
      ∀ x y, f x = f y ↔ x = y := by
    have ne : w 0 ≠ w 1 := by simpa only [zero_add] using ok 0
    exact (show ∀ x y t : Ink, x ≠ y →
      let g := relabel x y t
      g x = 0 ∧ g y = ink 1 ∧ g t ≠ ink 3 ∧ ∀ u v, g u = g v ↔ u = v
      by decide +kernel) _ _ _ ne
  have proper : Proper (f ∘ w) := fun i h => ok i ((read.2.2.2 _ _).mp h)
  have ports : a.Entry (f ∘ w) :=
    fun i l b' u v => congrArg f (entry i l b' u v)
  have path := naming good (w 0) (w 1) (w j)
  obtain ⟨q,r,h⟩ := test (f ∘ w) proper ports read.1 read.2.1
    (fun h => diff ((read.2.2.2 _ _).mp h)) read.2.2.1 ring _
    (Vertex.route_proper good path) (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

local notation "z" => L.z geo d degree profile f.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z
local notation "K" => Partition.patch (extend k a) d.fst (fun i => petal R d (-i)) z

include v con in
theorem facing_reopen (small : Region.Supply G) {i : Fin (s + 2)}
    (different : a.petal (last n) ≠ a.hub) (pin : a.pin i = some a.hub)
    (solve : Facing a O i)
    (divides : Divides (graph G d.fst H) b) :
    ∃ p q, Region.Paints G K p ∧ Vertex.Proper (graph G d.fst H) p ∧ a.Entry (p ∘ b) ∧
      Vertex.Route (graph G d.fst H) p q ∧
      ∃ full : G.Coloring Color, ∀ u, ¬ hidden G d.fst H u → palette (full u) = q u := by
  obtain ⟨p,paint,ok,entry⟩ := start v f geo con d degree profile small
  have frame := Partition.read geo f.order d degree profile
  have ne : p H ≠ p d.fst := by
    refine paint.diff (frame.spoke (last n)).symm ?_
    intro j h e
    exact different (((Partition.on_rim frame _ _).mp h).trans
      ((Partition.center frame _).mp e).symm)
  have joined : b i ∈ K a.hub := by
    rcases cases i with rfl|⟨t,le,rfl⟩
    · exact False.elim (different (Option.some.inj (v.kept.symm.trans pin)))
    rw [at_slot _ _ le]
    exact (Partition.at_pin frame _ _).mpr ((pin_at f le _).mpr pin)
  have apart : (p ∘ b) 0 ≠ (p ∘ b) i := by
    simp only [Function.comp_apply, at_zero]
    rw [paint.same a.hub _ joined d.fst ((Partition.center frame _).mpr rfl)]
    exact ne
  obtain ⟨q,r,g⟩ := solve _ (proper f geo d degree profile ok) entry apart divides p ok rfl
  exact ⟨p,q,paint,ok,entry,r,restore f geo d degree profile (Vertex.route_proper ok r) g⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
