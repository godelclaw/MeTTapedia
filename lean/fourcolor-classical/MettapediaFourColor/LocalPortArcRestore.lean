import MettapediaFourColor.LocalPortArcSupply

/-!
# Reinstating an open wheel after actual exterior exchanges

The retained petal is a vertex of the changing exterior, with all
its edges there. Its final colour must appear in the same position
of the completed rim. This keeps every contact outside the wheel,
even when the retained petal has arbitrarily many such contacts.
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
variable {n k s : ℕ} [NeZero k]
namespace Arc

open PhysicalKempeBoundary

abbrev Good (O : Layout n (s + 2)) (w : Word (s + 2)) (c : Ink) (x : Word (n + 5)) :=
  x (last n) = w 0 ∧ ∀ i, x i ≠ c ∧ x i ≠ x (i + 1) ∧
    (i ≠ last n → ∀ t : Fin (O.width i + 1), x i ≠ w (O.slot i t.val))

def Ready (O : Layout n (s + 2)) (w : Word (s + 2)) := ∃ c x, Good O w c x

def Solves (O : Layout n (s + 2)) (T : Set (Index n)) :=
  ∀ w, Proper w → Entry O T w → Reaches (Ready O) w

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z

theorem restore {q} (ok : Vertex.Proper (graph G d.fst H) q) (cap : Ready O (q ∘ b)) :
    ∃ full : G.Coloring Color, ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  obtain ⟨c,x,eq,h⟩ := cap
  let p := fun v : EvenWheelAmbientModel.Exterior R d (n := n) => q v.val
  have far (v : EvenWheelAmbientModel.Exterior R d (n := n)) : ¬ hidden G d.fst H v.val :=
    fun m => Layout.off geo d degree v m.1
  have exterior : Vertex.Proper (EvenWheelAmbientModel.exterior R d) p :=
    fun {v w} e => ok ⟨far v,far w,e⟩
  have same : x (last n) = q H := eq
  have fill : Fill (EvenWheelAmbientModel.attach R d (n := n)) p c (fun i => x (-i)) := by
    intro i
    refine ⟨(h (-i)).1,?_,?_⟩
    · have h' := (h (-(i+1))).2.1
      rwa [show -(i+1)+(1:Index n) = -i by abel, ne_comm] at h'
    intro v hv
    have link : G.Adj (petal R d (- -i)) v.val := by rw [neg_neg]; exact hv
    change x (-i) ≠ p v
    by_cases keep : -i = last n
    · rw [keep,same]
      rw [keep] at link
      exact ok ⟨fun m => m.2 rfl,far v,link⟩
    obtain ⟨t,e⟩ := L.seen geo d degree profile a.order _ link (Layout.off geo d degree v)
    have bound : t.val ≤ O.width (-i) := by
      rw [← a.same _ keep]; exact Nat.le_of_lt_succ t.isLt
    have ne := (h (-i)).2.2 keep ⟨t.val,Nat.lt_succ_of_le bound⟩
    change x (-i) ≠ q (b (O.slot (-i) t.val)) at ne
    rw [read a geo d degree profile keep bound,e] at ne
    exact ne
  obtain ⟨C,agrees,_,petals⟩ := install_all exterior fill
  let E := EvenWheelAmbientModel.iso R d geo.cyclic degree geo.triangular geo.triangle_facial
  let full : G.Coloring Color := .mk (fun v => C (E.symm v))
    (fun e => C.valid (E.symm.map_adj_iff.mpr e))
  refine ⟨full,fun v hv => ?_⟩
  change palette (C (E.symm v)) = _
  by_cases retained : v = H
  · subst v
    rw [show E.symm H = Sum.inr (some (-(last n))) from E.symm_apply_apply
      (Sum.inr (some (-(last n))))]
    rw [petals,neg_neg,same]
  have out := outside_hub d hv retained
  let w : EvenWheelAmbientModel.Exterior R d (n := n) :=
    ⟨v,(not_or.mp out).1,fun i e => (not_or.mp out).2 (e.symm ▸ petal_adjacent R d i)⟩
  rw [show E.symm v = Sum.inl w from E.symm_apply_apply (Sum.inl w)]
  exact agrees w

theorem run {T} (t : Allowed O T) (solve : Solves O T)
    (divides : Divides (graph G d.fst H) b) (small : Supply G d.fst) :
    ∃ p q, Vertex.Proper (graph G d.fst H) p ∧ Entry O T (p ∘ b) ∧
      Vertex.Route (graph G d.fst H) p q ∧
      ∃ full : G.Coloring Color, ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  obtain ⟨p,ok,entry⟩ := supply a geo d degree profile t small
  obtain ⟨q,r,g⟩ := solve _ (proper a geo d degree profile ok) entry divides p ok rfl
  exact ⟨p,q,ok,entry,r,restore a geo d degree profile (Vertex.route_proper ok r) g⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
