import MettapediaFourColor.LocalPortThreeFivesAnchor

/-!
# An unattached component at the intermediate field changes the stripe
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


variable {S : Finset W} {v : W}

theorem Rigid.middle (h : Rigid H z S p) (e : v ∈ S) (f : Free a) (g : Free b)
    (ab : a ≠ b) (u : Tip i)
    (pair : q v = 0 ∨ q v = b) (eq : q = Vertex.flip H p a (z i)) :
    ∃ t, (chains H q b).Reachable v (z t) := by
  by_contra! no
  let d := Vertex.flip H q b v
  let r := Vertex.flip H d a (z i)
  have st : Vertex.Step H p q := ⟨a,f.1,_,eq⟩
  have more : Vertex.Step H q d := ⟨b,g.1,_,rfl⟩
  have endStep : Vertex.Step H d r := ⟨a,f.1,_,rfl⟩
  have path : Vertex.Route H p d := (Relation.ReflTransGen.single st).tail more
  have read : d ∘ z = marked a i := by
    have old : q ∘ z = marked a i := eq.symm ▸ tipped h.toWatch f u
    funext x
    exact (ite_eq_right (no x)).trans (congrFun old x)
  have rim : r ∘ z = stripe := return_tip h.toWatch u f ⟨_,st,more⟩ read
  have same := h.fixed r (.inr ⟨_,_,st,more,endStep⟩) rim
  have out (x) (out : x ∉ S) : r x = p x := by
    unfold r d
    rw [h.still (h.rim i) out,h.still e out,eq,h.still (h.rim i) out]
  obtain ⟨t,m,pt,lt⟩ := h.witness f g ab u
  rw [← eq] at lt
  have dt : d t = a := by
    have avoid : ¬ (chains H q b).Reachable v t := by
      intro c
      have l := two_colours c
      rw [lt] at l
      exact (show ∀ x a b : Ink, x = 0 ∨ x = b → a ≠ 0 → a ≠ b →
        ¬(a = x ∨ a = x+b) by decide +kernel) _ _ _ pair f.1 ab l
    exact (ite_eq_right avoid).trans lt
  have rt : r t = a ∨ r t = 0 := by
    unfold r Vertex.flip
    rw [dt]
    split <;> simp
  have back : r = p := h.identical f rim same out ⟨t,m,pt,rt⟩
  have good := Vertex.route_proper h.good path
  have same' : d = q := by
    rw [← undo good a (z i)]
    change Vertex.flip H r a (z i) = q
    rw [back,eq]
  have atV : Vertex.flip H q b v v = q v := congrFun same' v
  rw [Vertex.flip,ite_eq_left Reachable.rfl] at atV
  exact g.1 (add_left_cancel (atV.trans (add_zero _).symm))

theorem Rigid.root (h : Rigid H z S p) (e : v ∈ S) (f : Free a) (g : Free b)
    (ab : a ≠ b) (u : Tip i) (w : Tip j) (ij : i ≠ j)
    (pair : q v = 0 ∨ q v = b) (eq : q = Vertex.flip H p a (z i)) :
    (chains H q b).Reachable v (z j) := by
  obtain ⟨t,c⟩ := h.middle e f g ab u pair eq
  have data := two_colours c
  have qt : q (z t) = marked a i t := by
    rw [eq]
    exact congrFun (tipped h.toWatch f u) t
  rw [qt] at data
  obtain ⟨tip,ne⟩ := (show ∀ i t a b x, Tip i → Free a → Free b → a ≠ b →
    x = 0 ∨ x = b → marked a i t = x ∨ marked a i t = x + b → Tip t ∧ i ≠ t
    by decide +kernel) i t a b _ u f g ab pair data
  by_cases tj : t = j
  · exact tj ▸ c
  exact c.trans (eq.symm ▸ must_join h.toWatch f g ab u tip w ne tj ij)

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
