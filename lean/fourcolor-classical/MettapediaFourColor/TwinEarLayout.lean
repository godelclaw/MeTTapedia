import MettapediaFourColor.TwinEarAgree
import MettapediaFourColor.HexEarSupply

/-!
# Colouring two overlapping paths with two pairs of tips
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

namespace Twin

def bank (B : Set W) (z : Fin 6 → W) := insert (z 0) (insert (z 3) B)
def sideSet (B : Set W) (z : Fin 6 → W) := (bank B z)ᶜ

/-- Two hexagons agree on the paths 1–2 and 4–5. On the other two
positions they give pairs of adjacent vertices. -/
structure Slide (H : SimpleGraph W) (A B : Set W) (z z' : Fin 6 → W) : Prop where
  first : Fence H (bank B z') A z
  second : Fence H (bank A z) B z'
  path : ∀ i, i ≠ 0 → i ≠ 3 → z i = z' i
  join : H.Adj (z 0) (z' 0)
  next : H.Adj (z 3) (z' 3)
  left : ¬ H.Adj (z 0) (z' 3)
  right : ¬ H.Adj (z 3) (z' 0)

theorem Slide.flip (e : Slide H A B z z') : Slide H B A z' z :=
  ⟨e.second,e.first,fun _ n d => (e.path _ n d).symm,e.join.symm,e.next.symm,
    fun h => e.right h.symm,fun h => e.left h.symm⟩

theorem Slide.hold (e : Slide H A B z z') (i) : z i ∈ sideSet B z' :=
  (e.first.outside i).1

theorem Slide.frame (e : Slide H A B z z') : Frame H A B (bank B z') (bank A z) z z' :=
  ⟨e.first,e.second,fun _ h => h.imp_right Or.inr,e.join⟩

theorem Slide.only (e : Slide H A B z z') (u : x ∈ sideSet B z')
    (v : x ∈ sideSet A z) : ∃ i, i ≠ 0 ∧ i ≠ 3 ∧ z i = x := by
  obtain ⟨i,rfl⟩ := e.first.all x u (fun b => v (.inr (.inr b)))
  exact ⟨i,fun h => v (.inl (congrArg z h)),fun h => v (.inr (.inl (congrArg z h))),rfl⟩

theorem Slide.single (e : Slide H A B z z') (u : x ∉ sideSet A z)
    (v : y ∉ sideSet B z') (p : H.Adj x y) :
    (x = z 0 ∧ y = z' 0) ∨ (x = z 3 ∧ y = z' 3) := by
  have a : x ∈ bank A z := not_not.mp u
  have b : y ∈ bank B z' := not_not.mp v
  have l := fun g => e.first.cut b g p.symm
  have r := fun g => e.second.cut a g p
  rcases a with rfl|rfl|m <;> rcases b with rfl|rfl|n <;>
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | exact (l m).elim |
      exact (r n).elim | exact (e.left p).elim | exact (e.right p).elim

theorem Slide.covers (e : Slide H A B z z') (x : W) :
    x ∈ sideSet B z' ∨ x ∈ sideSet A z := by
  by_cases a : x ∈ sideSet B z'
  · exact .inl a
  right
  have m : x ∈ bank B z' := not_not.mp a
  intro b
  rcases (show x ∈ bank A z from b) with h|h|h
  · exact e.hold 0 (h ▸ m)
  · exact e.hold 3 (h ▸ m)
  exact Set.disjoint_left.mp e.first.apart m h

theorem Slide.glue (e : Slide H A B z z') {p q : W → Ink}
    (l : Vertex.Proper (erase H (· ∉ sideSet B z')) p)
    (r : Vertex.Proper (erase H (· ∉ sideSet A z)) q) (b : Clasp (p ∘ z) (q ∘ z')) :
    ∃ c, Vertex.Proper H c := by
  let c x := if x ∈ sideSet B z' then p x else q x
  have left {x} (u : x ∈ sideSet B z') : c x = p x := ite_eq_left u
  have right {x} (u : x ∈ sideSet A z) : c x = q x := by
    by_cases v : x ∈ sideSet B z'
    · obtain ⟨i,n,d,rfl⟩ := e.only v u
      rw [left v]
      exact (b.2.2 i n d).trans (congrArg q (e.path i n d).symm)
    exact ite_eq_right v
  have seam {x y} (u : x ∉ sideSet A z) (v : y ∉ sideSet B z') (a : H.Adj x y) :
      c x ≠ c y := by
    rcases e.single u v a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [left (e.hold _),right (e.flip.hold _)]
    · exact b.1
    exact b.2.1
  refine ⟨c,?_⟩
  intro x y g
  by_cases k : x ∈ sideSet B z' ∧ y ∈ sideSet B z'
  · rw [left k.1,left k.2]
    exact l ⟨not_not.mpr k.1,not_not.mpr k.2,g⟩
  by_cases t : x ∈ sideSet A z ∧ y ∈ sideSet A z
  · rw [right t.1,right t.2]
    exact r ⟨not_not.mpr t.1,not_not.mpr t.2,g⟩
  by_cases u : x ∈ sideSet A z
  · have v := fun w => t ⟨u,w⟩
    exact (seam v (fun h => k ⟨h,(e.covers y).resolve_right v⟩) g.symm).symm
  exact seam u (fun h => k ⟨(e.covers x).resolve_right u,h⟩) g

end Twin

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
