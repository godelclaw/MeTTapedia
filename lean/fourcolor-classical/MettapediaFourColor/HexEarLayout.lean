import MettapediaFourColor.HexEarAgree

/-!
# Two six-cycles sharing a path of four edges
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W}

/-- The nonzero positions are shared. Apart from this path, the two
graphs meet only through the edge between positions zero. -/
structure Seam (H : SimpleGraph W) (A B : Set W) (z z' : Fin 6 → W) : Prop where
  first : Fence H (insert (z' 0) B) A z
  second : Fence H (insert (z 0) A) B z'
  path : ∀ i, i ≠ 0 → z i = z' i
  join : H.Adj (z 0) (z' 0)

def kept (B : Set W) (z' : Fin 6 → W) := (insert (z' 0) B)ᶜ

theorem Seam.flip (e : Seam H A B z z') : Seam H B A z' z :=
  ⟨e.second,e.first,fun _ n => (e.path _ n).symm,e.join.symm⟩

theorem Seam.hold (e : Seam H A B z z') (i) : z i ∈ kept B z' :=
  (e.first.outside i).1

theorem Seam.only (e : Seam H A B z z') (u : x ∈ kept B z')
    (v : x ∈ kept A z) : ∃ i, i ≠ 0 ∧ z i = x := by
  obtain ⟨i,rfl⟩ := e.first.all x u (fun b => v (.inr b))
  exact ⟨i,fun h => v (.inl (congrArg z h)),rfl⟩

theorem Seam.single (e : Seam H A B z z') (u : x ∉ kept A z)
    (v : y ∉ kept B z') (p : H.Adj x y) : x = z 0 ∧ y = z' 0 := by
  have a : x ∈ insert (z 0) A := not_not.mp u
  have b : y ∈ insert (z' 0) B := not_not.mp v
  exact ⟨a.resolve_right fun g => e.first.cut b g p.symm,
    b.resolve_right fun g => e.second.cut a g p⟩

theorem Seam.covers (e : Seam H A B z z') (x : W) :
    x ∈ kept B z' ∨ x ∈ kept A z := by
  by_cases a : x ∈ kept B z'
  · exact .inl a
  right
  have m : x ∈ insert (z' 0) B := not_not.mp a
  intro b
  rcases (show x ∈ insert (z 0) A from b) with h|h
  · exact e.hold 0 (h ▸ m)
  exact Set.disjoint_left.mp e.first.apart m h

theorem Seam.glue (e : Seam H A B z z') {p q : W → Ink}
    (l : Vertex.Proper (erase H (· ∉ kept B z')) p)
    (r : Vertex.Proper (erase H (· ∉ kept A z)) q) (b : Clasp (p ∘ z) (q ∘ z')) :
    ∃ c, Vertex.Proper H c := by
  let c x := if x ∈ kept B z' then p x else q x
  have left {x} (u : x ∈ kept B z') : c x = p x := ite_eq_left u
  have right {x} (u : x ∈ kept A z) : c x = q x := by
    by_cases v : x ∈ kept B z'
    · obtain ⟨i,n,rfl⟩ := e.only v u
      rw [left v]
      exact (b.2 i n).trans (congrArg q (e.path i n).symm)
    exact ite_eq_right v
  have seam {x y} (u : x ∉ kept A z) (v : y ∉ kept B z') (a : H.Adj x y) :
      c x ≠ c y := by
    obtain ⟨rfl,rfl⟩ := e.single u v a
    rw [left (e.hold _),right (e.flip.hold _)]
    exact b.1
  refine ⟨c,?_⟩
  intro x y g
  by_cases k : x ∈ kept B z' ∧ y ∈ kept B z'
  · rw [left k.1,left k.2]
    exact l ⟨not_not.mpr k.1,not_not.mpr k.2,g⟩
  by_cases t : x ∈ kept A z ∧ y ∈ kept A z
  · rw [right t.1,right t.2]
    exact r ⟨not_not.mpr t.1,not_not.mpr t.2,g⟩
  by_cases u : x ∈ kept A z
  · have v := fun w => t ⟨u,w⟩
    exact (seam v (fun h => k ⟨h,(e.covers y).resolve_right v⟩) g.symm).symm
  exact seam u (fun h => k ⟨(e.covers x).resolve_right u,h⟩) g

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
