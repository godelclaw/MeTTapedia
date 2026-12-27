import MettapediaFourColor.LocalPortShorePassage

/-!
# Splice independent partial matching witnesses along a named crossing
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

/-- Only rows at vertices of R are read. Edges outside R need no interpretation. -/
structure Half (G B : SimpleGraph V) (R : Finset V) : Prop where
  sub : ∀ ⦃i j⦄, i ∈ R → B.Adj i j → G.Adj i j
  hit : ∀ i ∈ R, ∃ j, B.Adj i j
  unique : ∀ ⦃i j k⦄, i ∈ R → B.Adj i j → B.Adj i k → j = k

def Agree (B H : SimpleGraph V) (R : Finset V) :=
  ∀ ⦃i j⦄, i ∈ R → j ∉ R → (B.Adj i j ↔ H.Adj i j)

def Rows (B H : SimpleGraph V) (R : Finset V) :=
  ∀ ⦃i j⦄, i ∈ R → (B.Adj i j ↔ H.Adj i j)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem project (b : Full G B) (R : Finset V) : Half G B R :=
  ⟨fun _ _ _ e => b.sub e,fun i _ => b.hit i,fun _ _ _ _ e f => b.unique e f⟩

omit [DecidableRel G.Adj] in
theorem glue (l : Half G B R) (r : Half G H Rᶜ) (eq : Agree B H R) :
    ∃ K, Full G K ∧ Rows K B R ∧ Rows K H Rᶜ := by
  let K : SimpleGraph V := {
    Adj := fun i j => if i ∈ R then B.Adj i j else H.Adj i j
    symm := by
      constructor
      intro i j
      split_ifs with a b b
      · exact Adj.symm
      · exact fun e => ((eq a b).mp e).symm
      · exact fun e => (eq b a).mpr e.symm
      exact Adj.symm
    loopless := ⟨fun i e => by split at e <;> exact e.ne rfl⟩ }
  have a : Rows K B R := fun _ _ i => by simp [K,i]
  have z : Rows K H Rᶜ := fun _ _ i => by simp [K,Finset.mem_compl.mp i]
  refine ⟨K,⟨⟨?_,?_⟩,?_⟩,a,z⟩
  · intro i j e
    by_cases v : i ∈ R
    · exact l.sub v ((a v).mp e)
    have w := Finset.mem_compl.mpr v
    exact r.sub w ((z w).mp e)
  · intro i j k e f
    by_cases v : i ∈ R
    · exact l.unique v ((a v).mp e) ((a v).mp f)
    have w := Finset.mem_compl.mpr v
    exact r.unique w ((z w).mp e) ((z w).mp f)
  intro i
  by_cases v : i ∈ R
  · exact (l.hit _ v).imp fun _ h => (a v).mpr h
  have w := Finset.mem_compl.mpr v
  exact (r.hit _ w).imp fun _ h => (z w).mpr h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem rows_carry (u : Rows M B R) (c : Carries (G \ B) R x) : Carries (G \ M) R x := by
  refine ⟨c.1,fun S t => c.2 S ⟨t.1,?_⟩⟩
  intro i j e h
  exact t.2 (show (G \ M).Adj i j from ⟨e.1,fun f => e.2 ((u (t.1 h)).mp f)⟩) h

/-- Each side supplies only one matching on its own rows and a local parity test.
The two tests must refer to the same unused gate and matching mask. -/
def Join (G : SimpleGraph V) (R : Finset V) :=
  ∃ B H i j, Half G B R ∧ Half G H Rᶜ ∧ Agree B H R ∧ (G \ B).Adj i j ∧
    Carries (G \ B) R i ∧ Carries (G \ H) Rᶜ j

omit [DecidableRel G.Adj] in
theorem join_iff : Join G R ↔ ∃ B, Full G B ∧ Passage (G \ B) R := by
  constructor
  · rintro ⟨B,H,i,j,l,r,h,e,x,y⟩
    obtain ⟨K,k,u,v⟩ := glue l r h
    exact ⟨K,k,i,j,⟨e.1,fun a => e.2 ((u x.1).mp a)⟩,rows_carry u x,rows_carry v y⟩
  rintro ⟨B,b,i,j,e,x,y⟩
  exact ⟨B,B,i,j,project b _,project b _,fun _ _ _ _ => Iff.rfl,e,x,y⟩

theorem Join.colour (u : Join G R) (g : Geometry G) : TaitColorable G := by
  obtain ⟨_,b,h⟩ := join_iff.mp u
  obtain ⟨K,k⟩ := h.complete g b
  obtain ⟨q,s,t⟩ := state_of_disjoint g b (lift_full k) fun _ _ e f => (k.sub f).2 e
  exact terminal g.triples s t

theorem Join.gain (u : Join G R) (g : Geometry G) (n : Narrow G p D) :
    ∃ q, Better G p q := gain_of_tait g n (u.colour g)

end Shore

end
end FourColor.Augment.Local.Port.Height
