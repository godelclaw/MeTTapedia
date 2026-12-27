import Mettapedia.Combinatorics.WitnessRigidity.LeafExtremumClassification

/-!
# Graphs attaining the bound with any number of roots and up to two extra sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness TwoPrice MenuForce
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

structure Model (n : ℕ) where
  X : Type
  V : Type
  fx : Fintype X
  fv : Fintype V
  π : X → V
  A : Finset V
  E : V → V → Prop
  sym : Std.Symm E
  irr : ∀ i, ¬E i i
  marking : Marking π A
  full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card
  size : Fintype.card X + Fintype.card V = n

attribute [instance] Model.fx Model.fv

variable {n : ℕ}

def Model.graph (g : Model n) := leafCut g.π g.E g.sym g.irr

theorem Model.live (g : Model n) : 0 < g.graph.count := by
  rw [Model.graph,g.full]
  positivity

namespace Fan

variable (k u : ℕ)
abbrev Right := Fin k ⊕ Fin u
abbrev Left := (Fin k × Bool) ⊕ Fin u

def parent : Left k u → Right k u
  | .inl p => .inl p.1
  | .inr i => .inr i

def marks : Finset (Right k u) := univ.image Sum.inl

theorem count : (marks k u).card = k := by
  rw [marks,card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]

theorem marking : Marking (parent k u) (marks k u) := by
  constructor
  · rintro (i|i)
    · exact ⟨.inl (i,false),rfl⟩
    exact ⟨.inr i,rfl⟩
  rintro (i|i)
  · exact ⟨fun _ => ⟨.inl (i,false),.inl (i,true),rfl,rfl,by simp⟩,fun _ => by simp [marks]⟩
  constructor
  · simp [marks]
  rintro ⟨a|a,b|b,p,q,ne⟩ <;> simp [parent] at p q
  exact (ne (congrArg Sum.inr (p.trans q.symm))).elim

def centre (v : Right k u) := ∃ i : Fin k, i.val = 0 ∧ v = .inl i

theorem unique {v w} (a : centre k u v) (b : centre k u w) : v = w := by
  obtain ⟨i,p,rfl⟩ := a
  obtain ⟨j,q,rfl⟩ := b
  exact congrArg Sum.inl (Fin.ext (p.trans q.symm))

theorem marked {i} (m : centre k u i) : i ∈ marks k u := by
  obtain ⟨j,_,rfl⟩ := m
  simp [marks]

def edges (i j : Right k u) :=
  (centre k u i ∧ j ∉ marks k u) ∨ (centre k u j ∧ i ∉ marks k u)

theorem symm : Std.Symm (edges k u) := ⟨fun _ _ h => h.symm⟩

theorem irr (i : Right k u) : ¬edges k u i i := by
  rintro (h|h) <;> exact h.2 (marked _ _ h.1)

theorem tree : Rooted (edges k u) (marks k u) := by
  intro t ne
  by_cases all : ∀ i ∈ t, i ∈ marks k u
  · obtain ⟨i,hi⟩ := ne
    have no (j) (hj : j ∈ t) : ¬edges k u i j :=
      fun h => h.elim (fun a => a.2 (all _ hj)) (fun b => b.2 (all _ hi))
    exact ⟨i,hi,fun j hj e => (no j hj e).elim,fun _ => no⟩
  push Not at all
  obtain ⟨i,hi,out⟩ := all
  have move (j) (e : edges k u i j) : centre k u j :=
    e.elim (fun a => (out (marked _ _ a.1)).elim) And.left
  exact ⟨i,hi,fun j _ a l _ b => unique _ _ (move _ a) (move _ b),fun h => (out h).elim⟩

theorem reach (nonzero : 0 < k ∨ u = 0) : Reaches (edges k u) (marks k u) := by
  rintro (i|j)
  · exact ⟨.inl i,by simp [marks],.refl⟩
  have pos : 0 < k := nonzero.resolve_right (by have := j.isLt; omega)
  exact ⟨.inl ⟨0,pos⟩,by simp [marks],.single (.inl ⟨⟨⟨0,pos⟩,rfl,rfl⟩,by simp [marks]⟩)⟩

def model : Model (3*k+2*u) where
  X := Left k u
  V := Right k u
  fx := inferInstance
  fv := inferInstance
  π := parent k u
  E := edges k u
  A := marks k u
  sym := symm k u
  irr := irr k u
  marking := marking k u
  full := cut_max_of_binary (symm k u) (irr k u) (marking k u)
    (by decide : (2:ZMod 2) = 0)
    ((cut_binary (symm k u) (irr k u) (marking k u) (by decide)).mpr (tree k u))
  size := by simp [Left,Right]; omega

theorem shape (low : u ≤ 2) : Shape (model k u).X (model k u).A := by
  change Shape (Left k u) (marks k u)
  simp [Shape,count,Left,Right]
  omega

end Fan

end Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
