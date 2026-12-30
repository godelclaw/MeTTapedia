import MettapediaFourColor.LocalPortLoomPermute

/-!
# The exact six representatives and their single-step adjacency
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

theorem rows_distinct : Function.Injective row := by
  intro i j e
  have x := (show ∀ a b, (∀ v, row a v = row b v) → a = b by decide +kernel) i j
  exact x (congrFun e)

theorem identified {i j : Fin 6} {p : V → Ink}
    (a : Represents (row i) p) (b : Represents (row j) p) : i = j := by
  obtain ⟨f,inj,rfl⟩ := a
  obtain ⟨g,_,e⟩ := b
  let root : Colour → V := ![0,1,2,4]
  have anchors : ∀ k c, row k (root c) = c := by unfold root; decide +kernel
  have w : f = g := by
    funext c
    have eq := congrFun e (root c)
    simpa only [Function.comp_apply,anchors] using eq
  subst g
  exact rows_distinct (funext fun v => inj (congrFun e v))

def axis (h : Axis) := letter (mate h 0)

theorem walk {i j : Fin 6} (diff : i ≠ j) (h : Axis) (ij : turn i h = j) :
    Vertex.Step support.short (paint i) (paint j) := by
  subst j
  have d := forest i h
  have nonzero : axis h ≠ 0 := (show ∀ a, axis a ≠ 0 by decide +kernel) h
  have along : ∀ a, letter (mate h a) = letter a + axis h :=
    (show ∀ b a, letter (mate b a) = letter a + axis b by decide +kernel) h
  have step : Phase support.short (paint i) (paint (turn i h)) (axis h) := by
    refine ⟨nonzero, (proper (seed _)).proper,fun v => ?_⟩
    by_cases w : row i v = row (turn i h) v
    · exact .inl (congrArg letter w)
    · exact .inr ((along _).symm.trans (congrArg letter (d.1 v w).2))
  have tie (v : V) (ne : paint i v ≠ paint (turn i h) v) :
      (Vertex.chains support.short (paint i) (axis h)).Reachable v (root i h 2) := by
    have e : row i v ≠ row (turn i h) v := fun f => ne (congrArg letter f)
    have m := d.tied along v
    simpa only [paint,mark,(d.1 v e).1, Bool.false_eq_true,e,↓reduceIte] using m
  have moved : ∃ v, row i v ≠ row (turn i h) v := by
    by_contra! e
    exact diff (rows_distinct (funext e))
  obtain ⟨v,ne⟩ := moved
  have b : paint i v ≠ paint (turn i h) v := fun t => ne (distinct t)
  exact ⟨_,nonzero,v,one_component (proper (seed i)).proper step b
    fun u w => (tie v b).trans (tie u w).symm⟩

theorem reach (i : Fin 6) : Vertex.Route support.short (paint 0) (paint i) := by
  have a : Vertex.Route support.short (paint 0) (paint 1) :=
    .single (walk (by decide) 0 (by decide))
  have b : Vertex.Route support.short (paint 0) (paint 2) :=
    .tail a (walk (by decide) 1 (by decide))
  have c : Vertex.Route support.short (paint 0) (paint 5) :=
    .single (walk (by decide) 2 (by decide))
  fin_cases i
  · exact .refl
  · exact a
  · exact b
  · exact .tail b (walk (by decide) 0 (by decide))
  · exact .tail c (walk (by decide) 0 (by decide))
  · exact c

variable (n : Bool → ℕ)

def cover (k : Fin 6) := paint k ∘ support.fold n

theorem change {i j : Fin 6} (diff : i ≠ j) (h : Axis) (ij : turn i h = j) :
    Vertex.Step (outside n) (cover n i) (cover n j) :=
  (closed.step (seed i)).mpr ⟨walk diff h ij,rfl⟩

theorem orbit {q : W n → Ink} :
    Vertex.Route (outside n) (initial n) q ↔
      ∃ k i a, q = rename i a ∘ cover n k := by
  constructor
  · intro path
    obtain ⟨_,⟨k,g,inj,eq⟩,rep⟩ := (closed.route (seed 0)).mp path
    obtain ⟨i,a,r⟩ := coordinatize inj
    refine ⟨k,i,a,?_⟩
    rw [rep,eq]
    exact funext fun _ => (r _).symm
  · rintro ⟨k,i,a,rfl⟩
    have first : Vertex.Route (outside n) (initial n) (cover n k) :=
      (closed.route (seed 0)).mpr ⟨reach k,seed k,rfl⟩
    exact first.trans (name_route (closed.extend (seed k) n).proper i a)

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
