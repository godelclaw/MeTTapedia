import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeGrowth
import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeArc

/-!
# Preserving isolated families when a leaf is added
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}
variable {B : ℕ}

def Supply (O : Colour → Colour → Prop) (B : ℕ) (E : V → V → Prop) (s : Finset V) :=
  ∃ f : Family O s, B^s.card ≤ f.size^4 ∧ ∀ i, Legal E s (f.word i)

theorem start (O : Colour → Colour → Prop) (B : ℕ) (E : V → V → Prop) :
    Supply O B E ∅ := by
  refine ⟨base O V True,?_,by simp [Legal]⟩
  have eq : (base O V True).size = 1 := by
    change Fintype.card (Fin 1) = _
    rw [Fintype.card_fin]
  simp [eq]

theorem Supply.leaf (h : Supply O B E s) (model : Scheme O B)
    (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (fresh : u ∉ s) (leaf : Leaf E s u) :
    Supply O B E (insert u s) := by
  obtain ⟨f,size,proper⟩ := h
  choose c hc using fun i => leaf.choose (f.word i)
  choose m hm using model.obs
  let g : Family O (insert u s) := {
    I := f.I × Bool
    fi := inferInstance
    word := fun i => Function.update (f.word i.1) u (shade (c i.1) i.2)
    test := fun i => Function.update (f.test i.1) u (m (c i.1) i.2)
    diag := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      simp only [update fresh,f.diag,Prod.mk.injEq]
      by_cases e : i = j
      · subst j
        simp [hm]
      simp [e] }
  refine ⟨g,?_,fun i => Leaf.extend sym irr fresh (hc _) (proper _) _⟩
  have eq : g.size = f.size * 2 := by simp [Family.size,g]
  rw [card_insert_of_notMem fresh,pow_succ,eq,mul_pow]
  exact Nat.mul_le_mul size model.rate.step

theorem cycle (model : Scheme O B) (thin : Thin E s) (sym : Std.Symm E)
    (nd : l.Nodup) (long : 3 ≤ l.length) (h : Closed E l) (sub : l.toFinset ⊆ s)
    (ev : l.length % 2 = 0) : Supply O B E l.toFinset := by
  cases l with
  | nil => simp at long
  | cons u l =>
    obtain ⟨f,n,good⟩ := close model.obs nd model.pick
    refine ⟨f,?_,?_⟩
    · rw [List.toFinset_card_of_nodup nd,n]
      exact model.rate.even l.length long ev
    intro i v hv w hw e
    exact (thin.control sym nd long h (good i) sub v hv w (sub hw) e).2.elim id Ne.symm

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
