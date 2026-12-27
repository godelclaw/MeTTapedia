import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsReturn

/-!
# The exact obstruction to allowing singleton lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

open CycleLists ListObstruction ListBranch
variable {p q r : List V}

def Clear (E : V → V → Prop) (A : Finset V) :=
  ∀ u ∈ A, ∀ p v, Seg E u p v → (u::p).Nodup → Straight (u::p) v → v ∉ u::p ∧ v ∉ A

theorem Clear.stop (h : Clear E A) (mu : u ∈ A)
    (core : ∀ i ∈ s, ¬Step E A s i) {p : List V} {v : V}
    (hv : v ∈ s) (sub : ∀ i ∈ p, i ∈ s) (path : Seg E u p v)
    (nd : (u::p).Nodup) (line : Straight (u::p) v) : False := by
  obtain ⟨fresh,out⟩ := h u mu p v path nd line
  obtain ⟨w,hw,edge,straight⟩ := next core hv out (u::p)
  have old : ∀ i ∈ p++[v], i ∈ s := by
    intro i hi
    rcases List.mem_append.mp hi with a | b
    · exact sub i a
    rwa [List.mem_singleton.mp b]
  have add : ((u::p)++[v]).Nodup := nodup_join.mpr
    ⟨nd,by simp,by simpa using fresh⟩
  exact h.stop mu core hw old (grow path edge) add straight
termination_by s.card - p.length
decreasing_by
  have clean : (p++[v]).Nodup := (List.nodup_cons.mp add).2
  have le : (p++[v]).toFinset.card ≤ s.card := card_le_card fun i hi =>
    old i (List.mem_toFinset.mp hi)
  rw [List.toFinset_card_of_nodup clean] at le
  simp only [List.length_append,List.length_singleton] at le ⊢
  omega

theorem Clear.safe (h : Clear E A) : Safe E A := by
  intro s core u hu mu
  have start : ∃ v ∈ s, E u v := by
    by_contra! no
    exact core u hu ⟨fun i hi e => (no i hi e).elim,fun _ => no⟩
  obtain ⟨v,hv,edge⟩ := start
  apply h.stop mu core hv (p := []) (by simp) (by simpa [Seg]) (by simp)
  intro i p eq
  have e := congrArg List.length eq
  simp at e

variable (irr : ∀ i, ¬E i i)
include irr

theorem Extend.safe (h : Extend E A) : Safe E A := by
  apply Clear.safe
  intro u mu p v path nd line
  have fresh := h.fresh mu irr path nd line
  exact ⟨fresh,fun mv => h.apart mu mv path nd fresh⟩

variable [Fintype V] (sym : Std.Symm E)
include sym

theorem recover_iff : Recover E A univ ↔ Safe E A ∧ Sparse E ∧ Bipartite E := by
  rw [← exact_iff sym irr]
  exact ⟨fun h => ⟨(positive_iff.mp h.live).safe irr,h.exact⟩,
    fun h => h.1.recover sym irr h.2 _⟩

theorem positive_exact : Recover E A univ ↔ Positive E A univ ∧ Exact E univ :=
  ⟨fun h => ⟨h.live,h.exact⟩,
    fun h => ((positive_iff.mp h.1).safe irr).recover sym irr h.2 _⟩

theorem positive_plain : Positive E A univ ↔ Safe E A ∧ ∀ x, ∃ y, Row E x y := by
  constructor
  · intro h
    refine ⟨(positive_iff.mp h).safe irr,?_⟩
    intro x
    obtain ⟨y,hy⟩ := h _ (pairs_valid A x)
    exact ⟨y,(test_univ _ _).mp (pairs_iff.mp hy)⟩
  rintro ⟨safe,live⟩
  apply safe.induct (Positive E A) _ (fun _ _ fresh step prev => prev.add sym irr fresh step)
  intro s avoid f hf
  obtain ⟨y,hy⟩ := live (fun i => (f i).1)
  exact ⟨y,(no_marks avoid hf).mpr (((test_univ _ _).mpr hy).mono (subset_univ _))⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
