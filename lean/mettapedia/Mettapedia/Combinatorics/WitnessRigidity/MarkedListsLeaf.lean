import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsModel

/-!
# Adding an unmarked leaf or an isolated marked vertex
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

def Step (E : V → V → Prop) (A s : Finset V) (v : V) :=
  Leaf E s v ∧ (v ∈ A → ∀ u ∈ s, ¬E v u)

def Available (E : V → V → Prop) (s : Finset V) (v : V) (y : V → Colour) (c : Colour) :=
  ∀ u ∈ s, E v u → y u ≠ c

theorem Step.mono (h : Step E A s v) (sub : t ⊆ s) : Step E A t v :=
  ⟨fun _ hi a _ hj b => h.1 _ (sub hi) a _ (sub hj) b,fun m _ hi => h.2 m _ (sub hi)⟩

theorem Step.one (h : Step E A s v) (hf : Valid A f) (y : V → Colour) :
    ∃ c, Available E s v y c ∧ admits (f v) c := by
  by_cases mark : v ∈ A
  · have yes : ∃ c, admits (f v) c := by
      by_cases flag : (f v).2 = true
      · exact ⟨(f v).1,by simp [admits,flag]⟩
      exact ⟨shade (f v).1 true,by
        simpa [admits,flag] using (shade_range (f v).1 _).mpr ⟨true,rfl⟩⟩
    obtain ⟨c,hc⟩ := yes
    exact ⟨c,fun i hi e => (h.2 mark i hi e).elim,hc⟩
  obtain ⟨b,hb⟩ := h.1.choose y
  obtain ⟨c,ne,diff⟩ := CycleLists.third b (f v).1
  refine ⟨c,fun i hi e => ?_,by simpa [admits,hf.pair mark] using diff.symm⟩
  exact (hb i hi e).trans_ne ne.symm

theorem Step.identify (h : Step E A s v) (hf : Valid A f) (hg : Valid A g)
    (same : ∀ c, Available E s v y c → (admits (f v) c ↔ admits (g v) c)) :
    f v = g v := by
  by_cases mark : v ∈ A
  · have eq (a b : Colour × Bool)
        (he : ∀ c, admits a c ↔ admits b c) : a = b := by
      unfold admits at he
      decide +revert
    exact eq _ _ (fun c => same c fun i hi e => (h.2 mark i hi e).elim)
  obtain ⟨b,hb⟩ := h.1.choose y
  have law (c : Colour) (ne : b ≠ c) : c ≠ (f v).1 ↔ c ≠ (g v).1 := by
    simpa [admits,hf.pair mark,hg.pair mark] using
      same c (fun i hi e => (hb i hi e).trans_ne ne)
  refine Prod.ext ?_ ((hf.pair mark).trans (hg.pair mark).symm)
  by_contra diff
  by_cases eq : b = (f v).1
  · exact (law _ (eq ▸ diff)).mp (Ne.symm diff) rfl
  exact (law _ eq).mpr diff rfl

theorem Accept.put (h : Accept E s f y) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) {c : Colour} (ok : Available E s v y c) (yes : admits (f v) c) :
    Accept E (insert v s) f (Function.update y v c) := by
  have out (i) (hi : i ∈ s) : i ≠ v := fun eq => fresh (eq ▸ hi)
  constructor
  · intro i hi j hj e
    rcases mem_insert.mp hi with rfl | ha <;> rcases mem_insert.mp hj with rfl | hb
    · exact (irr _ e).elim
    · rw [Function.update_self,Function.update_of_ne (out j hb)]
      exact (ok j hb e).symm
    · rw [Function.update_self,Function.update_of_ne (out i ha)]
      exact ok i ha (sym.symm _ _ e)
    rw [Function.update_of_ne (out i ha),Function.update_of_ne (out j hb)]
    exact h.1 _ ha _ hb e
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · rwa [Function.update_self]
  rw [Function.update_of_ne (out i hi)]
  exact h.2 _ hi

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
