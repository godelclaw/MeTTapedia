import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorPadding

/-!
# Charging each path of skipped sites to the split that creates it
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

variable [Fintype I] {A T : Finset (Node I)}

def Ready (T : Finset (Node I)) (a : Node I) :=
  (a.2 = ∅ ∧ Flat a.1) ∨ Step T a.1 a.2

omit [Fintype I] in
theorem Ready.enlarge {a : Node I} (h : Ready A a) (ha : A ⊆ T) : Ready T a :=
  h.imp_right fun he => he.enlarge ha

structure Block (S : Set (Test I)) (f : Test I) (A : Finset (Node I)) : Prop where
  size : A.card ≤ 2*Fintype.card I + 1
  root : (f,scope f) ∈ A
  start : Ready A (f,scope f)
  exits : ∀ a ∈ A, Ready A a ∨ (a.1 ∈ S ∧ a.2 = scope a.1)

theorem Path.exits (hp : Path f U A) (hf : f ∈ S) (ha : A ⊆ T) {a} (he : a ∈ A) :
    Ready T a ∨ (a.1 ∈ S ∧ a.2 = scope a.1) := by
  rcases hp.next a he with rfl|hs
  · exact .inr ⟨hf,rfl⟩
  exact .inl (.inr (hs.enlarge ha))

theorem block (hs : Closed S) (hf : f ∈ S) : ∃ A, Block S f A := by
  by_cases hh : Flat f
  · refine ⟨{(f,scope f)},by simp,mem_singleton_self _,.inl ⟨flat_scope hh,hh⟩,?_⟩
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact .inr ⟨hf,rfl⟩
  obtain ⟨i,hi,he⟩ := hs f hf hh
  obtain ⟨A,hA⟩ := after_split f i false
  obtain ⟨B,hB⟩ := after_split f i true
  let T := insert (f,scope f) (A ∪ B)
  have ha : A ⊆ T := subset_union_left.trans (subset_insert _ _)
  have hb : B ⊆ T := subset_union_right.trans (subset_insert _ _)
  have hr : Ready T (f,scope f) := by
    refine .inr ⟨i,in_scope.mpr hi,?_⟩
    rintro (_|_)
    · exact ha hA.start
    exact hb hB.start
  refine ⟨T,?_,mem_insert_self _ _,hr,?_⟩
  · apply (card_insert_le _ _).trans
    have := card_erase_add_one (in_scope.mpr hi)
    have := card_le_univ (scope f)
    have := card_union_le A B
    have := hA.size
    have := hB.size
    omega
  intro a ha'
  rcases mem_insert.mp ha' with rfl|hh
  · exact .inl hr
  rcases mem_union.mp hh with h|h
  · exact hA.exits (he _) ha h
  exact hB.exits (he _) hb h
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
