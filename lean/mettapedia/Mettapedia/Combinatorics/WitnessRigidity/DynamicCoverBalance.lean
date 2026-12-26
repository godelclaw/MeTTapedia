import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverDAG

/-!
# Balancing live gates without smoothing a circuit

At an accepted input, designate variables whose individual flip is
fatal. A live choice cannot lose any such variable from its scope.
A conjunction divides the marked variables, so a sufficiently large
scope has a live child retaining at least half the marks. This gives
balanced live gates with no gate duplication.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset

variable {I G R : Type*} [DecidableEq I]

def flipAt (i : I) (x : I → Bool) : I → Bool :=
  fun j => if j = i then !(x j) else x j

def Sensitive (F : (I → Bool) → Prop) (mark : R → I) (x : I → Bool) :=
  ∀ r, ¬ F (flipAt (mark r) x)

namespace DAG
variable {limit m : ℕ} (C : DAG I G limit) {g h k : G}
  {F : (I → Bool) → Prop} {x : I → Bool} {mark : R → I}

theorem flip_outside (yes : C.yes g x) {i : I} (outside : i ∉ C.scope g) :
    C.yes g (flipAt i x) := by
  apply C.reads g x _ _ yes
  intro j hj
  have ne : j ≠ i := fun e => outside (e ▸ hj)
  simp [flipAt, ne]

theorem root_contains (ok : C.yes g = F) (sat : F x) (critical : Sensitive F mark x)
    (r : R) : mark r ∈ C.scope g := by
  by_contra out
  apply critical r
  rw [← ok]
  exact C.flip_outside (ok.symm ▸ sat) out

theorem choice_contains (live : C.Live F g x) (critical : Sensitive F mark x)
    (yes : C.yes h x) (pass : ∀ z, C.yes h z → C.yes g z)
    (r : R) (inside : mark r ∈ C.scope g) : mark r ∈ C.scope h := by
  by_contra out
  have sat := live.2 _ (pass _ (C.flip_outside yes out))
  apply critical r
  have eq : splice (C.mask g) (flipAt (mark r) x) x = flipAt (mark r) x := by
    funext j
    by_cases e : j = mark r
    · simp [splice, mask, e, inside]
    · simp [splice, flipAt, e]
  rwa [eq] at sat

variable [Fintype R]

def marks (mark : R → I) (g : G) : Finset R := univ.filter fun r => mark r ∈ C.scope g

theorem marks_card (inj : Function.Injective mark) (g : G) :
    (C.marks mark g).card ≤ (C.scope g).card := by
  rw [← card_image_of_injective _ inj]
  exact card_le_card (image_subset_iff.mpr fun r hr => (mem_filter.mp hr).2)

theorem weight_children [DecidableEq R]
    (mark : R → I) (whole : ∀ i, i ∈ C.scope g ↔ i ∈ C.scope h ∨ i ∈ C.scope k) :
    (C.marks mark g).card ≤ (C.marks mark h).card + (C.marks mark k).card := by
  have eq : C.marks mark g = C.marks mark h ∪ C.marks mark k := by
    ext r
    simp [marks, whole]
  rw [eq]
  exact card_union_le _ _

theorem balanced [DecidableEq R] (inj : Function.Injective mark)
    (critical : Sensitive F mark x) (cap : limit ≤ 4*m)
    (g : G) (live : C.Live F g x) (large : 2*m ≤ (C.marks mark g).card) :
    ∃ b, 2*m ≤ (C.marks mark b).card ∧ (C.marks mark b).card ≤ 4*m ∧ C.Live F b x := by
  induction g using WellFounded.induction (measure C.level).wf with
  | h g ih =>
    by_cases small : (C.marks mark g).card ≤ 4*m
    · exact ⟨g, large, small, live⟩
    cases C.rules g with
    | leaf size _ => exact (small ((C.marks_card inj g).trans (size.trans cap))).elim
    | choice choose =>
      obtain ⟨h, lt, sub, good, pass⟩ := choose x live.1
      refine ih h lt (C.descend_choice live sub good pass) (large.trans (card_le_card ?_))
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, C.choice_contains live critical good pass r
        (mem_filter.mp hr).2⟩
    | both h k lh lk disj whole test =>
      have bound := C.weight_children mark whole
      by_cases big : 2*m ≤ (C.marks mark h).card
      · exact ih h lh (C.descend_both live
          (fun i hi => (whole i).mpr (.inl hi)) disj test) big
      · have rev : ∀ y, C.yes g y ↔ C.yes k y ∧ C.yes h y :=
          fun y => (test y).trans and_comm
        exact ih k lk (C.descend_both live
          (fun i hi => (whole i).mpr (.inr hi)) disj.symm rev) (by omega)

theorem from_root [DecidableEq R] (inj : Function.Injective mark)
    (critical : Sensitive F mark x) (cap : limit ≤ 4*m)
    (size : 2*m ≤ Fintype.card R) (ok : C.yes g = F) (sat : F x) :
    ∃ b, 2*m ≤ (C.marks mark b).card ∧ (C.marks mark b).card ≤ 4*m ∧ C.Live F b x := by
  have all : C.marks mark g = univ := by
    ext r
    simp [marks, C.root_contains ok sat critical]
  exact C.balanced inj critical cap g (C.live_root ok sat) (by rwa [all, card_univ])

end DAG
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
