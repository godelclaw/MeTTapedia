import Mettapedia.Combinatorics.WitnessRigidity.DisclosureLate

/-!
# When the budget is itself disclosed late

The witnesses are pairs (stage, bit). At its own deadline a stage releases
at most one bit at each input. One tick later it releases both. Despite
monotonicity and a two-label bound at every deadline, the conflicts of a
single summary valid at all deadlines can realize any finite graph.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
variable {X : Type*} {m r : ℕ}

def fee (d : Fin m → X → Option Bool) (x : X) (w : Fin m × Bool) :=
  w.1.val + 1 + if d w.1 x = some w.2 then 0 else 1

def due (d : Fin m → X → Option Bool) (i : Fin m) (x : X) :=
  univ.filter (fun w => fee d x w ≤ i.val+1)

theorem due_mono (d : Fin m → X → Option Bool) (x : X) :
    Monotone (fun i => due d i x) := by
  intro i j le w h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans (Nat.succ_le_succ le)⟩

theorem mem_due (d : Fin m → X → Option Bool) (i j : Fin m) (x : X) (b : Bool) :
    (j,b) ∈ due d i x ↔ j < i ∨ (i = j ∧ d i x = some b) := by
  rw [due,mem_filter]
  simp only [mem_univ,true_and,fee]
  by_cases eq : i = j
  · subst j; split <;> simp_all
  · simp only [eq,false_and,or_false]; split <;> omega

theorem due_le (d : Fin m → X → Option Bool) (i : Fin m) (x y : X) :
    due d i x ≤ due d i y ↔ d i x = none ∨ d i x = d i y := by
  constructor
  · intro h
    cases e : d i x with
    | none => exact .inl rfl
    | some b =>
      have mem : (i,b) ∈ due d i x := (mem_due ..).mpr (.inr ⟨rfl,e⟩)
      have good := (mem_due d i i y b).mp ((show due d i x ⊆ due d i y from h) mem)
      exact .inr ((good.resolve_left (lt_irrefl _)).2.symm)
  · rintro h ⟨j,b⟩ hw
    rw [mem_due] at hw ⊢
    rcases hw with lt | ⟨eq,hx⟩
    · exact .inl lt
    · exact .inr ⟨eq,(h.resolve_left (by simp [hx])).symm.trans hx⟩

variable [Finite X] [NeZero m]

theorem fixed_deadline (d : Fin m → X → Option Bool) (i : Fin m) :
    Late (due d i) (fun _ => True) 2 := by
  rw [late_chains (fun _ _ => trivial)]
  refine ⟨fun x => if d i x = some true then 1 else 0,fun x y eq => ?_⟩
  rw [due_le,due_le]
  cases hx : d i x with
  | none => exact .inl (.inl rfl)
  | some a =>
    cases hy : d i y with
    | none => exact .inr (.inl rfl)
    | some b => cases a <;> cases b <;> simp_all

/-- The same label must work before either the deadline or the menu is known. -/
def Uniform (d : Fin m → X → Option Bool) (r : ℕ) :=
  ∃ e : X → Fin r, ∀ i, Serves (due d i) (fun _ => True) e

theorem uniform_iff (d : Fin m → X → Option Bool) :
    Uniform d r ↔ ∃ e : X → Fin r, ∀ i x y, e x = e y →
      d i x = none ∨ d i y = none ∨ d i x = d i y := by
  apply exists_congr
  intro e
  apply forall_congr'
  intro i
  rw [serves_iff e (fun _ _ => trivial)]
  simp only [due_le]
  grind

open scoped Classical in
/-- Give one partial binary demand for each edge in a graph presentation.
Repeated edges and loops are harmless. -/
noncomputable def edgeBit (edges : Fin m → X × X) (i : Fin m) (x : X) : Option Bool :=
  if x = (edges i).1 then some true else if x = (edges i).2 then some false else none

theorem graph_iff (edges : Fin m → X × X) :
    Uniform (edgeBit edges) r ↔
      ∃ c : X → Fin r, ∀ i, (edges i).1 ≠ (edges i).2 →
        c (edges i).1 ≠ c (edges i).2 := by
  rw [uniform_iff]
  apply exists_congr
  intro c
  constructor
  · intro h i ne eq
    have := h i _ _ eq
    simp [edgeBit,Ne.symm ne] at this
  · intro h i x y eq
    specialize h i
    unfold edgeBit
    split_ifs <;> grind

/-- For total binary demands, agreeing at every deadline recovers the
whole demand vector, although only one bit at a time is exposed. -/
theorem vector_iff (d : X → Fin m → Bool) :
    Uniform (fun i x => some (d x i)) r ↔
      Choice.recovers (fun _ => ()) d r := by
  rw [uniform_iff]
  apply exists_congr
  intro e
  simp only [reduceCtorEq,false_or,Option.some.injEq]
  exact ⟨fun h x y _ eq => funext (fun i => h i x y eq),
    fun h i x y eq => congrFun (h x y trivial eq) i⟩

theorem all_bits :
    Uniform (fun i (x : Fin m → Bool) => some (x i)) r ↔ 2 ^ m ≤ r := by
  rw [vector_iff (fun x => x)]
  constructor
  · rintro ⟨e,h⟩
    have inj : Function.Injective e := fun _ _ he => h _ _ rfl he
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective e inj
  · intro b
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin r) by
        simpa [Fintype.card_fun] using b)
    exact ⟨e,fun _ _ _ he => e.injective he⟩

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
