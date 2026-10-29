import MettapediaFourColor.FanCapProjectionNative
import MettapediaFourColor.KempeConservedFiber

/-!
# Joint middle choices at two native fan observations

These chromogram controls use the complete edge traces of the displayed
native contraction assignments. Their middle blocks are conserved for every
answer to the specified chromogram. A single shared matching supplies the
changed middle and retains the complete six-edge cap.

The chromograms are admitted matching responses, not asserted to be the
physical component matchings of those two spherical exteriors. Supplying
conservation for an arbitrary trapped class remains open.
-/

namespace FourColor.FanConservedCapConsumers

open Color KempeConservedBlock FanCapProjection

private theorem pair_prefix (bs : List Bool) (a b : Color) (tail : List Color)
    (rest : Chromogram)
    (h : matchg bs (a :: b :: tail) (.push :: .pop0 :: rest)) :
    matchg bs tail rest := by
  cases a <;> cases b <;> simp_all [matchg,matchStep]

private theorem middle_three (bs : List Bool) (a b c : Color) (tail : List Color)
    (rest : Chromogram)
    (h : matchg bs (a :: b :: c :: tail) (.skip :: .push :: .pop1 :: rest)) :
    a + b + c = 0 := by
  cases a <;> simp only [matchg,matchStep,Option.elim,Bool.false_eq_true] at h
  cases b <;> cases c <;> simp_all
  all_goals rfl

private theorem middle_four (bs : List Bool) (a b c d : Color) (tail : List Color)
    (rest : Chromogram)
    (h : matchg bs (a :: b :: c :: d :: tail)
      (.skip :: .skip :: .push :: .pop0 :: rest)) :
    a + b + c + d = 0 := by
  cases a <;> cases b <;>
    simp only [matchg,matchStep,Option.elim,Bool.false_eq_true] at h
  cases c <;> cases d <;> simp_all

namespace Degree7

def embed (i : Fin 3) : Fin 9 := ⟨i.val + 2, by omega⟩
def rank (i : Fin 9) : Fin 3 :=
  if h : 2 ≤ i.val ∧ i.val < 5 then ⟨i.val - 2, by omega⟩ else 0

def field : Fin 9 → Color := fun i =>
  (trace ((fullBoundary FanCapProjectionNative.Degree7.seed
    FanCapProjectionNative.Degree7.middle).map
      FanCapProjectionNative.Degree7.source.val)).getD i.val 0
def block : Finset (Fin 9) := {2,3,4}
def gram : Chromogram :=
  [.push,.pop0,.skip,.push,.pop1,.skip,.skip,.skip,.skip]

theorem initial : matchg [] (List.ofFn field) gram := by decide +kernel

theorem conserved (c : Fin 9 → Color) (accepted : matchg [] (List.ofFn c) gram) :
    total block c = 0 := by
  change matchg [] [c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8] gram at accepted
  have tail := pair_prefix [] (c 0) (c 1) _ _ accepted
  have middle := middle_three [] (c 2) (c 3) (c 4) _ _ tail
  simpa [total,block,add_assoc,add_comm,add_left_comm] using middle

theorem joint_answer : matchg [] (List.ofFn (swap block field)) gram :=
  swap_matches block field gram initial
    (fun c hc => (conserved c hc).trans (conserved field initial).symm)

theorem cap_retained : capWord (List.ofFn (swap block field)) =
    capWord (List.ofFn field) := by decide +kernel
theorem middle_changed : List.ofFn (swap block field) ≠ List.ofFn field := by
  decide +kernel

/-- Every relation conserving the native middle has a closed fibre with
the entire complementary cap and its palette phase fixed. -/
theorem fixed_cap_fiber {P : List Color → Prop} (closed : KempeClosed P)
    (locked : ∀ c, P (List.ofFn c) → total block c = 0) :
    KempeClosed (KempeConservedFiber.fiber P block rank field) := by
  apply KempeConservedFiber.fiber_closed closed block embed rank
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ locked field
  exact KempeConservedFiber.offset_order embed 2 (fun _ => rfl)

end Degree7

namespace Degree8

def embed (i : Fin 4) : Fin 10 := ⟨i.val + 2, by omega⟩
def rank (i : Fin 10) : Fin 4 :=
  if h : 2 ≤ i.val ∧ i.val < 6 then ⟨i.val - 2, by omega⟩ else 0

def field : Fin 10 → Color := fun i =>
  (trace ((fullBoundary FanCapProjectionNative.Degree8.seed
    FanCapProjectionNative.Degree8.middle).map
      FanCapProjectionNative.Degree8.source.val)).getD i.val 0
def block : Finset (Fin 10) := {2,3,4,5}
def gram : Chromogram :=
  [.push,.pop0,.skip,.skip,.push,.pop0,.skip,.skip,.push,.pop0]

theorem initial : matchg [] (List.ofFn field) gram := by decide +kernel

theorem conserved (c : Fin 10 → Color) (accepted : matchg [] (List.ofFn c) gram) :
    total block c = 0 := by
  change matchg [] [c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8,c 9] gram at accepted
  have tail := pair_prefix [] (c 0) (c 1) _ _ accepted
  have middle := middle_four [] (c 2) (c 3) (c 4) (c 5) _ _ tail
  simpa [total,block,add_assoc,add_comm,add_left_comm] using middle

theorem joint_answer : matchg [] (List.ofFn (swap block field)) gram :=
  swap_matches block field gram initial
    (fun c hc => (conserved c hc).trans (conserved field initial).symm)

theorem cap_retained : capWord (List.ofFn (swap block field)) =
    capWord (List.ofFn field) := by decide +kernel
theorem middle_changed : List.ofFn (swap block field) ≠ List.ofFn field := by
  decide +kernel

theorem fixed_cap_fiber {P : List Color → Prop} (closed : KempeClosed P)
    (locked : ∀ c, P (List.ofFn c) → total block c = 0) :
    KempeClosed (KempeConservedFiber.fiber P block rank field) := by
  apply KempeConservedFiber.fiber_closed closed block embed rank
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _ locked field
  exact KempeConservedFiber.offset_order embed 2 (fun _ => rfl)

end Degree8

end FourColor.FanConservedCapConsumers
