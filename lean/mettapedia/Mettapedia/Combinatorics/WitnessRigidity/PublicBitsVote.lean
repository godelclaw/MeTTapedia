import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsVeto

/-!
# A pivotal vote even when one player must hold a specified item
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [DecidableEq I] {s : Finset I} {t : Tree I Bool}
  {p q : I} {b : Bool} {D : Input I Bool → Prop}

/-- As long as another player is free, even the player forced to hold b
can be pivotal for the other item. -/
theorem vote (h : Correct t (fun x => Live s x ∧ x q b = true)) (mem : q ∈ s)
    (size : 2 ≤ s.card) : s.card ≤ t.depth := by
  have n : (s.erase q).Nonempty := by
    rw [← card_pos,card_erase_of_mem mem]
    omega
  obtain ⟨r,hr⟩ := n
  let x : Input I Bool := fun i => if i ∈ s.erase q then one (!b) else full
  let v : Input I Bool := fun i => if i = q then one b else empty
  have live : Live s x := fun i hi => by simp [x,hi]
  have atq : x q b = true := by simp [x,full]
  have yes : hit x := ⟨!b,fun i => by simp [x,ite_apply,one,full]⟩
  apply sensitivity (v := v)
  apply positive h ⟨live,atq⟩ yes
  intro i hi
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hj (e ▸ hi))]
    exact live j hj
  · by_cases e : q = i
    · subst i; simp [v,one]
    rw [Function.update_of_ne e]
    exact atq
  by_cases e : i = q
  · subst i
    exact collision (p := q) (q := r) (b := b) _ (by simp [v])
      (by rw [Function.update_of_ne (mem_erase.mp hr).1]; simp only [x,hr,ite_true])
  simp only [v,e,ite_false]
  exact veto _ _

omit [DecidableEq I] in
theorem live_mono {u : Finset I} (sub : s ⊆ u) {x : Input I Bool} (live : Live s x) :
    Live u x := fun i hi => live i (fun e => hi (sub e))

theorem absent (p : I) (s : Finset I) {x : Input I Bool} (live : Live (s.erase p) x) :
    x p = full := live p (notMem_erase _ _)

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
