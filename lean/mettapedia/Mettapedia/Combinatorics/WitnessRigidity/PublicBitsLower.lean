import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsMixed

/-!
# Sharp depth lower bound for two possible common items
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {t : Tree I Bool}
  {p q : I} {b : Bool}

theorem leftover (p : I) (size : 3 ≤ Fintype.card I) (f : Letter Bool → Bool)
    (diff : ∀ b, f (one b) ≠ f full) {next : Bool → Tree I Bool}
    (h : Correct (.ask p f next) (fun _ => True)) :
    Fintype.card I < (next (f empty)).depth := by
  let d : Bool → Letter Bool := fun b => if f empty = f full then full else one b
  have key (b : Bool) : f (d b) = f empty := by
    unfold d
    split
    next e => exact e.symm
    next e =>
      have a := diff b
      cases j : f full <;> cases k : f empty <;> cases l : f (one b) <;> simp_all
  let x : Bool → Input I Bool := fun b i => if i = p then d b else one b
  have dom (b : Bool) : f (x b p) = f empty := by simp [x,key]
  have yes (b : Bool) : hit (x b) := ⟨b,fun i => by simp [x,d,ite_apply,full,one]⟩
  have u : Correct (next (f empty)) (fun y => f (y p) = f empty) :=
    branch h _ (fun _ e => ⟨trivial,e⟩)
  have piv (b : Bool) : Pivotal (next (f empty)) univ (x b) (fun _ => empty) := by
    apply positive u (dom b) (yes b)
    intro i _
    refine ⟨?_,veto _ i⟩
    by_cases e : p = i
    · simp [e]
    rw [Function.update_of_ne e,dom]
  have s : 2 ≤ (univ.erase p).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp s
  have ip := (mem_erase.mp hi).1
  have jp := (mem_erase.mp hj).1
  let z : Input I Bool := fun k => if k = i then x true k else x false k
  have no := collision (p := i) (q := j) (b := true) z
    (by simp [z,x,ip]) (by simp [z,x,jp,ne.symm])
  by_contra! depth
  rw [← card_univ] at depth
  have e := tight (piv true) (piv false) depth z (fun k => by dsimp [z]; split <;> simp)
  have stay : f (z p) = f empty := by simp [z,ip.symm,dom]
  exact no ((u z stay).mp (e.symm ▸ (u _ (dom true)).mpr (yes true)))

theorem lower (size : 3 ≤ Fintype.card I) (h : Correct t (fun _ => True)) :
    Fintype.card I + 2 ≤ t.depth := by
  cases t with
  | leaf a =>
    have e := veto_bound h (s := univ) (by rw [card_univ]; omega) (fun _ _ => trivial)
    simp [Tree.depth] at e
  | ask p f next =>
    by_cases diff : ∀ b, f (one b) ≠ f full
    · have a := leftover p size f diff h
      have d := child p f next (f empty)
      omega
    push Not at diff
    obtain ⟨b,eq⟩ := diff
    have u : Correct (next (f full)) (fun x => x p b = true) := by
      apply branch h
      intro x hx
      refine ⟨trivial,?_⟩
      rcases options b (x p) hx with a|a
      · rw [a]
      rw [a,eq]
    have a := one_promise size u
    have d := child p f next (f full)
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
