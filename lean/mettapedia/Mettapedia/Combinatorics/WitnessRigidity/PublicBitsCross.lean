import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsVote

/-!
# Opposite promises on two different players
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [DecidableEq I] {s : Finset I} {t : Tree I Bool}
  {p q : I} {b : Bool} {D : Input I Bool → Prop}

def Cross (s : Finset I) (p q : I) (b : Bool) (x : Input I Bool) :=
  Live s x ∧ x p b = true ∧ x q (!b) = true

theorem two (ne : p ≠ q) (hp : p ∈ s) (hq : q ∈ s) (h : Correct t (Cross s p q b)) :
    2 ≤ t.depth := by
  let x : Input I Bool := fun i => if i = p then one b else if i = q then one (!b) else full
  have live : Live s x := by
    intro i hi
    have a : i ≠ p := fun e => hi (e ▸ hp)
    have c : i ≠ q := fun e => hi (e ▸ hq)
    simp [x,a,c]
  have px : x p = one b := by simp [x]
  have qx : x q = one (!b) := by simp [x,ne.symm]
  have no : ¬t.value x := fun a => collision x px qx
    ((h x ⟨live,by simp [px,one],by simp [qx,one]⟩).mp a)
  have piv : Pivotal t {p,q} x center := by
    intro j hj eq
    apply no
    rw [eq]
    have l : Live s (Function.update x j full) := by
      intro i hi
      by_cases e : i = j
      · simp [e]
      rw [Function.update_of_ne e]
      exact live i hi
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · apply (h _ ⟨l,by simp [full],by simp [ne.symm,qx,one]⟩).mpr
      refine ⟨!b,fun i => ?_⟩
      by_cases e : i = j
      · simp [e,full]
      simp [x,e,ite_apply,full,one]
    · apply (h _ ⟨l,by simp [ne,px,one],by simp [full]⟩).mpr
      refine ⟨b,fun i => ?_⟩
      by_cases e : i = j
      · simp [e,full]
      simp [x,e,ite_apply,full,one]
  simpa [ne] using sensitivity piv

theorem promised (ne : p ≠ q) (hp : p ∈ s) (hq : q ∈ s)
    (h : Correct t (Cross s p q b)) : s.card ≤ t.depth := by
  induction t generalizing s with
  | leaf a =>
    have e := two ne hp hq h
    simp [Tree.depth] at e
  | ask i f next ih =>
    by_cases small : s.card ≤ 2
    · exact small.trans (two ne hp hq h)
    have d := child i f next (f full)
    by_cases a : i = p
    · subst i
      have u : Correct (next (f full)) (fun x => Live (s.erase p) x ∧ x q (!b) = true) := by
        apply branch h
        rintro x ⟨l,e⟩
        have v := absent p s l
        exact ⟨⟨live_mono (erase_subset ..) l,by simp [v,full],e⟩,by rw [v]⟩
      have c := card_erase_add_one hp
      have r := vote u (mem_erase.mpr ⟨ne.symm,hq⟩) (by omega)
      omega
    by_cases w : i = q
    · subst i
      have u : Correct (next (f full)) (fun x => Live (s.erase q) x ∧ x p b = true) := by
        apply branch h
        rintro x ⟨l,e⟩
        have v := absent q s l
        exact ⟨⟨live_mono (erase_subset ..) l,e,by simp [v,full]⟩,by rw [v]⟩
      have c := card_erase_add_one hq
      have r := vote u (mem_erase.mpr ⟨ne,hp⟩) (by omega)
      omega
    have u : Correct (next (f full)) (Cross (s.erase i) p q b) := by
      apply branch h
      rintro x ⟨l,e,z⟩
      exact ⟨⟨live_mono (erase_subset ..) l,e,z⟩,by rw [absent i s l]⟩
    have r := ih _ (mem_erase.mpr ⟨Ne.symm a,hp⟩) (mem_erase.mpr ⟨Ne.symm w,hq⟩) u
    have c : s.card - 1 ≤ (s.erase i).card := pred_card_le_card_erase
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
