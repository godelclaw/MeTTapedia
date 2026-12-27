import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsCross

/-!
# After the first promise, every second split still costs at least a full round
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {t : Tree I Bool}
  {p q : I} {b : Bool}

theorem third (p q : I) (size : 3 ≤ Fintype.card I) : ∃ r, r ≠ p ∧ r ≠ q := by
  by_contra! h
  have sub : (univ : Finset I) ⊆ {p,q} := by
    intro i _
    by_cases e : i = p
    · simp [e]
    simp [h i e]
  have e := (card_le_card sub).trans card_le_two
  rw [card_univ] at e
  omega

theorem mixed (ne : p ≠ q) {r : I} (rp : r ≠ p) (rq : r ≠ q)
    (u : Letter Bool) (hu : u (!b) = true)
    (h : Correct t (fun x => x p b = true ∧ (x q = u ∨ x q = one b))) :
    Fintype.card I ≤ t.depth := by
  let x : Input I Bool := fun i => if i = p then full else if i = q then u else one (!b)
  let v : Input I Bool := fun i => if i = p ∨ i = q then one b else empty
  have a : x p b = true := by simp [x,full]
  have c : x q = u := by simp [x,ne.symm]
  have d : x r = one (!b) := by simp [x,rp,rq]
  have yes : hit x := ⟨!b,fun i => by simp [x,ite_apply,full,hu,one]⟩
  rw [← card_univ]
  apply sensitivity (v := v)
  apply positive h ⟨a,.inl c⟩ yes
  intro i _
  by_cases ip : i = p
  · subst i
    exact ⟨⟨by simp [v,one],.inl (by rw [Function.update_of_ne ne.symm,c])⟩,
      collision (p := p) (q := r) (b := b) _ (by simp [v]) (by rw [Function.update_of_ne rp,d])⟩
  by_cases iq : i = q
  · subst i
    exact ⟨⟨by rw [Function.update_of_ne ne,a],.inr (by simp [v])⟩,
      collision (p := q) (q := r) (b := b) _ (by simp [v]) (by rw [Function.update_of_ne rq,d])⟩
  exact ⟨⟨by rw [Function.update_of_ne (Ne.symm ip),a],
    .inl (by rw [Function.update_of_ne (Ne.symm iq),c])⟩,
    by simp only [v,ip,iq,or_self,ite_false]; exact veto _ _⟩

theorem options (b : Bool) (u : Letter Bool) (h : u b = true) : u = full ∨ u = one b := by
  cases e : u (!b)
  · right
    funext c
    cases b <;> cases c <;> simp_all [one]
  left
  funext c
  cases b <;> cases c <;> simp_all [full]

theorem one_promise (size : 3 ≤ Fintype.card I)
    (h : Correct t (fun x => x p b = true)) : Fintype.card I < t.depth := by
  let s := univ.erase p
  have n : s.card + 1 = Fintype.card I := by
    rw [← card_univ]
    exact card_erase_add_one (mem_univ _)
  have fsize : 2 ≤ s.card := by omega
  cases t with
  | leaf a =>
    have e := veto_bound h fsize (fun x l => by rw [absent p _ l]; rfl)
    simp [Tree.depth] at e
  | ask q f next =>
    by_cases ne : p = q
    · subst q
      have u : Correct (next (f full)) (Live s) := by
        apply branch h
        intro x hx
        rw [absent p univ hx]
        exact ⟨rfl,rfl⟩
      have e := veto_bound u fsize (fun _ hx => hx)
      have d := child p f next (f full)
      omega
    by_cases eq : f (one (!b)) = f full
    · have u : Correct (next (f full)) (Cross univ p q b) := by
        apply branch h
        intro x hx
        refine ⟨hx.2.1,?_⟩
        rcases options (!b) (x q) hx.2.2 with a|a
        · rw [a]
        rw [a,eq]
      have r := promised ne (mem_univ _) (mem_univ _) u
      rw [card_univ] at r
      exact r.trans_lt (child q f next _)
    obtain ⟨r,rp,rq⟩ := third p q size
    have same : ∃ u : Letter Bool, u (!b) = true ∧ f u = f (one b) := by
      by_cases a : f full = f (one b)
      · exact ⟨full,rfl,a⟩
      refine ⟨one (!b),by simp [one],?_⟩
      cases j : f full <;> cases k : f (one b) <;> cases l : f (one (!b)) <;> simp_all
    obtain ⟨u,hu,eu⟩ := same
    have e : Correct (next (f (one b))) (fun x => x p b = true ∧ (x q = u ∨ x q = one b)) := by
      apply branch h
      rintro x ⟨hx,hx'⟩
      refine ⟨hx,?_⟩
      rcases hx' with z|z
      · rw [z,eu]
      rw [z]
    exact (mixed ne rp rq u hu e).trans_lt (child ..)

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
