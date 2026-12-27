import Mettapedia.Combinatorics.WitnessRigidity.PublicBitsTree

/-!
# Vetoes and the depth of a section with at least two free players
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I : Type*} [DecidableEq I] {s : Finset I} {t : Tree I Bool}
  {p q : I} {b : Bool} {D : Input I Bool → Prop}

def empty : Letter Bool := fun _ => false
def one (b : Bool) : Letter Bool := fun i => decide (i = b)

def Correct (t : Tree I Bool) (D : Input I Bool → Prop) :=
  ∀ x, D x → (t.value x ↔ hit x)

omit [DecidableEq I] in
theorem branch {i : I} {f : Letter Bool → Bool} {next : Bool → Tree I Bool}
    (h : Correct (.ask i f next) D) (v : Bool)
    {E : Input I Bool → Prop} (inc : ∀ x, E x → D x ∧ f (x i) = v) : Correct (next v) E := by
  intro x hx
  obtain ⟨a,b⟩ := inc x hx
  simpa only [Tree.value,b] using h x a

theorem veto (x : Input I Bool) (i : I) : ¬hit (Function.update x i empty) := by
  rintro ⟨a,ok⟩
  simpa [empty] using ok i

theorem positive (h : Correct t D) {x v : Input I Bool} (live : D x) (yes : hit x)
    (flips : ∀ i ∈ s, D (Function.update x i (v i)) ∧ ¬hit (Function.update x i (v i))) :
    Pivotal t s x v := by
  intro i hi eq
  have a := (h x live).mpr yes
  rw [eq] at a
  exact (flips i hi).2 ((h _ (flips i hi).1).mp a)

omit [DecidableEq I] in
theorem collision (x : Input I Bool) (ha : x p = one b) (hb : x q = one (!b)) : ¬ hit x := by
  rintro ⟨c,ok⟩
  have a : c = b := by simpa [ha,one] using ok p
  have d : c = !b := by simpa [hb,one] using ok q
  exact (Bool.not_eq_self _).mp (d.symm.trans a)

theorem veto_bound (h : Correct t D) (size : 2 ≤ s.card)
    (ok : ∀ x, Live s x → D x) : s.card < t.depth := by
  by_contra! depth
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  let x : Bool → Input I Bool := fun b k => if k ∈ s then one b else full
  have live (b : Bool) : Live s (x b) := fun k hk => by simp [x,hk]
  have piv (b : Bool) : Pivotal t s (x b) (fun _ => empty) := by
    refine positive h (ok _ (live b)) ⟨b,fun k => ?_⟩ ?_
    · simp [x,ite_apply,one,full]
    intro k hk
    refine ⟨ok _ (fun l hl => ?_),veto _ k⟩
    rw [Function.update_of_ne (show l ≠ k from fun e => hl (e ▸ hk))]
    exact live b l hl
  let z : Input I Bool := fun k => if k = i then x true k else x false k
  have hz : Live s z := by
    intro k hk
    simp [z,live _ _ hk]
  have e := tight (piv true) (piv false) depth z (fun k => by dsimp [z]; split <;> simp)
  have no := collision (p := i) (q := j) (b := true) z
    (by simp [z,x,hi]) (by simp [z,x,hj,ne.symm])
  apply no
  apply (h _ (ok z hz)).mp
  rw [e]
  apply (h _ (ok _ (live true))).mpr
  exact ⟨true,fun k => by simp [x,ite_apply,one,full]⟩

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
