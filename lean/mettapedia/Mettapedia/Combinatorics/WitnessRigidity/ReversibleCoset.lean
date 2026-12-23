import Mettapedia.Combinatorics.WitnessRigidity.ReversibleSupport

/-!
# An exact coset criterion for finite memory

Every finite implementation of a relational task can be replaced
without increasing its memory by one on cosets. A coset is admissible
when all its represented states admit some common answer. The group
and the state space can be infinite.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible

open MulAction
open scoped Pointwise

universe u

variable {G : Type u} {X A W M : Type*} [Group G] [MulAction G X]
    {letter : A → G} {x : X} {K : Machine A W M} {good : X → W → Prop}

def admissible (x : X) (good : X → W → Prop) (H : Subgroup G) :=
  ∀ g : G, ∃ w, ∀ h ∈ H, good ((g*h) • x) w

theorem extract [Finite M] (gen : generates letter) (ok : correct letter x good K) :
    ∃ H : Subgroup G, 0 < H.index ∧ H.index ≤ Nat.card M ∧ admissible x good H := by
  obtain ⟨s,hx,sub⟩ := maximal_support gen x K
  obtain ⟨pos,le⟩ := index_bound sub
  refine ⟨stabilizer G s,pos,le,fun g => ?_⟩
  obtain ⟨v,hv⟩ := sub (mem_orbit s g)
  refine ⟨K.answer v,fun h hh => compatible letter x good K ok v _ ?_⟩
  have eq : h • s = s := hh
  rw [hv,mul_smul]
  exact ⟨h • x,eq ▸ (show h • x ∈ h • s from ⟨x,hx,rfl⟩),rfl⟩

namespace Coset

variable (letter : A → G) (H : Subgroup G) (answer : G ⧸ H → W)

def machine : Machine A W (G ⧸ H) where
  start := QuotientGroup.mk 1
  update u a := letter a • u
  answer := answer

theorem walk (l : List A) (q : G ⧸ H) :
    (machine letter H answer).walk q l = product letter l • q := by
  induction l generalizing q with
  | nil => simp [Machine.walk,product]
  | cons a l ih =>
    change (machine letter H answer).walk (letter a • q) l = _
    rw [ih,product,mul_smul]

theorem state (l : List A) :
    (machine letter H answer).walk (machine letter H answer).start l =
      QuotientGroup.mk (product letter l) := by
  rw [walk]
  change product letter l • (QuotientGroup.mk (1 : G) : G ⧸ H) = _
  rw [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one]

theorem implement (ok : admissible x good H) :
    ∃ answer : G ⧸ H → W, correct letter x good (machine letter H answer) := by
  choose out yes using ok
  let read (q : G ⧸ H) := out q.out
  refine ⟨read,fun l => ?_⟩
  rw [state]
  let g := product letter l
  let q : G ⧸ H := QuotientGroup.mk g
  have mem : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  have works := yes q.out _ mem
  rw [mul_inv_cancel_left] at works
  exact works

end Coset

def within (letter : A → G) (x : X) (good : X → W → Prop) (n : ℕ) :=
  ∃ (M : Type u) (_ : Finite M) (K : Machine A W M),
    Nat.card M ≤ n ∧ correct letter x good K

theorem within_iff (gen : generates letter) (n : ℕ) :
    within letter x good n ↔
      ∃ H : Subgroup G, 0 < H.index ∧ H.index ≤ n ∧ admissible x good H := by
  constructor
  · rintro ⟨M,fin,K,bound,ok⟩
    obtain ⟨H,pos,le,h⟩ := extract gen ok
    exact ⟨H,pos,le.trans bound,h⟩
  rintro ⟨H,pos,le,h⟩
  obtain ⟨out,ok⟩ := Coset.implement letter H h
  have fin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero pos.ne'
  exact ⟨G ⧸ H,fin,_,le,ok⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible
