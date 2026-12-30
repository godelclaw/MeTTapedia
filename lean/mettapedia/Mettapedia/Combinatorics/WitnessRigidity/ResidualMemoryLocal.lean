import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryHost

/-!
# One state must distinguish exponentially many accepting histories
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section

variable {I Q : Type} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type} {a : A} {r : Bits I → ℕ → A}

variable {C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l k B : ℕ} {paint : I × I → C}

def atLabel (M : Machine I Q) (r : Bits I → ℕ → A) (a : A) :=
  univ.filter fun f => ∃ x t, Wins M x ∧ r x t = a ∧ f = after M x t

theorem mem_label : f ∈ atLabel M r a ↔
    ∃ x t, Wins M x ∧ r x t = a ∧ f = after M x t := by simp [atLabel]

theorem Online.local_bound (hr : Online M r) (a : A) :
    (atLabel M r a).card ≤ 3 ^ (live M r a).card := by
  let T := atLabel M r a
  have hw (f : T) : ∃ x t, Wins M x ∧ r x t = a ∧ f.val = after M x t :=
    mem_label.mp f.property
  choose v u hv using hw
  let code (f : T) (i : live M r a) := trit M (v f) (u f) i
  have hi : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    obtain ⟨hf,hu,ef⟩ := hv f
    obtain ⟨hg,ht,eg⟩ := hv g
    rw [ef,eg]
    exact hr.merge hf hg hu ht fun i hi => congrFun he ⟨i,mem_live.mpr hi⟩
  simpa [T] using Fintype.card_le_of_injective code hi

variable [Fintype A]

theorem bank_bound (M : Machine I Q) (r : Bits I → ℕ → A) :
    Fintype.card (bank M) ≤ (∑ a, (atLabel M r a).card) + 1 := by
  let U := univ.biUnion (atLabel M r)
  have he : (bank M).toFinset ⊆ insert (fun _ => False) U := by
    intro f hf
    rcases realized (Set.mem_toFinset.mp hf) with rfl|⟨x,t,hx,rfl⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨r x t,mem_univ _,mem_label.mpr ⟨x,t,hx,rfl,rfl⟩⟩)
  rw [← Set.toFinset_card]
  exact (card_le_card he).trans ((card_insert_le ..).trans (Nat.add_le_add_right
    card_biUnion_le _))

theorem Hard.hub (h : Hard G side l) (ha : ∀ x, Legal G x → Wins M x)
    (hu : ∀ x, Wins M x → Allowed G x) (r : Bits I → ℕ → A)
    (hb : Fintype.card A ≤ 2^l) :
    ∃ a, 2^(2*l) < (atLabel M r a).card := by
  by_contra! hsmall
  apply (h.costly _ _ ha hu).not_ge
  refine (bank_bound M r).trans ?_
  have h₁ : ∑ a, (atLabel M r a).card ≤ Fintype.card A * 2^(2*l) :=
    by simpa using sum_le_sum (s := (univ : Finset A)) fun a _ => hsmall a
  have h₂ : Fintype.card A * 2^(2*l) ≤ 2^(3*l) := by
    rw [show 3*l = l+2*l by omega,pow_add]
    exact Nat.mul_le_mul_right _ hb
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (h₁.trans h₂) (by apply Nat.succ_le_of_lt; positivity)

theorem Hard.bottleneck (h : Hard G side l) (ha : ∀ x, Legal G x → Wins M x)
    (hu : ∀ x, Wins M x → Allowed G x) (hr : Online M r)
    (hb : Fintype.card A ≤ 2^l) :
    ∃ a, 2^(2*l) < (atLabel M r a).card ∧ l < (live M r a).card := by
  obtain ⟨a,he⟩ := h.hub ha hu r hb
  refine ⟨a,he,?_⟩
  by_contra! hsmall
  apply he.not_ge
  rw [pow_mul]
  exact (hr.local_bound a).trans ((Nat.pow_le_pow_right (by decide : 0 < 3) hsmall).trans
    (Nat.pow_le_pow_left (by decide) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
