import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalJoint

/-!
# Every fixed query order with arbitrary stopping gives nested omitted sets
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
open MaskPrice MaskPrice.TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p f : Word G → Bool} {ψ : Equiv.Perm G}

def Nested (Q : Word G → Finset (Site G)) := ∀ x y, Q x ⊆ Q y ∨ Q y ⊆ Q x

def Ordered (Q : Word G → Finset (Site G)) :=
  ∃ (order : List (Site G)) (stop : Word G → ℕ),
    ∀ x, Q x = (order.take (stop x)).toFinsetᶜ

theorem ordered_nested {Q : Word G → Finset (Site G)} (h : Ordered Q) : Nested Q := by
  obtain ⟨l,s,hs⟩ := h
  have he {x y} (hle : s x ≤ s y) : Q y ⊆ Q x := by
    rw [hs,hs]
    apply compl_le_compl
    intro i hi
    have hh := (List.take_prefix_take_left (l := l) hle).subset (List.mem_toFinset.mp hi)
    exact List.mem_toFinset.mpr hh
  intro x y
  rcases le_total (s x) (s y) with hle|hle
  · exact Or.inr (he hle)
  exact Or.inl (he hle)

theorem leave_ordered (s : Finset (Site G)) : Ordered (leave f s) := by
  let l := sᶜ.toList ++ s.toList
  refine ⟨l,fun x => if Face f x s then sᶜ.toList.length else l.length,fun x => ?_⟩
  by_cases h : Face f x s
  · simp [leave,h,l]
  simp only [leave,ite_eq_right h,List.take_length]
  simp [l]

theorem nested_upper (a : NZ G) {Q : Word G → Finset (Site G)}
    (hq : Record f Q) (hn : Nested Q) :
    ∃ s, paid a Q ≤ paid a (leave f s) := by
  have he {x y} (hx : (Q x).card = 2) (hy : (Q y).card = 2) : Q x = Q y := by
    rcases hn x y with h|h
    · exact eq_of_subset_of_card_le h (hy.trans hx.symm).le
    exact (eq_of_subset_of_card_le h (hx.trans hy.symm).le).symm
  by_cases h : ∃ x, (Q x).card = 2
  · obtain ⟨x,hx⟩ := h
    refine ⟨Q x,sum_le_sum (fun y _ => ?_)⟩
    by_cases hy : (Q y).card = 2
    · rw [he hx hy,leave,ite_eq_left (hq.face y)]
    simp [unitReward,hy]
  push Not at h
  exact ⟨∅,sum_le_sum fun y _ => by simp [unitReward,h y]⟩

theorem order_iff (a : NZ G) (b : ℕ) :
    FixedMaximum p ψ a b ↔
      (∀ Q, Record (test ψ p) Q → Nested Q → paid a Q ≤ b) ∧
        ∃ Q, Record (test ψ p) Q ∧ Ordered Q ∧ paid a Q = b := by
  constructor
  · rintro ⟨hu,s,hs⟩
    refine ⟨fun Q hq hn => ?_,_,record_leave _ s,leave_ordered _,hs⟩
    obtain ⟨u,he⟩ := nested_upper a hq hn
    exact he.trans (hu u)
  rintro ⟨hu,Q,hq,hn,he⟩
  have hh (s) := hu _ (record_leave _ s) (ordered_nested (leave_ordered _))
  obtain ⟨u,hv⟩ := nested_upper a hq (ordered_nested hn)
  exact ⟨hh,u,le_antisymm (hh u) (he.symm.trans_le hv)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
