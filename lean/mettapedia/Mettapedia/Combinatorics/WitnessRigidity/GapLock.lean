import Mettapedia.Combinatorics.WitnessRigidity.GapHosts
import Mettapedia.Combinatorics.WitnessRigidity.GapFiber

/-!
# An edge label is free exactly when both endpoints are selected
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {L V K : Type*} {D g : ℕ}

abbrev Labels (G : I → I → Prop) (L : Type*) := ↥(arcs G) → L

def locked (G : I → I → Prop) (x : Bits I) := arcs G \ conflicts G x

def restriction (G : I → I → Prop) (L : Type*) (x : Bits I)
    (y : Labels G L) (a : locked G x) : L := y ⟨a.val,(mem_sdiff.mp a.property).1⟩

def near (G : I → I → Prop) (g : ℕ) (x : Bits I) := (conflicts G x).card ≤ g

theorem locked_iff {a : I × I} (ha : a ∈ arcs G) :
    a ∈ locked G x ↔ x a.1 = false ∨ x a.2 = false := by
  rw [locked,mem_sdiff]
  have hg := mem_arcs.mp ha
  simp only [ha,conflicts,mem_filter,mem_univ,hg,true_and]
  cases x a.1 <;> cases x a.2 <;> simp

theorem restriction_eq {y d : Labels G L} :
    restriction G L x y = restriction G L x d ↔
      ∀ a : arcs G, x a.val.1 = false ∨ x a.val.2 = false → y a = d a := by
  constructor
  · intro h a ha
    exact congrFun h ⟨a.val,(locked_iff a.property).mpr ha⟩
  · intro h
    funext a
    have hh := (mem_sdiff.mp a.property).1
    exact h ⟨a.val,hh⟩ ((locked_iff hh).mp a.property)

theorem legal_injective (L : Type*) (hx : Legal G x) :
    Function.Injective (restriction G L x) := by
  intro y d h
  funext a
  refine restriction_eq.mp h a ?_
  cases hi : x a.val.1
  · exact .inl rfl
  · exact .inr (Bool.eq_false_iff.mpr (hx (mem_arcs.mp a.property) hi))

theorem locked_count (G : I → I → Prop) (x : Bits I) :
    (locked G x).card + (conflicts G x).card = (arcs G).card := by
  apply card_sdiff_add_card_eq_card
  exact fun _ h => mem_arcs.mpr (mem_filter.mp h).2.1

variable [Fintype L] [Fintype K]

theorem lock_budget (G : I → I → Prop) (g : ℕ)
    (h : 2^Fintype.card I * Fintype.card K < Fintype.card L ^ (g+1)) :
    (∑ x ∈ univ.filter (fun x => ¬ near G g x),
      Fintype.card K * Fintype.card (↥(locked G x) → L)) < Fintype.card (Labels G L) := by
  have hp : 0 < Fintype.card L := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow (by omega : g+1 ≠ 0)] at h
    omega
  let S := univ.filter (fun x => ¬ near G g x)
  rcases S.eq_empty_or_nonempty with he|he
  · unfold S at he
    simp only [he,sum_empty,Labels,Fintype.card_fun]
    positivity
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => (locked G x).card) he
  have hg : g+1 ≤ (conflicts G x).card := Nat.lt_of_not_ge (mem_filter.mp hx).2
  have hb : (locked G x).card + (g+1) ≤ (arcs G).card :=
    (Nat.add_le_add_left hg _).trans_eq (locked_count G x)
  have hc : S.card ≤ 2^Fintype.card I := (card_le_univ _).trans_eq (by simp [Bits])
  simp only [Fintype.card_fun,Fintype.card_coe,Labels]
  refine lt_of_le_of_lt (sum_le_sum (s := S) (fun y hy =>
    Nat.mul_le_mul_left (Fintype.card K) (Nat.pow_le_pow_right hp (hmax y hy)))) ?_
  rw [sum_const,smul_eq_mul,← mul_assoc]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right hp hb)
  rw [pow_add,mul_comm (Fintype.card L ^ _)]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h) (by positivity)

theorem lock_decode (G : I → I → Prop) (g : ℕ)
    (e : Labels G L → V) (he : Function.Injective e) (F : K → Finset V)
    (h : 2^Fintype.card I * Fintype.card K < Fintype.card L ^ (g+1)) :
    ∃ d, Separates (fun x => Isolation.Success (fiber (restriction G L) e d x) F)
      (fun j => e d ∈ F j) (Legal G) (near G g) := by
  obtain ⟨d,hd⟩ := avoid (restriction G L) e F (near G g) (lock_budget G g h)
  refine ⟨d,fun x k hk => ⟨fun hx => ?_,fun h' => ?_⟩⟩
  · exact (Isolation.alone_success (fiber_alone (legal_injective L hx) e d) F k).mp hk
  · exact by_contra fun hx => hd x hx k ((exposed_iff he).mpr ⟨h',hk⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
