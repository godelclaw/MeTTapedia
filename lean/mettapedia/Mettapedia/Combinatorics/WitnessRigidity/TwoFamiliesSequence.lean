import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPerfect

/-!
# Counting pairs of fresh observations using skew set pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

structure Serial (W : Finset (Finset I)) (a : ℕ) {n : ℕ}
    (P Q : Fin n → Finset I) : Prop where
  trace : ∀ i, Q i ∈ W
  width : ∀ i, (P i).card ≤ a
  own : ∀ i, Disjoint (P i) (Q i)
  cross : ∀ i j, i < j → ¬ Disjoint (P i) (Q j)

def Listable (W : Finset (Finset I)) (a n : ℕ) :=
  ∃ P Q : Fin n → Finset I, Serial W a P Q

theorem Listable.bound (hh : Listable G a n) (hb : ∀ B ∈ G, B.card ≤ b) :
    n ≤ (b+a).choose b := by
  obtain ⟨P,Q,h⟩ := hh
  have he := skew (P := P) (Q := Q) (L := univ) (fun i _ => h.width i)
    (fun i _ => hb _ (h.trace i)) (fun i _ => h.own i) (fun i _ j _ => h.cross i j)
  rwa [card_univ,Fintype.card_fin,Nat.choose_symm_add,add_comm] at he

theorem Listable.prepend (hh : Listable G a n) (hs : G ⊆ H)
    (hx : X ∈ H) (he : E.card ≤ a) (hd : Disjoint E X)
    (hc : ∀ Y ∈ G, ¬ Disjoint E Y) : Listable H a (n+1) := by
  obtain ⟨P,Q,h⟩ := hh
  refine ⟨Fin.cases E P,Fin.cases X Q,⟨?_,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hs (h.trace i)
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact h.width i
  · intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact h.own i
  intro i j hij
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ j =>
    cases i using Fin.cases with
    | zero => exact hc _ (h.trace j)
    | succ i => exact h.cross i j (Fin.succ_lt_succ_iff.mp hij)

theorem list_rows (h : Rows G C b (b+a)) :
    Listable G (a+1) G.card := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  refine ⟨fun i => C (f i),fun i => (f i).val,⟨fun i => (f i).property,?_,?_,?_⟩⟩
  · intro i
    have := h.budget _ (f i).property
    omega
  · exact fun i => (h.disj _ (f i).property).symm
  intro i j hij hd
  have hn : (f j).val ≠ (f i).val := fun he =>
    hij.ne (f.injective (Subtype.ext he.symm))
  obtain ⟨x,hx,hx'⟩ := h.meets _ (f j).property _ (f i).property hn
  exact disjoint_left.mp hd hx' hx

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
