import Mettapedia.Combinatorics.WitnessRigidity.PairGroundTransfer

/-!
# Exact maximum order of transversal-critical hypergraphs of fixed transversal number
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

def secondSizes (t d : ℕ) : Set ℕ :=
  {v | ∃ (I : Type) (G : Finset (Finset I)) (C : Finset I → Finset I),
    Rows G C t (t+d) ∧ (core (G.image C)).card = v}

def criticalPrices (t d k : ℕ) : Set ℕ :=
  {v | ∃ (I : Type) (H : Finset (Finset I)),
    Critical H t d ∧ (core H).card + H.card*k = v}

/-- All optimizing complete cores are possible, including saturation. -/
theorem critical_construct (ht : 0 < t) (hm : t < m) (hd : m ≤ t+d) :
    ∃ (I : Type) (G : Finset (Finset I)) (C : Finset I → Finset I),
      Rows G C t (t+d) ∧ Critical (G.image C) t d ∧
      (∀ E ∈ G.image C, E.card = d) ∧ (G.image C).card = m.choose t ∧
      (core (G.image C)).card = gain t (t+d) m + m := by
  obtain ⟨I,U,F,h⟩ := blocks m (t+d-m)
  let G := U.powersetCard t
  let C := edge U F
  have he := Nat.add_sub_of_le hd
  have hr : Rows G C t (t+d) := he ▸ h.rows t
  have hu : core G = U := all_sites ht (hm.le.trans h.size.ge)
  have hc : (core G).card = m := (congrArg card hu).trans h.size
  have hg : G = (core G).powersetCard t := by rw [hu]
  have hw : excess G C = 0 := by
    have hh : (↑G : Set (Finset I)).PairwiseDisjoint (external G C) := by
      intro A ha B hb hn
      change Disjoint (external G C A) (external G C B)
      rw [show external G C A = F A from h.tail ht hm.le ha,
          show external G C B = F B from h.tail ht hm.le hb]
      exact h.apart (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1 hn
    rw [excess,card_biUnion hh,Nat.sub_self]
  refine ⟨I,G,C,hr,hr.critical ht hg (by omega),?_,?_,?_⟩
  · intro E hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact Nat.add_left_cancel ((h.tight ha).trans he)
  · rw [card_image_of_injOn hr.inj]
    exact (card_powersetCard ..).trans (congrArg (·.choose t) h.size)
  rw [hr.second_eq ht hg (by omega)]
  exact h.ground ht hm.le

theorem second_maximum (ht : 2 ≤ t) (hd : cutoff t ≤ t+d) :
    IsGreatest (secondSizes t d) (peak t (t+d) + pivot t (t+d)) := by
  constructor
  · have := cutoff_large ht hd
    have := double_le_pivot (t := t) (D := t+d) (by omega)
    obtain ⟨I,G,C,h,_,_,_,he⟩ := critical_construct (by omega : 0 < t)
      (by omega : t < pivot t (t+d)) (pivot_le ..)
    exact ⟨I,G,C,h,he⟩
  rintro _ ⟨_,_,_,h,rfl⟩
  exact h.second_bound ht hd

theorem critical_trade (ht : 2 ≤ t) (hd : cutoff t ≤ t+d) (k : ℕ) :
    IsGreatest (criticalPrices t d k) (value t (t+d) k) := by
  constructor
  · have := cutoff_large ht hd
    have := double_le_pivot (t := t) (D := t+d+k) (by omega)
    have hm : t < paidOrder t (t+d) k := lt_min (by omega) (by omega)
    have hu : paidOrder t (t+d) k ≤ t+d := min_le_left ..
    obtain ⟨I,G,C,_,h,_,hc,he⟩ := critical_construct (by omega) hm hu
    refine ⟨I,G.image C,h,?_⟩
    rw [he,hc,value,gain,gain,show t+d+k-paidOrder t (t+d) k =
      t+d-paidOrder t (t+d) k+k by omega]
    ring
  rintro _ ⟨_,_,h,rfl⟩
  exact h.reward ht hd k

theorem gallai (ht : 2 ≤ t) (hd : cutoff t ≤ t+d) :
    IsGreatest {v | ∃ (I : Type) (H : Finset (Finset I)), Critical H t d ∧
      (core H).card = v} (peak t (t+d) + pivot t (t+d)) := by
  simpa only [criticalPrices,value,paidOrder,peak,add_zero,min_eq_right (pivot_le ..),
    mul_zero] using critical_trade ht hd 0

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
