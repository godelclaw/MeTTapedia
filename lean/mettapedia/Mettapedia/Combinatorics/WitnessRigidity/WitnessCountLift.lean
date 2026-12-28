import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountTrim

/-!
# The threshold depends on the gate count alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {S : Pool X} {V : X × (I → Bool) → Bool}

theorem factor (R : Finset I)
    (he : ∀ x w, V (x,w) = V (expand R (x,fun i => w i.val))) (x : X) :
    (accepts V x).card =
      (accepts (V ∘ expand R) x).card * 2^(Fintype.card I - R.card) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ R) (fun _ => Bool)
  have hc : Fintype.card ({i // i ∉ R} → Bool) = 2^(Fintype.card I - R.card) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype_compl,Fintype.card_coe]
  rw [← hc,← card_univ,← card_product]
  apply card_bij (fun w _ => e w)
  · intro w hw
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    exact (he x w).symm.trans (mem_filter.mp hw).2
  · exact fun _ _ _ _ he => e.injective he
  intro z hz
  obtain ⟨w,rfl⟩ := e.surjective z
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,(he x w).trans (mem_filter.mp (mem_product.mp hz).1).2⟩,rfl⟩

def charge (q t : ℕ) := (q-1)*(14*t+23)+5

theorem charge_le (h : m ≤ t+1) : price q (5*t) m ≤ charge q t := by
  unfold price charge
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

variable {D : X → Bool}

theorem Floor.gates (h : Floor S p D b) (hp : p.Prime) (x₀ : X)
    (hv : Full (ports S (raw I)) V t)
    (hV : ∀ x, D x = true ↔ (accepts V x).card = 0)
    (hc : charge (p^r) t + overhead p ≤ b) :
    ∃ x, D x = false ∧ p^r ∣ (accepts V x).card ∧ p^r ≤ (accepts V x).card := by
  obtain ⟨R,hr,ht,he⟩ := trim x₀ hv
  have hh (x) : D x = true ↔ (accepts (V ∘ expand R) x).card = 0 := by
    rw [hV,factor R he x]
    exact mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (by decide)))
  have hh' : (raw ↥R).width ≤ t+1 := by rw [raw_width,Fintype.card_coe]; exact hr
  obtain ⟨x,hx,hd,_⟩ := h.some_input hp ht hh
    ((Nat.add_le_add_right (charge_le hh') _).trans hc)
  have hd' : p^r ∣ (accepts V x).card :=
    by rw [factor R he x]; exact dvd_mul_of_dvd_left hd _
  have hn : 0 < (accepts V x).card := Nat.pos_of_ne_zero fun he =>
    Bool.false_ne_true (hx.symm.trans ((hV x).mpr he))
  exact ⟨x,hx,hd',Nat.le_of_dvd hn hd'⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
