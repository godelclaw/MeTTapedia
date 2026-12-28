import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountFamily

/-!
# Complements and the cost of the empty selection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S : Pool X} {f g : X → ZMod p}

variable {U : Type} [Fintype U] {C : Bank U} {V : X × U → Bool}

def extra (C : Bank U) (V : X × U → Bool) (z : X × Bool × U) :=
  if z.2.1 then V (right z) else decide (z.2.2 = C.default)

theorem extra_cost (hv : Size (ports S C) V t) :
    Size (ports S (Bank.one.prod C)) (extra C V) (t+2*C.width+4) ∧
    Size (ports S (Bank.one.prod C)) (fun z => z.2.1) 0 := by
  have hh : (fun z : X × Bool × U => z.2.1) ∈ ports S (Bank.one.prod C) :=
    ports_right S (C := Bank.one.prod C) (g := Prod.fst)
      (List.mem_append_left _ (List.mem_map.mpr ⟨id,by simp [Bank.one],rfl⟩))
  have ha : Access (ports S (Bank.one.prod C)) (fun z => z.2.2) C.read :=
    fun f hf => ports_right S (C := Bank.one.prod C) (g := f ∘ Prod.snd)
      (List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
  have he : extra C V = fun z =>
      (z.2.1 && V (right z)) || (!z.2.1 && decide (z.2.2 = C.default)) := by
    funext z
    cases h : z.2.1 <;> simp [extra,h]
  rw [he]
  have h := Size.raw hh
  exact ⟨((h.conj (hv.map (right_input _ _ _))).disj (h.inv.conj (blank C ha))).more
    (by omega),h⟩

theorem extra_score (C : Bank U) (V : X × U → Bool) (p : ℕ) (x : X) :
    score p (extra C V) (fun z => z.2.1) x = 1 - ((accepts V x).card : ZMod p) := by
  rw [score,tally,Fintype.sum_prod_type,Fintype.sum_bool,accepts,← sum_boole,sub_eq_add_neg,
    ← sum_neg_distrib]
  simp [weight,polarity,extra,right,add_comm]
  rw [← sum_boole,← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  cases V (x,u) <;> simp

theorem Modular.complement (h : Modular S p f n) :
    Counter S p (fun x => 1 - f x) (3*n+10) := by
  obtain ⟨U,hu,C,V,t,ht,hv,he⟩ := h
  obtain ⟨ha,hb⟩ := extra_cost hv
  refine ⟨Bool × U,inferInstance,Bank.one.prod C,_,_,_,_,?_,ha,hb,?_⟩
  · rw [Bank.width_prod,show Bank.one.width = 1 by rfl]
    omega
  funext x
  rw [extra_score,he]

theorem Floor.complement {D : X → Bool} (h : Floor S p D b) (hp : p.Prime)
    (hc : 3*n+10+overhead p ≤ b) : Floor S p (fun x => !D x) n := by
  intro hm
  have hh := hm.complement
  have he : (fun x => (1 : ZMod p) - if !D x then 1 else 0) = fun x => if D x then 1 else 0 := by
    funext x
    cases D x <;> simp
  rw [he] at hh
  exact h.hard hp hc hh

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
