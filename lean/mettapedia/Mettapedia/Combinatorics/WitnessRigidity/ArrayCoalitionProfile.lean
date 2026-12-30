import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionInverse

/-!
# A bounded initial segment contains all nonlinear behavior near the pair bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def cost (V : Finset (Finset I)) (i : I) := optimum (column V i) (rivals V i)
def visible (V : Finset (Finset I)) (i : I) (t : ℕ) :=
  remaining (column V i) (rivals V i) t

theorem maskable (hi : ({i} : Finset I) ∉ V) :
    Hits (column V i) (rivals V i) univ := by
  intro x hx
  have hh : ¬x.val ⊆ {i} := by
    intro he
    have hc := Subset.antisymm he (singleton_subset_iff.mpr (column_mem.mp hx))
    exact hi (hc ▸ x.property)
  obtain ⟨j,hj,hij⟩ := not_subset.mp hh
  exact ⟨j,mem_univ _,Ne.symm (mt mem_singleton.mpr hij),hj⟩

theorem cost_upper (hi : ({i} : Finset I) ∉ V) : cost V i ≤ (column V i).card := by
  simpa [exposed,cost] using (maskable hi).augment ∅

theorem cost_lower (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hi : ({i} : Finset I) ∉ V) :
    Fintype.card I ≤ cost V i+1+(k-2)*(column V i).card := by
  obtain ⟨T,ht,he⟩ := (maskable hi).best
  have hz : privateRows V i T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hh⟩ := mem_exposed.mp hx
    obtain ⟨j,hj,h⟩ := ht x hx
    exact hh j hj h
  have := outsiders hv hk hw i T
  rwa [hz,card_empty,add_zero,he] at this

theorem linear (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (hi : ({i} : Finset I) ∉ V)
    (ht : (k-1)*(column V i).card+1 ≤ Fintype.card I+t) :
    visible V i t = cost V i-t := by
  apply (maskable hi).linear
  have hh := cost_lower hv hk hw hi
  rw [show k-1 = k-2+1 by omega,add_mul,one_mul] at ht
  unfold cost at hh
  omega

theorem stable (h : Budget V k (base (Fintype.card I) k) s)
    (hi : ({i} : Finset I) ∉ V) (ht : (k-1)*(s+1) ≤ t) :
    visible V i t = cost V i-t := by
  apply linear h.cover h.valid h.cap hi
  have hk := h.valid
  have hh := rounding (Fintype.card I-1) (by omega : 0 < k-1)
  change (k-1)*base (Fintype.card I) k < _ at hh
  linarith [Nat.sub_le (Fintype.card I) 1,Nat.mul_le_mul_left (k-1) (h.each i)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
