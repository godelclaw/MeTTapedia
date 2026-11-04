import MettapediaFourColor.FiniteAntiprism

/-!
# A geometric four-vertex partition for odd capped antiprisms

Three end corrections cover both odd poles and the first ring positions.
Every remaining pair of consecutive columns supplies one four-vertex
block. The blocks partition the actual vertices for every odd rim length
at least five; there is no colour assignment in this construction.
-/

namespace FourColor.OddAntiprism

open AntiprismDarts
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Column (k : ℕ) := Fin (2*k+5)
abbrev Selection (k : ℕ) := Fin 3 ⊕ Fin k

def small (k : ℕ) (i : Fin 4) : Column k := ⟨i.val,by have bound := i.isLt; omega⟩
def last (k : ℕ) : Column k := ⟨2*k+4,by omega⟩
def ordinary (k : ℕ) (i : Fin k) : Column k := ⟨2*i.val+5,by have bound := i.isLt; omega⟩
def preceding (k : ℕ) (i : Fin k) : Column k := ⟨2*i.val+4,by have bound := i.isLt; omega⟩

def footprint (k : ℕ) : Selection k × Fin 4 → Vertex (Column k)
  | (.inl 0,0) => .inl (false,small k 1)
  | (.inl 0,1) => .inl (true,small k 1)
  | (.inl 0,2) => .inr false
  | (.inl 0,3) => .inl (false,small k 2)
  | (.inl 1,0) => .inl (true,small k 2)
  | (.inl 1,1) => .inr true
  | (.inl 1,2) => .inl (false,small k 3)
  | (.inl 1,3) => .inl (true,small k 3)
  | (.inl 2,0) => .inl (true,last k)
  | (.inl 2,1) => .inl (true,small k 0)
  | (.inl 2,2) => .inl (false,last k)
  | (.inl 2,3) => .inl (false,small k 0)
  | (.inr i,0) => .inl (false,ordinary k i)
  | (.inr i,1) => .inl (false,preceding k i)
  | (.inr i,2) => .inl (true,ordinary k i)
  | (.inr i,3) => .inl (true,preceding k i)

theorem footprint_injective (k : ℕ) : Function.Injective (footprint k) := by
  rintro ⟨s,p⟩ ⟨t,q⟩ same
  rcases s with s | i <;> rcases t with t | j
  · fin_cases s <;> fin_cases t <;> fin_cases p <;> fin_cases q <;>
      simp [footprint,small,last,Prod.mk.injEq,Fin.ext_iff] at same ⊢ <;> omega
  · have bound := j.isLt
    fin_cases s <;> fin_cases p <;> fin_cases q <;>
      simp [footprint,small,last,ordinary,preceding,Prod.mk.injEq,Fin.ext_iff] at same ⊢ <;> omega
  · have bound := i.isLt
    fin_cases t <;> fin_cases p <;> fin_cases q <;>
      simp [footprint,small,last,ordinary,preceding,Prod.mk.injEq,Fin.ext_iff] at same ⊢ <;> omega
  · fin_cases p <;> fin_cases q <;>
      simp [footprint,ordinary,preceding,Prod.mk.injEq,Fin.ext_iff] at same ⊢ <;> omega

theorem footprint_bijective (k : ℕ) : Function.Bijective (footprint k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨footprint_injective k,?_⟩
  simp only [Selection,Column,Vertex,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_bool]
  omega

def partition (k : ℕ) : Selection k × Fin 4 ≃ Vertex (Column k) :=
  Equiv.ofBijective (footprint k) (footprint_bijective k)

theorem footprint_count (k : ℕ) (v : Vertex (Column k)) :
    (∑ i : Selection k, ∑ j : Fin 4, if footprint k (i,j) = v then 1 else 0) = (1 : ℕ) := by
  have counts := (partition k).sum_comp (fun w => if w = v then (1 : ℕ) else 0)
  have split := Fintype.sum_prod_type
    (fun p : Selection k × Fin 4 => if footprint k p = v then (1 : ℕ) else 0)
  exact split.symm.trans (counts.trans (by simp))

end
end FourColor.OddAntiprism
