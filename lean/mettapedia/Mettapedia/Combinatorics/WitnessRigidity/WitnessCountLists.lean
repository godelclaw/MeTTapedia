import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountComplement

/-!
# The bit representation and sensitivity of simultaneous list distinctness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def distinct {T I J : Type*} (x : T × I × J → Bool) : Bool :=
  decide (∀ t, Function.Injective fun i j => x (t,i,j))

theorem distinct_sensitive {T I J : Type*} [Fintype I] [Fintype J] [Nontrivial I]
    (hs : Fintype.card I ≤ 2^Fintype.card J) :
    Sensitive (@distinct T I J) := by
  intro u
  obtain ⟨t,i,j⟩ := u
  obtain ⟨a,ha⟩ := exists_ne i
  have hc : Fintype.card I ≤ Fintype.card (J → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool]
    exact hs
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let v (k : J) := if k = j then !f i k else f i k
  have hv : f i ≠ v := by
    intro he
    have hh := congrFun he j
    simp [v] at hh
  let g := Equiv.swap (f a) v
  have hi : g (f i) = f i := Equiv.swap_apply_of_ne_of_ne (f.injective.ne ha.symm) hv
  have hh : g (f a) = v := Equiv.swap_apply_left _ _
  let x (b : T × I × J) := g (f b.2.1) b.2.2
  let y (b : T × I × J) := if b.1 = t ∧ b.2.1 = i then v b.2.2 else x b
  have hx : distinct x = true :=
    decide_eq_true (fun _ => g.injective.comp f.injective)
  have hy : distinct y ≠ true := by
    intro he
    have he' := of_decide_eq_true he t
    apply ha
    apply he'
    funext k
    simp [y,x,ha,hh]
  refine ⟨x,y,fun he => hy (he.symm.trans hx),?_⟩
  rintro ⟨b,c,k⟩ hn
  by_cases he : b = t ∧ c = i
  · obtain ⟨rfl,rfl⟩ := he
    have hk : k ≠ j := by rintro rfl; contradiction
    simp [y,x,hi,v,hk]
  simp [y,he]

abbrev Inputs (t w : ℕ) := Fin t × Fin (2^w) × Fin (2*w)
abbrev Data (t w : ℕ) := Inputs t w → Bool

def length (t w : ℕ) := t*(2^w*(2*w))

theorem bits_count (t w : ℕ) : Fintype.card (Inputs t w) = length t w := by
  simp [Inputs,length]

theorem all_bits (t : ℕ) (hw : 0 < n) :
    Sensitive (distinct : Data t n → Bool) := by
  have h : 1 < 2^n := Nat.one_lt_pow hw.ne' (by decide)
  have : Nontrivial (Fin (2^n)) := ⟨⟨⟨0,by omega⟩,⟨1,h⟩,fun he =>
    Nat.zero_ne_one (congrArg Fin.val he)⟩⟩
  apply distinct_sensitive
  rw [Fintype.card_fin,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
