import Mettapedia.Combinatorics.WitnessRigidity.TriggerLayouts
import Mettapedia.Combinatorics.WitnessRigidity.TriggerLengths

/-!
# A selector lower bound for every large record length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {v r B : ℕ}

theorem padding {I J : Type} [Fintype I] [Fintype J] (h : Fintype.card I ≤ Fintype.card J) :
    ∃ p : Wiring I J, Function.Injective p.bit ∧ aliases p univ = ∅ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let p : Wiring I J := ⟨fun j =>
    if hj : ∃ i, f i = j then some hj.choose else none,fun _ => false⟩
  have he (j : J) (i : I) : p.tap j = some i ↔ f i = j := by
    dsimp [p]
    split
    · rename_i hj
      simp only [Option.some.injEq]
      exact ⟨fun he => he ▸ hj.choose_spec,fun he => f.injective (hj.choose_spec.trans he.symm)⟩
    · rename_i hj
      exact iff_of_false (by simp) (fun hi => hj ⟨i,hi⟩)
  refine ⟨p,?_,(aliases_empty _ _).mpr ?_⟩
  · intro x y heq
    funext i
    have hu := congrFun heq (f i)
    simp only [Wiring.bit,(he _ i).mpr rfl] at hu
    simpa [p] using hu
  · intro j _ k _ i hj hk
    exact ((he j i).mp hj).symm.trans ((he k i).mp hk)

/-- At every large bit length choose a single logical prefix size
before the signed layouts, namings, programs and arbitrary filter lists.
The same physical rate pays for copies and retests separately. -/
theorem every_length :
    ∃ D r : ℕ, 0 < D ∧ 0 < r ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ v : ℕ,
      let a := allowance D B
      let N := arity v r
      Even v ∧ 0 < v ∧ physical v r ≤ B ∧ B < physical (v+2) r ∧
      2*a ≤ v/95 ∧ Nonempty (Names v r) ∧
      (∃ p : Wiring (Physical v r) (Fin B), Function.Injective p.bit ∧ aliases p univ = ∅) ∧
      Fintype.card (Menu N B) ≤ B^2 ∧
      (∀ e : Names v r, ∃ F : Menu N B → Column (Labels v) r,
        (∀ j, Affine (F j)) ∧ Valid (sat e (symbols v r)) F) ∧
      OneRecord v r B a ∧ Many v r B a := by
  obtain ⟨C,r,hC,hr,m₀,h₀⟩ := unrestricted
  obtain ⟨B₀,h₁⟩ := choose_length hr m₀
  refine ⟨divisor C r,r,by unfold divisor; positivity,hr,B₀,fun B hb => ?_⟩
  obtain ⟨m,hm,hp,hu,hl⟩ := h₁ B hb
  let v := m+m
  have he : Even v := ⟨m,rfl⟩
  obtain ⟨hs,ht⟩ := scale hC he (next_bound (show 2 ≤ v by omega) hr hu hl)
  obtain ⟨hn,_,_,_,_,ha,hd⟩ := h₀ m hm
  have hy : 16*(arity v r+2) ≤ B :=
    (dimensions (v := v) (by omega) hr).2.2.2.trans hu
  have hi : 0 < Fintype.card (Physical v r) := by
    rw [fields]
    exact lt_of_lt_of_le (by omega) (dimensions (v := v) (by omega) hr).2.2.2
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
  refine ⟨v,he,by omega,hu,hl,ht,hn,padding (by rw [fields,Fintype.card_fin]; exact hu),
    ?_,?_,hd.one hs ht,ha.many hs i⟩
  · simp only [Menu,Fintype.card_prod,Fintype.card_fin,sq]
    calc
      _ ≤ (arity v r+2)*(8*(2*B)) := by gcongr; omega
      _ = 16*(arity v r+2)*B := by ring
      _ ≤ B*B := Nat.mul_le_mul_right _ hy
  intro e
  have hx : Fintype.card (Bits (Physical v r)) ≤ 2 ^ B := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,fields]
    exact Nat.pow_le_pow_right (by decide) hu
  have hm' := universal hx (sat e (symbols v r))
  rw [sites] at hm'
  exact hm'

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
