import Mettapedia.Combinatorics.WitnessRigidity.SkipLawBulk

/-!
# Pinning a variable read set without paying for its identity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}
variable {U : Bits I → Finset I} {P : Bits I → Prop}

def base (G : I → I → Prop) := prior G ∅ (fun _ => false)

theorem base_pins (hs : ∀ i j, G i j → G j i) (hn : ∀ i, ¬ G i i) :
    Pins G ∅ (fun _ => false) (base G) := by
  apply pins hs hn
  simpa [part,raw,Agrees] using positive G

def Stable (U : Bits I → Finset I) := ∀ x y, Agrees x y (U x) → U y = U x

def cylinderId (U : Bits I → Finset I) (x : Bits I) :=
  (U x,fun i => if i ∈ U x then x i else false)

omit [Fintype I] in
theorem Stable.same (hu : Stable U) (x y : Bits I) :
    cylinderId U y = cylinderId U x ↔ Agrees x y (U x) := by
  constructor
  · intro he i hi
    have hh := congrArg Prod.fst he
    change U y = U x at hh
    have he' := congrFun (congrArg Prod.snd he) i
    simpa [cylinderId,hh,hi] using he'
  · intro he
    unfold cylinderId
    rw [hu x y he]
    congr 1
    funext i
    by_cases hi : i ∈ U x
    · simp [hi,he i hi]
    · simp [hi]

theorem base_bulk (G : I → I → Prop) (P : Bits I → Prop) :
    bulk (base G) P = bulk (weight G) P / ∑ x, weight G x := by
  simp [bulk,keep,base,prior,part,raw,Agrees,div_eq_mul_inv,sum_mul,ite_mul]

theorem part_bulk (G : I → I → Prop) (F : Finset I) (z : Bits I) :
    part G F z = bulk (weight G) (fun x => Agrees z x F) := rfl

theorem prior_bulk (G : I → I → Prop) (F : Finset I) (z : Bits I) (P : Bits I → Prop) :
    bulk (prior G F z) P =
      bulk (weight G) (fun x => P x ∧ Agrees z x F) / part G F z := by
  unfold bulk
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases he : Agrees z x F <;>
    simp [keep,prior,raw,he,hp,div_eq_mul_inv]

theorem condition (hs : ∀ i j, G i j → G j i) (hn : ∀ i, ¬ G i i)
    (hu : Stable U) (hb : 0 < bulk (base G) P) :
    ∃ z m, P z ∧ Pins G (U z) z m ∧ bulk (base G) P ≤ bulk m P := by
  rw [base_bulk] at hb
  have hp := positive G
  have hb' := (div_pos_iff_of_pos_right hp).mp hb
  obtain ⟨z,hz,hg,hc⟩ := avg_fiber (g := cylinderId U) (weight_pos G) hb'
  simp_rw [hu.same] at hc
  have ht : 0 < part G (U z) z := by
    refine sum_pos' (fun x _ => raw_pos _ _ _ _) ⟨z,mem_univ _,?_⟩
    simpa [raw,Agrees] using (weight_pos G z).lt_of_ne (Ne.symm hz)
  refine ⟨z,_,hg,pins hs hn ht,?_⟩
  rw [base_bulk,prior_bulk,div_le_div_iff₀ hp ht,mul_comm _ (∑ x, weight G x)]
  exact hc

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
