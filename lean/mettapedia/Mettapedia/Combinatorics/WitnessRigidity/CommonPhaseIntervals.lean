import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseSavings

/-!
# Multi-scale obstructions for shared circuits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

universe w

/-- An interval has a charge at scale d if a section inside it is too
expensive with d negations, even after accounting for the frozen inputs. -/
inductive Charge (S F : Pool X) (s : ℕ) : Charges X
  | free {x y : X} (h : Seen S x y) : Charge S F s x y id
  | fall {x y : X} (h : Seen S x y) (g : ¬ Seen F x y) : Charge S F s x y (jump 0)
  | region {x y : X} {d : ℕ} {Y : Type w} (e : Y → X) (h : Seen S x y)
      (lo : ∀ z, Seen S x (e z)) (hi : ∀ z, Seen S (e z) y)
      (block : ∀ ⦃T n⦄, F ⊆ T → n ≤ s → ¬ Transfer e (start S) T d n) :
      Charge S F s x y (jump d)

theorem charge_stable : Stable (Charge.{w} S F s) := by
  intro x y c hc
  cases hc with
  | free => exact monotone_id
  | fall | region => exact jump_mono _

theorem labels (h : Joint S F k s) :
    ∃ u, Allows (Charge.{w} S F s) u ∧ ∀ x, u x < 2^k := by
  obtain ⟨u,T,n,hu,hf,hn,hm,ht⟩ := joint_trace.{w} h
  refine ⟨u,?_,hu⟩
  intro x y c hc
  cases hc with
  | free he => exact (hm he).1
  | fall he hg =>
    rw [jump_zero]
    exact lt_of_le_of_ne (hm he).1 (fun h => hg ((hm he).2 h))
  | @region _ _ d Y e he lo hi block =>
    by_contra hn'
    obtain ⟨i,j,z,rfl,hz,hb⟩ := fits (S := start S) (e := e) (u := u)
      (fun z => (hm (lo z)).1) (fun z => (hm (hi z)).1) hn'
    exact block hf hn (ht _ _ i z j hz hb)

theorem path_limit (h : Joint S F k s) (p : Path (Charge.{w} S F s) x a) : a < 2^k :=
  (labels_iff charge_stable).mp (labels h) p

theorem cost_interval {Y : Type w} {e : Y → X} {P : Pool Y} {g : Y → Bool}
    (h : Seen S x y) (lo : ∀ z, Seen S x (e z)) (hi : ∀ z, Seen S (e z) y)
    (hf : f ∈ F) (hp : Projects S P e) (he : f ∘ e = g)
    (hd : Essential S f m) (hg : Varies g)
    (hl : ∀ ⦃i j⦄, i ≤ d → Cost P g i j → l ≤ j)
    (hs : s + (live e (start S)).card < l + m) :
    Charge.{w} S F s x y (jump d) := by
  apply Charge.region e h lo hi
  intro T n hF hn ht
  obtain ⟨i,j,h₁,h₂,h₃⟩ := ht.extract (hF hf) hd hp.inputs le_rfl (he.symm ▸ hg)
  have := hl h₁ (he ▸ h₂)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
