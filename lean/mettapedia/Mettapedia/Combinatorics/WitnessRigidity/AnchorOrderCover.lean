import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPotential
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHitting

/-!
# Fractional covers whose sets admit strict potential inequalities
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {S : X → Finset K} {u : K → X → ℝ}

def Cover (R : X → X → Prop) (c : X → X → ℝ) (a : ℕ)
    (S : X → Finset K) (u : K → X → ℝ) :=
  (∀ x, a ≤ (S x).card) ∧
  ∀ x y, R x y → x ≠ y → ∀ i, i ∈ S x → i ∈ S y → u i y - u i x < c x y

theorem member {I : Type*} [Fintype I] {x : I → X} {g : I → K}
    (h : g ∈ palettes S x) (i : I) : g i ∈ S (x i) := Fintype.mem_piFinset.mp h i

theorem Cover.pay [Fintype X] [Fintype K] (h : Cover R c a S u) (hc : Normal c)
    {x y : Fin n → X} {g : Fin n → K}
    (hx : g ∈ palettes S x) (hy : g ∈ palettes S y)
    (he : profile (fun i => (g i,x i)) = profile (fun i => (g i,y i)))
    (hr : Dangerous R c (Fin n) x y) : x = y := by
  by_contra hn
  have hh (i : Fin n) (hi : x i ≠ y i) : u (g i) (y i) - u (g i) (x i) < c (x i) (y i) :=
    h.2 _ _ (hr.1 i) hi _ (member hx i) (member hy i)
  have hl (i : Fin n) (_ : i ∈ univ) : u (g i) (y i) - u (g i) (x i) ≤ c (x i) (y i) := by
    rcases eq_or_ne (x i) (y i) with h|h
    · rw [h,sub_self,hc]
    exact (hh i h).le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hp := sum_lt_sum hl ⟨i,mem_univ _,hh i hi⟩
  have hs : ∑ i, u (g i) (x i) = ∑ i, u (g i) (y i) :=
    (profile_eq.mp he).sum (fun z => u z.1 z.2)
  rw [sum_sub_distrib,hs,sub_self] at hp
  exact hp.not_ge hr.2

variable [Fintype X] [Fintype K] [Nonempty K]

theorem Cover.round (h : Cover R c a S u) (hc : Normal c)
    (hb : Fintype.card K ^ n ≤ b * a ^ n) :
    cost R c n ≤ (b * (n * Fintype.card X + 1)) * (n+1)^Fintype.card (K × X) := by
  have hl (x : Fin n → X) : Fintype.card (Fin n → K) ≤ b * (palettes S x).card := by
    have hg : Multiple Eq a S := ⟨h.1,fun _ _ he _ _ _ => he⟩
    rw [Fintype.card_fun,Fintype.card_fin]
    apply hb.trans
    exact Nat.mul_le_mul_left b (by simpa using ((hg.power (Fin n)).1 x))
  obtain ⟨g,hg⟩ := hit hl (r := n * Fintype.card X + 1) (by simpa using log_cost (Fintype.card X) n)
  choose f hf using hg
  have hu : Proper (Dangerous R c (Fin n))
      (fun x => (f x,profile (fun i => (g (f x) i,x i)))) := by
    intro x y he hh
    obtain ⟨ha,hb⟩ := Prod.mk.inj hh
    rw [ha] at hb
    exact h.pay hc (by rw [← ha];exact hf x) (hf y) hb he
  simpa only [cost,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using upper hu
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
