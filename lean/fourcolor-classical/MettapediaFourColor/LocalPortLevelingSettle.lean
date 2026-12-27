import MettapediaFourColor.LocalPortLevelingAverage

/-!
# Three colours with uniformly bounded discrepancy along the entire interface
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I V : Type} {a b c : Colour} {G : SimpleGraph V} {C : Frame G I}
  {w v : Rails.Word I} {l : List (Rails.Port I)} {m : ℕ}

theorem third (n : a ≠ b) (x : c ≠ a) (y : c ≠ b) :
    2 * score l w a + score l w c = 3 * (l.map (diff a b w)).sum ∧
    2 * score l w b + score l w c = -3 * (l.map (diff a b w)).sum := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    have step : 2 * term w a i + term w c i = 3 * diff a b w i ∧
        2 * term w b i + term w c i = -3 * diff a b w i := by
      unfold term wt diff val
      rcases three n x y (w i) with h|h|h <;>
        simp only [h,ite_true,ite_false,n,x,y,n.symm,x.symm,y.symm] <;> split <;> decide
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem shrink (n : a ≠ b) (x : c ≠ a) (y : c ≠ b) (small : Steady l v a b)
    (keep : ∀ i, v i = c ↔ w i = c) (h : Control l w c m) :
    Control l v a ((m+9)/2) ∧ Control l v b ((m+9)/2) ∧ Control l v c m := by
  have E (o) : score o v c = score o w c := by rw [score,retained keep]; rfl
  have both (o r) (s : l = o ++ r) :
      (score o v a).natAbs ≤ (m+9)/2 ∧ (score o v b).natAbs ≤ (m+9)/2 := by
    have := small o r s
    have u := h o r s
    have t := third (l := o) (w := v) n x y
    rw [E o] at t
    omega
  exact ⟨fun _ _ e => (both _ _ e).1,fun _ _ e => (both _ _ e).2,
    fun o r e => by rw [E]; exact h o r e⟩

theorem finite (l : List (Rails.Port I)) (w : Rails.Word I) (c : Colour) :
    Control l w c (2*l.length) := by
  intro o r e
  have bd (p : List (Rails.Port I)) : (score p w c).natAbs ≤ 2*p.length := by
    induction p with
    | nil => simp [score]
    | cons i p ih =>
      have x : (term w c i).natAbs ≤ 2 := by unfold term wt; split_ifs <;> decide
      simp only [score,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  rw [e,List.length_append]
  exact (bd o).trans (by omega)

variable [Fintype I] [Fintype V] [DecidableRel G.Adj]

theorem settle (g : Geometry G) (p : l.Nodup) (all : ∀ i, i ∈ l)
    {w : Rails.Word I} {c : Colour} {m : ℕ} (s : Supplies C w) (bal : Rails.Balanced w)
    (h : Control l w c m) :
    ∃ v, Supplies C v ∧ Rails.Balanced v ∧ ∀ z, Control l v z 9 := by
  obtain ⟨a,b,n,x,y⟩ := (show ∀ z : Colour, ∃ i j : Colour,
    i ≠ j ∧ z ≠ i ∧ z ≠ j by decide +kernel) c
  obtain ⟨v,u,e,t⟩ := pitch g s n x y l p all
  have j := preserve g u p all n x y bal e t
  obtain ⟨d,r,k⟩ := shrink n x y t e h
  by_cases small : m ≤ 9
  · have lift {z q} (zq : Control l v z q) (b : q ≤ 9) : Control l v z 9 :=
      fun _ _ f => (zq _ _ f).trans b
    refine ⟨v,u,j,fun z => ?_⟩
    rcases three n x y z with rfl|rfl|rfl
    · exact lift d (by omega)
    · exact lift r (by omega)
    exact lift k small
  exact settle g p all u j d
termination_by m
decreasing_by omega

end Leveling

end
end FourColor.Augment.Local.Port.Height
