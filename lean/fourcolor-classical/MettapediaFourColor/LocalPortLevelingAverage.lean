import MettapediaFourColor.LocalPortLevelingPitch

/-!
# One pair of colours can be averaged without upsetting equality of the banks
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I V : Type} {a b c : Colour} {G : SimpleGraph V} {C : Frame G I}
  {w v : Rails.Word I} {l : List (Rails.Port I)}

def term (w : Rails.Word I) (c : Colour) (i : Rails.Port I) : ℤ :=
  3 * wt w c i - (if i.1 then 1 else -1)

def score (l : List (Rails.Port I)) (w : Rails.Word I) (c : Colour) : ℤ :=
  (l.map (term w c)).sum

def Control (l : List (Rails.Port I)) (w : Rails.Word I) (c : Colour) (m : ℕ) :=
  ∀ p q, l = p ++ q → (score p w c).natAbs ≤ m

def Steady (l : List (Rails.Port I)) (w : Rails.Word I) (a b : Colour) :=
  ∀ o r, l = o ++ r → -1 ≤ (o.map (diff a b w)).sum ∧ (o.map (diff a b w)).sum ≤ 3

theorem three (n : a ≠ b) (x : c ≠ a) (y : c ≠ b) (z : Colour) :
    z = a ∨ z = b ∨ z = c :=
  (by decide +kernel : ∀ i j k u : Colour, i ≠ j → k ≠ i → k ≠ j →
    u = i ∨ u = j ∨ u = k) a b c z n x y

theorem full_diff [Fintype I] (p : l.Nodup) (all : ∀ i, i ∈ l) :
    (l.map (diff a b w)).sum = excess w a - excess w b := by
  classical
  have point : diff a b w = fun i => wt w a i - wt w b i := by
    funext i
    unfold diff wt val
    split_ifs <;> omega
  have e : l.toFinset = Finset.univ := by ext i; simp [all i]
  rw [point,← List.sum_toFinset _ p,e,Finset.sum_sub_distrib,sum_wt,sum_wt]

theorem retained (e : ∀ i, v i = c ↔ w i = c) : term v c = term w c := by
  funext i
  simp [term,wt,e i]

variable [Fintype I] [Fintype V] [DecidableRel G.Adj]

theorem preserve (g : Geometry G) (s : Supplies C v) (p : l.Nodup) (all : ∀ i, i ∈ l)
    (n : a ≠ b) (x : c ≠ a) (y : c ≠ b)
    (bal : Rails.Balanced w) (e : ∀ i, v i = c ↔ w i = c) (small : Steady l v a b) :
    Rails.Balanced v := by
  have z : excess v c = 0 := by
    have eq (s : Bool) : number v s c = number w s c := by
      unfold number
      exact congrArg Finset.card (Finset.filter_congr (fun i _ => e _))
    rw [excess,eq,eq,bal,sub_self]
  have sum : excess v a + excess v b + excess v c = 0 := by
    have t := Rails.total v
    rw [Fin.sum_univ_three] at t
    have rd := (by decide +kernel : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2)
    rcases rd a with rfl|rfl|rfl <;> rcases rd b with rfl|rfl|rfl <;>
      rcases rd c with rfl|rfl|rfl <;> first | contradiction | omega
  obtain ⟨f,h,r⟩ := s
  have u := excess_even g h r a
  have j := small l [] (by simp)
  rw [full_diff p all] at j
  intro d
  suffices excess v d = 0 by unfold excess at this; omega
  rcases three n x y d with rfl|rfl|rfl <;> omega

end Leveling

end
end FourColor.Augment.Local.Port.Height
