import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportCycle
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportList

/-!
# Two sides of an alternating cycle with any given number of labels
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


namespace Cycle
variable {n m : ℕ} {p q : World n → ℝ}

theorem smaller_upper (hp : Law p) (hq : Law q) (hm : min (live p).card (live q).card ≤ m)
    (h : m < n) :
    1 ≤ (m : ℝ) * (1 - penalty price₁ price₂ p q) := by
  by_contra! hbad
  obtain ⟨s,_,t,_,hs,hc,hl,he⟩ := penalty_threshold hp hq
    (unit_miss _ _) (unit_miss _ _) (integral_miss _ _) (integral_miss _ _) hm hbad
  have ht := card_pos.mp (hc ▸ card_pos.mpr hs)
  have hn := (full_support (uniform_law hs) (uniform_law ht) he).1
  rw [live_uniform] at hn
  exact h.not_ge (hn.trans hl)

theorem changes (hn : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ k =>
    rcases i with ⟨i,hi⟩
    by_cases h : i < k
    · rw [finRotate_of_lt h]
      exact fun he => Nat.succ_ne_self i (congrArg Fin.val he)
    obtain rfl : i = k := by omega
    rw [finRotate_last']
    intro he
    have hh : 0 = i := congrArg Fin.val he
    omega

def side (h : m ≤ n) (b : Bool) (i : Fin m) : World n := (i.castLE h,b)

theorem side_injective (h : m ≤ n) (b : Bool) : Function.Injective (side h b) :=
  fun _ _ he => Fin.ext (congrArg (fun z : World n => z.1.val) he)

def crowd (h : m ≤ n) (b : Bool) := uniform (labels (side h b))

theorem crowd_law (hm : 0 < m) (h : m ≤ n) (b : Bool) : Law (crowd h b) :=
  label_law (side_injective h b) hm

theorem crowd_size (h : m ≤ n) (b : Bool) : (live (crowd h b)).card = m := by
  rw [crowd,live_uniform,label_card (side_injective h b)]

theorem joint_lower (hm : 0 < m) (hn : 1 < n) (h : m ≤ n) :
    1 ≤ value (crowd h true) (crowd h false) (price₁+price₂) := by
  obtain ⟨π,hπ,he⟩ := attained (crowd_law hm h true) (crowd_law hm h false) (price₁+price₂)
  rw [← he]
  apply cost_lower (crowd_law hm h true) hπ
  intro x y hx hy
  obtain ⟨i,rfl⟩ := label_exists hx
  obtain ⟨j,rfl⟩ := label_exists hy
  simp only [price₁,price₂,miss,side,fst,snd,Pi.add_apply,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> first | norm_num; done | grind [changes]

theorem first_zero (hm : 0 < m) (h : m ≤ n) :
    value (crowd h true) (crowd h false) price₁ = 0 := by
  have hu := pair_list (side_injective h true) (side_injective h false) hm price₁
  have hl := value_nn (crowd_law hm h true) (crowd_law hm h false)
    (d := price₁) (fun x y => (unit_miss _ _ x y).1)
  apply le_antisymm _ hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [mul_zero]
  exact hu.trans (by simp [price₁,miss,fst,side])
end Cycle


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
