import MettapediaFourColor.StraightPoleGap

/-!
# Two marks per five places on a cyclic rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {n : ℕ}

def Spaced (f : Index n → Prop) :=
  ∀ i, f i → ¬f (i + 2) ∧ ¬f (i + 3)

theorem fifths (f : Index n → Prop) [DecidablePred f] (h : Spaced f) :
    5 * (Finset.univ.filter f).card ≤ 2 * (n + 5) := by
  let c (i : Index n) := if f i then 1 else 0
  have two (i : Index n) : c i + c (i + 2) ≤ 1 := by
    unfold c
    split_ifs with a b
    · exact ((h i a).1 b).elim
    all_goals omega
  have three (i : Index n) : c i + c (i + 3) ≤ 1 := by
    unfold c
    split_ifs with a b
    · exact ((h i a).2 b).elim
    all_goals omega
  have window (i : Index n) :
      c i + c (i + 1) + c (i + 2) + c (i + 3) + c (i + 4) ≤ 2 := by
    have a := two i
    have b := two (i + 1)
    have d := two (i + 2)
    have e := three i
    have g := three (i + 1)
    rw [show i + 1 + 2 = i + 3 by abel] at b
    rw [show i + 2 + 2 = i + 4 by abel] at d
    rw [show i + 1 + 3 = i + 4 by abel] at g
    omega
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => window i
  have move (t : Index n) : (∑ i, c (i + t)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight t) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,move,move,move,move,cnt,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at summed
  omega

def Clash (i j : Index n) := i + 2 = j ∨ i + 3 = j ∨ j + 2 = i ∨ j + 3 = i

theorem no_clash {f : Index n → Prop} (h : Spaced f) {i j : Index n}
    (a : f i) (b : f j) : ¬Clash i j := by
  rintro (r|r|r|r)
  · exact (h i a).1 (r.symm ▸ b)
  · exact (h i a).2 (r.symm ▸ b)
  · exact (h j b).1 (r.symm ▸ a)
  exact (h j b).2 (r.symm ▸ a)

end
end FourColor.Augment.Local.Straight.Surround
