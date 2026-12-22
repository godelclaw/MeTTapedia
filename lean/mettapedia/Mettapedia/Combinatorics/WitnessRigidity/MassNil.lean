import Mettapedia.Combinatorics.WitnessRigidity.MassRotate
import Mettapedia.Combinatorics.WitnessRigidity.PlaneRows

/-!
# A plane with one square and arbitrary linear perturbation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Z : Type*} {g : Point 2 → Z} {a b c d q : F}

def pair (a b c d q : F) (t : Point 2) : F × F :=
  (a*t 0 + b*t 1 + q*(t 1)^2, c*t 0 + d*t 1)

def Reads (g : Point 2 → Z) (a b c d q : F) :=
  ∀ t v, g t = g v → pair a b c d q t = pair a b c d q v

theorem small (g : Point 2 → Z) (z : Z) (j : Fin 2)
    (h : ∀ t v, g t = g v → t j = v j → t = v) : #(cell g z) ≤ 3 := by
  refine le_trans ?_ (show #(univ : Finset F) ≤ 3 by simp)
  apply card_le_card_of_injOn (fun t => t j) (fun _ _ => mem_univ _)
  exact fun _ u _ v => h _ _ ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm)

theorem coords {t v : Point 2} (x : t 0 = v 0) (y : t 1 = v 1) : t = v := by
  funext i; fin_cases i <;> assumption

theorem Reads.first (p : Reads g a b c d q) (e : a ≠ 0) {t v : Point 2}
    (h : g t = g v) (r : t 1 = v 1) : t = v := by
  have y := congrArg Prod.fst (p _ _ h)
  simp only [pair,r,add_left_inj] at y
  exact coords (mul_left_cancel₀ e y) r

theorem Reads.second (p : Reads g a b 0 d q) (e : d ≠ 0) {t v : Point 2}
    (h : g t = g v) : t 1 = v 1 := by
  have y := congrArg Prod.snd (p _ _ h)
  simp only [pair,zero_mul,zero_add] at y
  exact mul_left_cancel₀ e y

theorem Reads.parallel (p : Reads g a b 0 d q) (z : Z) :
    (#(cell g z) : ℚ) * (price a 0 * price d 0) ≤ 9 := by
  rw [aligned,aligned]
  split_ifs with i j j
  · have h : #(cell g z) ≤ 9 := (card_le_univ _).trans (by simp [Point])
    norm_num; exact_mod_cast h
  · have h := small g z 0 (fun _ _ e l => coords l (p.second j e))
    have r : (#(cell g z) : ℚ) ≤ 3 := by exact_mod_cast h
    linarith
  · have h := small g z 1 (fun _ _ e => p.first i e)
    have r : (#(cell g z) : ℚ) ≤ 3 := by exact_mod_cast h
    linarith
  have h : #(cell g z) ≤ 1 := card_le_one.mpr (by
    intro t u v w
    have e := (mem_filter.mp u).2.trans (mem_filter.mp w).2.symm
    exact p.first i e (p.second j e))
  have r : (#(cell g z) : ℚ) ≤ 1 := by exact_mod_cast h
  linarith

theorem Reads.turn (p : Reads g a b c d q) (u : q ≠ 0) (h : c ≠ 0) :
    6 ≤ #(univ.image g) ∧ ∀ z, #(cell g z) ≤ 3 := by
  constructor
  · have t : 6 ≤ #(univ.image (pair a b c d q)) := by
      apply Plane.rows (a := fun r => (a*(r/c),r))
        (v := fun _ => (b-a*(d/c),0)) (z := (q,0)) Prod.snd
      · intro r l
        refine ⟨mem_image.mpr ⟨![(r-d*l)/c,l],mem_univ _,?_⟩,?_⟩
        · ext <;> simp [pair] <;> field_simp <;> ring
        simp
      exact Or.inl (fun w => u (congrArg Prod.fst w))
    obtain ⟨r,j⟩ := (Function.factorsThrough_iff (pair a b c d q)).mp
      (show Function.FactorsThrough (pair a b c d q) g from fun {_ _} => p _ _)
    rw [j,image_comp] at t
    exact t.trans card_image_le
  intro z
  apply small g z 1
  intro t v e l
  have m := congrArg Prod.snd (p _ _ e)
  simp only [pair,l,add_left_inj] at m
  exact coords (mul_left_cancel₀ h m) l

end Mettapedia.Combinatorics.WitnessRigidity.Mass
