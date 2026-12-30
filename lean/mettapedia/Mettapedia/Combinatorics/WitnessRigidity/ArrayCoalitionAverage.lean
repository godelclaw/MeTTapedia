import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionPrice

/-!
# Randomized reconstruction is limited by the best deterministic coverage
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {X Y P M Z Ω : Type}
variable {ok : X → Prop} {view : X → Y} {side : X → P}
variable [Fintype Y] [Fintype M] [Fintype Ω]


def covered (R : Y → Z → Prop) (D : Finset Z) : Finset Y :=
  univ.filter fun y => ∃ z ∈ D, R y z

theorem mem_covered {R : Y → Z → Prop} {D : Finset Z} {y : Y} :
    y ∈ covered R D ↔ ∃ z ∈ D, R y z := by simp [covered]

def Reliable (R : Y → Z → Prop) (p : Ω → ℝ) (s : ℝ) (y : Y) (a : Ω → Z) : Prop :=
  s ≤ ∑ w, if R y (a w) then p w else 0

def Attain (M : Type) [Fintype M] (R : Y → Z → Prop) (s : ℝ) : Prop :=
  ∃ D : Finset Z, D.card ≤ Fintype.card M ∧
    (Fintype.card Y : ℝ)*s ≤ (covered R D).card

theorem average_bound (R : Y → Z → Prop) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (ht : ∑ w, p w = 1) (s : ℝ) (h : Direct M (Reliable R p s)) :
    Attain M R s := by
  obtain ⟨f,g,hg⟩ := h
  let D (w) := univ.image fun m => g m w
  have hh : (Fintype.card Y : ℝ)*s ≤ ∑ w, (covered R (D w)).card * p w := by
    calc
      _ = ∑ _ : Y, s := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ ∑ y : Y, ∑ w, if R y (g (f y w) w) then p w else 0 :=
        sum_le_sum fun y _ => hg y
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun w _ => ?_
        rw [← nsmul_eq_mul,← sum_const]
        calc
          _ ≤ ∑ y : Y, if y ∈ covered R (D w) then p w else 0 := by
            refine sum_le_sum fun y _ => ?_
            by_cases h : R y (g (f y w) w)
            · have hx : y ∈ covered R (D w) :=
                mem_covered.mpr ⟨_,mem_image_of_mem _ (mem_univ (f y w)),h⟩
              rw [ite_eq_left h,ite_eq_left hx]
            rw [ite_eq_right h]
            split
            · exact hp w
            exact le_rfl
          _ = _ := by rw [← sum_filter]; simp
  have : Nonempty Ω := by
    by_contra! h
    simp at ht
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset Ω) (fun u => (covered R (D u)).card)
    univ_nonempty
  refine ⟨D w,card_image_le.trans (card_univ.le),hh.trans ?_⟩
  have he := sum_le_sum (s := univ) (fun u hu =>
    mul_le_mul_of_nonneg_right (show ((covered R (D u)).card : ℝ) ≤
      (covered R (D w)).card by exact_mod_cast hw u hu) (hp u))
  rwa [← mul_sum,ht,mul_one] at he

theorem FixedSection.bound (h : FixedSection ok view side) (R : Y → Z → Prop)
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (s : ℝ)
    (hs : Protocol ok view side M (Reliable R p s)) : Attain M R s :=
  average_bound R p hp ht s ((h.transfer _ _).mp hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
