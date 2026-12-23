import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportKernel

/-!
# Any two readings identify the state, and no cell contains more than three states
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

theorem same_level (l : Level n) (b c : Bool) (x y : Fin 3)
    (h : link (l,b,x) = link (l,c,y)) (hne : b ≠ c) : x = y := by
  simp only [link] at h
  split_ifs at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h <;>
    grind

theorem shift_link (i : Fin 3) (hi : i ≠ 0) (x y : World n)
    (h : shift i x = shift i y) (hh : link x = link y) : x = y := by
  rcases x with ⟨l,b,x⟩
  rcases y with ⟨m,c,y⟩
  have he : l = m := congrArg (fun z : Level n × Fin 3 => z.1) h
  subst m
  by_cases hb : b = c
  · subst c
    cases b <;> simp_all [shift]
  have hxy := same_level l b c x y hh hb
  subst y
  cases b <;> cases c <;> simp_all [shift,eq_comm]

theorem shifts (x y : World n) (h : shift 1 x = shift 1 y) (hh : shift 2 x = shift 2 y) :
    x = y := by
  rcases x with ⟨l,b,x⟩
  rcases y with ⟨m,c,y⟩
  cases b <;> cases c <;> simp [shift] at h hh ⊢ <;> grind

theorem identify (x y : World n) (i j : Fin 3) (hne : i ≠ j)
    (h : read n i x = read n i y) (hh : read n j x = read n j y) : x = y := by
  have ht : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases ht i with rfl|rfl|rfl <;>
    rcases ht j with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | exact shifts x y h hh | exact shifts x y hh h |
      exact shift_link 1 (by decide) x y h hh | exact shift_link 1 (by decide) x y hh h |
      exact shift_link 2 (by decide) x y h hh | exact shift_link 2 (by decide) x y hh h

theorem hit_iff {p q : World n → ℝ} : UniqueHit (read n) (read n) p q ↔ Apart p q := by
  constructor
  · exact fun h x hx hy => (by decide : (0 : Fin 3) ≠ 1) (h x x hx hy 0 1 rfl rfl)
  intro h x y hx hy i j hi hj
  by_contra hn
  exact h x hx ((identify x y i j hn hi hj).symm ▸ hy)

theorem extreme_iff {p q : World n → ℝ} (hp : Law p) (hq : Law q) :
    saving (tariff n) p q = 2 ↔
      (∀ i, Equal p q (read n i) (read n i)) ∧ Apart p q := by
  simpa [tariff,hit_iff,show (3:ℝ)-1=2 by norm_num] using full_saving (f := read n) (g := read n) hp hq (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
