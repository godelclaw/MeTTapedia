import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostRepair

/-!
# A hard section above every rejection buys one more negation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {A : Block X} {B : Block Y} {C : Block Z} {k n r i j : ℕ}
variable {e : Y → X} {U T : Pool X} {p : X → Bool} {a b : ℕ}

theorem certify (w : Window A B e) (h : Hard B k r)
    (ht : Builds (start A.raw) U 0 a) (hp : p ∈ U)
    (g : Builds (insert (flip p) U) T i b) (ho : A.out ∈ T)
    (hi : i ≤ k) (hle : p ∘ e ≤ B.out) : A.width + r ≤ a + b + 1 := by
  by_cases hv : Varies (p ∘ e)
  · by_cases he : p ∘ e = B.out
    · exact w.test (fun _ _ h' => h (h'.trans (Nat.zero_le _))) ht hp g ho he
    obtain ⟨W,u,hb,hu,hu',hf⟩ := detach ht hp g ho
    rw [← w.same] at he hle
    obtain ⟨_,_,hj,hc,hv'⟩ := restore hb hu' hu hf hle he w.varies hv A.needed w.inputs
    rw [w.same] at hc
    have hh := h (hj.trans hi) hc
    have hm := w.count
    omega
  exact w.lower h (ht.eliminate hp g hv) ho hi

def Above (A : Block X) (B : Block Y) (e : Y → X) (C : Block Z) :=
  ∀ y, B.out y = false → ∃ u, Window A C u ∧ ∀ z, Seen A.raw (e y) (u z)

theorem rise_at {Z : Type*} (w : Window A B e) (h : Hard B k r)
    (hf : ∀ y, B.out y = false → ∃ C : Block Z, ∃ u, Window A C u ∧
      (∀ z, Seen A.raw (e y) (u z)) ∧ Hard C k r) : Hard A (k+1) r := by
  intro i n hi ha
  cases i with
  | zero => exact w.raise h (Nat.zero_le _) ha
  | succ i =>
    obtain ⟨T,ht,ho⟩ := ha
    obtain ⟨U,p,a,b,hu,hp,g,rfl⟩ := ht.first
    by_cases he : p ∘ e ≤ B.out
    · exact certify w h hu hp g ho (Nat.le_of_succ_le_succ hi) he
    have hx : ∃ y, p (e y) = true ∧ B.out y = false := by
      by_contra hn
      apply he
      intro y
      apply Bool.le_iff_imp.mpr
      exact fun he' => Bool.eq_true_of_not_eq_false fun hb => hn ⟨y,he',hb⟩
    obtain ⟨y,hy,hb⟩ := hx
    obtain ⟨C,u,hv,hle,hc⟩ := hf y hb
    have hz (z) : p (u z) = true :=
      Bool.le_iff_imp.mp (hu.preserves ((seen_start _).mpr (hle z)) p hp) hy
    apply hv.lower hc (hu.eliminate hp g ?_) ho (Nat.le_of_succ_le_succ hi)
    rintro ⟨x,y,hxy⟩
    exact hxy ((hz x).trans (hz y).symm)

theorem rise (w : Window A B e) (h : Hard B k r)
    (hf : Above A B e C) (hc : Hard C k r) : Hard A (k+1) r := by
  apply rise_at (Z := Z) w h
  intro y hy
  obtain ⟨u,hv,hle⟩ := hf y hy
  exact ⟨C,u,hv,hle,hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
