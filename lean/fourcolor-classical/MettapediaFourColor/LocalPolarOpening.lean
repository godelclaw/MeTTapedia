import MettapediaFourColor.LocalPolarFirst
import MettapediaFourColor.LocalPolarTraverse

/-! Four edits open an advancing repair -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable (a : n % 12 = 1)

def launch (a : n % 12 = 1) := march n 0 a (Ready.zero n)

theorem launch_diff {x : V n} (e : start x ≠ (launch a).tag x) :
    (∃ b, x = arm n b 0) ∨ (∃ b, x = pole n b) ∨
    x = pin n 0 false 0 ∨ x = pin n n true 0 := by
  rcases x with ⟨b,_|t⟩|⟨i,b,t⟩
  · exact .inr (.inl ⟨b,rfl⟩)
  · by_cases h : t = 0
    · subst t
      exact .inl ⟨b,rfl⟩
    simp [launch,cap_march,start,cap,h] at e
  right; right
  obtain rfl : t = 0 := by by_contra h; simp [launch,read_march,start,h] at e
  cases b <;> simp [launch,read_march,start] at e <;> simp [pin,Fin.ext_iff,e]

theorem four : Leg (Width 4) (origin n) (launch a).play := by
  let M := (begins n).net
  let N := (launch a).accepts.net
  have loss : 2 * size (M \ N) ≤ 4 := by
    let A : Finset (V n) := {arm n false 0,arm n true 0,pin n 0 false 0,pin n n true 0}
    refine (changed_size (A := A) (begins n).legal ?_).trans ?_
    · intro x y w z
      rcases launch_diff a (different_tag (begins n) (launch a).accepts (.inl ⟨w,z⟩)) with
        ⟨b,rfl⟩|⟨b,rfl⟩|rfl|rfl
      · cases b <;> simp [A]
      · exact (((begins n).free _).mpr rfl _ w).elim
      · simp [A]
      simp [A]
    simp [A,pin,arm]
  have gain : 2 * size (N \ M) ≤ 4 := by
    let B : Finset (V n) := {arm n false 0,arm n true 0,pole n false,pole n true}
    refine (changed_size (A := B) (launch a).accepts.legal ?_).trans ?_
    · intro x y w z
      have t := vacancies a (Ready.zero n) (Nat.zero_le n)
      rcases launch_diff a (different_tag (begins n) (launch a).accepts (.inr ⟨w,z⟩)) with
        ⟨b,rfl⟩|⟨b,rfl⟩|rfl|rfl
      · cases b <;> simp [B]
      · cases b <;> simp [B]
      · exact ((t.holes _).mpr (.inl rfl) _ w).elim
      exact ((t.holes _).mpr (.inr rfl) _ w).elim
    simp [B,arm,pole]
  apply edit_count.mpr
  change size (M \ N) + size (N \ M) ≤ 4
  omega

end
end FourColor.Augment.Local.Polar
