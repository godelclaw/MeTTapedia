import MettapediaFourColor.LocalPortLevelingStages

/-!
# A bounded schedule for arbitrarily many independent reorderings
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {l r s t u : Ribbon} {B : ℕ}

structure Tile (B : ℕ) (l r : Ribbon) : Prop where
  perm : l.Perm r
  short : r.length ≤ B
  colours : Rich r

inductive Tiles (B : ℕ) : Ribbon → Ribbon → Prop
  | nil : Tiles B [] []
  | next {l r s t : Ribbon} : Tile B l r → Tiles B s t → Tiles B (l ++ s) (r ++ t)

theorem Tile.symm (p : Tile B l r) : Tile B r l :=
  ⟨p.perm.symm,p.perm.length_eq.symm ▸ p.short,fun i => p.perm.mem_iff.mpr (p.colours i)⟩

theorem Tiles.symm (p : Tiles B l r) : Tiles B r l := by
  induction p with
  | nil => exact .nil
  | next h _ ih => exact .next h.symm ih

theorem Tile.localize (p : Tile B l r) (h : Rich s) :
    Stages (B.choose 2) (l ++ s) (r ++ s) := by
  have v := sorting [] h p.perm
  simp only [List.nil_append] at v
  exact v.pad (Nat.choose_le_choose 2 p.short) (extra r h)

def Runs (B : ℕ) (g l r : Ribbon) :=
  ∃ m, Stages (B.choose 2) (l ++ g) m ∧
       ∀ x y, Tile B x y → Stages (B.choose 2) (x ++ m) (y ++ (r ++ g))

/-- The two passes exchange roles when a block is prepended.
The second pass can sort an extra block at the front. -/
theorem Runs.extend {g : Ribbon} (h : Runs B g t s) (z : Tile B l r) :
    Runs B g (l ++ s) (r ++ t) := by
  obtain ⟨m,first,second⟩ := h
  refine ⟨r ++ m,?_,?_⟩
  · rw [List.append_assoc]
    exact (second r l z.symm).symm
  intro x y v
  have a := (v.localize z.colours).link first.symm
  simpa only [List.append_assoc] using a

theorem Tiles.alternate (p : Tiles B l r) {g : Ribbon} (h : Rich g) :
    Runs B g l r ∧ Runs B g r l := by
  induction p with
  | nil =>
    have u : Runs B g [] [] := by
      simp only [Runs,List.nil_append]
      exact ⟨g,Stages.wait h _,fun _ _ z => z.localize h⟩
    exact ⟨u,u⟩
  | next z _ ih => exact ⟨ih.2.extend z,ih.1.extend z.symm⟩

theorem Tiles.guarded (p : Tiles B l r) {g : Ribbon} (h : Rich g) :
    Stages (2 * B.choose 2) (l ++ g) (r ++ g) := by
  induction p with
  | nil => simpa using Stages.wait h (2 * B.choose 2)
  | @next a b s t z p _ =>
    obtain ⟨m,first,second⟩ := (p.alternate h).1
    rw [two_mul,List.append_assoc,List.append_assoc]
    exact ((Stages.wait z.symm.colours _).link first).then_do (second a b z)

end Leveling

end
end FourColor.Augment.Local.Port.Height
