import MettapediaFourColor.LocalPortLoomTwo
import MettapediaFourColor.LocalPortBinaryPalette

/-!
# Transporting a whole-component switch through a change of names
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

def rename (i : Fin 6) (a x : Ink) := Binary.palette i x + a

theorem coordinatize {g : Colour → Ink} (h : Function.Injective g) :
    ∃ i a, ∀ j, rename i a (letter j) = g j := by
  have all : ∀ a b c d : Ink,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ i, ∀ j, rename i a (letter j) = ![a,b,c,d] j := by
    decide +kernel
  have ne : ∀ {i j : Colour}, i ≠ j → g i ≠ g j := fun e t => e (h t)
  obtain ⟨i,v⟩ := all (g 0) (g 1) (g 2) (g 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide))
  exact ⟨i,g 0,fun j => (v j).trans (by fin_cases j <;> rfl)⟩

theorem name_inj (i : Fin 6) (a : Ink) : Function.Injective (rename i a) :=
  fun x y h => palette_inj i x y (add_right_cancel h)

variable {U : Type} {H : SimpleGraph U} {p q : U → Ink}

theorem renames (ok : Vertex.Proper H p) (i : Fin 6) (a : Ink) :
    Vertex.Proper H (rename i a ∘ p) :=
  fun ⦃_ _⦄ e t => ok e (name_inj i a t)

theorem name_route [Finite U] (ok : Vertex.Proper H p) (i : Fin 6) (a : Ink) :
    Vertex.Route H p (rename i a ∘ p) := by
  have path := Binary.palette_route ok i
  by_cases z : a = 0
  · subst a
    have e : rename i 0 = Binary.palette i := by funext x; simp [rename]
    rw [e]
    exact path
  · exact path.trans (Phase.route (a := a)
      ⟨z,renames ok i a,fun _ => .inr rfl⟩ (Vertex.route_proper ok path))

theorem name_step (e : Vertex.Step H p q) (i : Fin 6) (a : Ink) :
    Vertex.Step H (rename i a ∘ p) (rename i a ∘ q) := by
  obtain ⟨s,nz,r,rfl⟩ := e
  have aux : ∀ (u v t : Ink), (u+t) + (v+t) = u + v := by decide +kernel
  have eq : Vertex.chains H (rename i a ∘ p) (Binary.palette i s) =
      Vertex.chains H p s := by
    ext x y
    change (_ ∧ rename i a (p x) + rename i a (p y) = _) ↔ (_ ∧ p x + p y = s)
    rw [rename,rename,aux,palette_add]
    exact and_congr_right (fun _ => ⟨palette_inj _ _ _,congrArg _⟩)
  have z : Binary.palette i 0 = 0 := (show ∀ j, Binary.palette j 0 = 0 by decide +kernel) i
  refine ⟨_, fun bad => nz (palette_inj i s 0 (bad.trans z.symm)),r,?_⟩
  funext v
  simp only [Function.comp_apply,Vertex.flip]
  split_ifs with h k k
  · simp only [rename, ← palette_add, add_right_comm (Binary.palette i (p v)) (Binary.palette i s)]
  · rw [eq] at k; contradiction
  · rw [eq] at k; contradiction
  · rfl

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
