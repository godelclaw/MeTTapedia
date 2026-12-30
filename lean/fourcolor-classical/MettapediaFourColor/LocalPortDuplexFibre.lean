import MettapediaFourColor.LocalPortDuplexBlock

/-!
# Naming and resetting a six-site boundary without changing its multiplicity
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

abbrev Tags := Equiv.Perm Ink × Ink × Ink

def fibre (S : Finset (W → Ink)) (x y : W) (z : Fin 6 → W) (w : Word 6) (a b : Ink) :=
  S.filter (fun p => p x = a ∧ p y = b ∧ p ∘ z = w)

theorem at_fibre :
    p ∈ fibre S x y z w a b ↔ p ∈ S ∧ p x = a ∧ p y = b ∧ p ∘ z = w :=
  Finset.mem_filter

def rename (x y : W) (u : Tags) (p : W → Ink) :=
  Function.update (Tally.change x u.1 u.2.1 p) y u.2.2

theorem rename_inj (x y : W) (u : Tags) (hx : p x = q x) (hy : p y = q y)
    (e : rename x y u p = rename x y u q) : p = q := by
  funext i
  by_cases a : i = x
  · exact a.symm ▸ hx
  by_cases b : i = y
  · exact b.symm ▸ hy
  apply u.1.injective
  simpa only [rename,Tally.change,Function.update_of_ne b,Function.update_of_ne a,
    Function.comp_apply] using congrFun e i

variable [Finite W]

theorem replace (cl : Moment.Closed (away2 G x y) S) (hp : p ∈ S) (u : Tags) :
    rename x y u p ∈ S := by
  have hr : Tally.change x u.1 u.2.1 p ∈ S :=
    (Binary.Restore.at_site (G := holeAt G y) (I := (· = x)) cl (x := x) rfl _ _).mpr
      (renames (G := holeAt G y) (x := x) cl hp u.1)
  rw [away2,Binary.Restore.swap] at cl
  exact (Binary.Restore.at_site (G := holeAt G x) (I := (· = y)) cl (x := y) rfl _ _).mpr hr

theorem send (v : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ fibre S x y z w a b) (u : Tags) :
    rename x y u p ∈ fibre S x y z (u.1 ∘ w) u.2.1 u.2.2 := by
  obtain ⟨h,_,_,rfl⟩ := at_fibre.mp hp
  refine at_fibre.mpr ⟨replace cl h u,?_,Function.update_self _ _ _,?_⟩
  · rw [rename,Function.update_of_ne v.edge.ne]
    exact Function.update_self _ _ _
  funext i
  simp [rename,Tally.change,(v.free i).1,(v.free i).2]

theorem sizes (v : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (w : Word 6) (a b : Ink) (u : Tags) :
    (fibre S x y z w a b).card = (fibre S x y z (u.1 ∘ w) u.2.1 u.2.2).card := by
  have le (w : Word 6) (a b : Ink) (u : Tags) :
      (fibre S x y z w a b).card ≤ (fibre S x y z (u.1 ∘ w) u.2.1 u.2.2).card := by
    refine Finset.card_le_card_of_injOn (rename x y u) (fun _ h => send v cl h u) ?_
    intro p hp q hq e
    obtain ⟨_,i,j,_⟩ := at_fibre.mp hp
    obtain ⟨_,i',j',_⟩ := at_fibre.mp hq
    exact rename_inj _ _ _ (i.trans i'.symm) (j.trans j'.symm) e
  apply le_antisymm (le _ _ _ _)
  have f := le (u.1 ∘ w) u.2.1 u.2.2 (u.1.symm,a,b)
  have h : u.1.symm ∘ (u.1 ∘ w) = w := by ext i <;> simp
  simpa only [h] using f

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
