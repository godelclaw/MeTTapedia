import MettapediaFourColor.LocalPortBinaryEdge

/-!
# Six permutations of the three named differences
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

def axisA : Fin 6 → Ink := ![0,ink 1,ink 2,ink 3,ink 1,ink 2]
def axisB : Fin 6 → Ink := ![0,0,0,0,ink 2,ink 1]
def palette (i : Fin 6) : Ink → Ink := Crown.name (axisB i) ∘ Crown.name (axisA i)

theorem palette_route [Finite W] (ok : Vertex.Proper H p) (i : Fin 6) :
    Vertex.Route H p (palette i ∘ p) := by
  have t := Crown.paint ok (axisA i) 0
  have u := Crown.paint (Vertex.route_proper ok t) (axisB i) 0
  simp only [add_zero] at t u
  exact t.trans u

theorem palette_add : ∀ i (x y : Ink),
    palette i x + palette i y = palette i (x + y) := by decide +kernel

theorem palette_inj : ∀ i (x y : Ink), palette i x = palette i y → x = y := by decide +kernel

variable {z : Fin 6 → W} {v : W → Ink}

theorem indexed (d : PlanarCuts H z) (u : p ∘ z = pair west hinge)
    (w : q ∘ z = pair west hinge) {i j : Fin 6}
    (e : record H (palette i ∘ p) = record H (palette j ∘ q)) :
    i = j ∧ record H p = record H q := by
  have diff (b : Adjacent H) : palette i (record H p b) = palette j (record H q b) := by
    rw [record,record,Cube.name,Cube.name,← palette_add,← palette_add]
    exact congrFun e b
  have edge (k : Fin 6) :
      palette i (Six.change (pair west hinge) k) = palette j (Six.change (pair west hinge) k) := by
    conv => lhs; rw [← u]
    conv => rhs; rw [← w]
    exact diff ⟨(z k,z (k+1)),d.rim k⟩
  have same : ∀ i j, palette i (Six.change (pair west hinge) 0) =
      palette j (Six.change (pair west hinge) 0) →
      palette i (Six.change (pair west hinge) 1) =
      palette j (Six.change (pair west hinge) 1) → i = j := by decide +kernel
  obtain rfl := same i j (edge 0) (edge 1)
  exact ⟨rfl,funext fun b => palette_inj _ _ _ (diff b)⟩

theorem Flat.constant (d : PlanarCuts H z) (h : Flat H v) (i : Fin 6) :
    v (z i) = v (z 0) := by
  have a : ∀ i, (v ∘ z) i = (v ∘ z) (i+1) := fun j => h (d.rim j)
  have s (f : Fin 6 → Ink) (k : ∀ j, f j = f (j+1)) (l : Fin 6) : f l = f 0 := by
    have e0 : f 0 = f 1 := k 0
    have e1 : f 1 = f 2 := k 1
    have e2 : f 2 = f 3 := k 2
    have e3 : f 3 = f 4 := k 3
    have e4 : f 4 = f 5 := k 4
    fin_cases l
    · rfl
    · exact e0.symm
    · exact (e0.trans e1).symm
    · exact ((e0.trans e1).trans e2).symm
    · exact (((e0.trans e1).trans e2).trans e3).symm
    · exact ((((e0.trans e1).trans e2).trans e3).trans e4).symm
  exact s (v ∘ z) a i

theorem named (d : PlanarCuts H z) (u : p ∘ z = pair west hinge) (h : Flat H v)
    (i : Fin 6) : Six.signature (((palette i ∘ p) + v) ∘ z) = Chamber.signatures 6 := by
  have k : ((palette i ∘ p) + v) ∘ z = fun j => palette i (pair west hinge j) + v (z 0) := by
    rw [← u]
    funext j
    simp only [Function.comp_apply,Pi.add_apply,h.constant d j]
  rw [k]
  exact (show ∀ i c, Six.signature (fun j => palette i (pair west hinge j) + c) =
    Chamber.signatures 6 by decide +kernel) _ _

end
end FourColor.Augment.Local.Port.Vertex.Binary
