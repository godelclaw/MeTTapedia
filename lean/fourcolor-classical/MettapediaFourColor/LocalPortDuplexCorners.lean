import MettapediaFourColor.LocalPortDuplexOdd
import MettapediaFourColor.LocalPortFloodOrigin

/-!
# Both ways to read the two adjacent vacancies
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

def rot (z : Fin 6 → W) := fun i => z (i+3)
def mirror (z : Fin 6 → W) := fun i => z (3-i)
def cap (z : Fin 6 → W) (y : W) : Fin 5 → W := ![z 0,z 1,z 2,z 3,y]

theorem half_turn (v : PairPatch G x y z) : PairPatch G y x (rot z) where
  edge := v.edge.symm
  first p c := v.second p c
  second p c := v.first p c
  free i := (v.free _).symm
  ring i := by
    rw [away2,Binary.Restore.swap]
    unfold rot
    rw [add_right_comm]
    exact v.ring _
  divides := by
    rw [away2,Binary.Restore.swap]
    exact Height.Flood.shift_divides v.divides 3

theorem reflect (v : PairPatch G x y z) : PairPatch G x y (mirror z) where
  edge := v.edge
  first p c := by
    rw [v.first]
    change spare (p (z 0)) (p (z 1)) (p (z 2)) (p (z 3)) c ↔
      spare (p (z 3)) (p (z 2)) (p (z 1)) (p (z 0)) c
    unfold spare
    tauto
  second p c := by
    rw [v.second]
    change spare (p (z 3)) (p (z 4)) (p (z 5)) (p (z 0)) c ↔
      spare (p (z 0)) (p (z 5)) (p (z 4)) (p (z 3)) c
    unfold spare
    tauto
  free i := v.free _
  ring i := by
    unfold mirror
    have e := (v.ring (3-(i+1))).symm
    rw [show (3 : Fin 6)-(i+1)+1 = 3-i by abel] at e
    exact e
  divides := by
    change Divides _ (fun i => z (3-i))
    simpa only [sub_eq_add_neg,add_comm (3 : Fin 6)] using
      (PlanarCuts.reverse_divides (Height.Flood.shift_divides v.divides 3))

theorem corners (v : PairPatch G x y z) (i : W) :
    (holeAt G y).Adj x i ↔ i = z 0 ∨ i = z 1 ∨ i = z 2 ∨ i = z 3 := by
  let p : W → Ink := fun j => if j = i then 0 else (1,1)
  have r := v.first p 0
  have n : (0 : Ink) ≠ (1,1) := by decide
  change avoid _ _ _ _ ↔ spare (p (z 0)) (p (z 1)) (p (z 2)) (p (z 3)) 0 at r
  have m (a) : (0 : Ink) ≠ p a ↔ i ≠ a := by
    simp [p,n,eq_comm]
  simp only [spare,m] at r
  have h : avoid (holeAt G y) x p 0 ↔ ¬ (holeAt G y).Adj x i := by
    simp only [avoid,m]
    grind
  rw [h] at r
  tauto

theorem corner_ring (v : PairPatch G x y z) : Ring G x (cap z y) := by
  have e0 := (corners v _).mpr (.inl rfl)
  have e1 := (corners v _).mpr (.inr (.inl rfl))
  have e2 := (corners v _).mpr (.inr (.inr (.inl rfl)))
  have e3 := (corners v _).mpr (.inr (.inr (.inr rfl)))
  have k := (corners (half_turn v) _).mpr (.inl rfl)
  have m := (corners (half_turn v) _).mpr (.inr (.inr (.inr rfl)))
  have f (i) := (v.ring i).2.2.2.2
  constructor
  · intro j
    fin_cases j
    exacts [e0.2.2,e1.2.2,e2.2.2,e3.2.2,v.edge]
  · intro j
    fin_cases j
    exacts [f 0,f 1,f 2,k.2.2.symm,m.2.2]
  intro i hi
  by_cases u : i = y
  · exact ⟨4,u.symm⟩
  rcases (corners v i).mp ⟨v.edge.ne,u,hi⟩ with rfl|rfl|rfl|rfl
  exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
