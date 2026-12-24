import MettapediaFourColor.LocalPortRegionThin

/-!
# Two consecutive exterior vertices cannot bridge a five-vertex side

Adding both vertices absorbs two exits and creates at most two new
ones. This would separate seven vertices from at least six by at
most five edges.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

omit [DecidableEq V] in
include g in
theorem single_exit {T : V → Prop} (u : K.Adj i j) (v : K.Adj i k)
    (jk : j ≠ k) (a : T j) (b : T k) (e : K.Adj i x) (f : K.Adj i y)
    (c : ¬ T x) (d : ¬ T y) : x = y := by
  obtain ⟨z,_,_,all⟩ := last_neighbor g u v jk
  have only {w} (h : K.Adj i w) (t : ¬ T w) : w = z := by
    rcases (all w).mp h with rfl|p|rfl
    · exact (t a).elim
    · exact p
    · exact (t b).elim
  exact (only e c).trans (only f d).symm

include g in
theorem no_ear (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (thin : Thin K S) (five : (side S).card = 5)
    (a : S i) (b : ¬ S j) (c : ¬ S k) (d : S l)
    (u : K.Adj i j) (v : K.Adj j k) (w : K.Adj k l) (ne : i ≠ l) : False := by
  let T (t : V) := S t ∨ t = j ∨ t = k
  have sub : ∀ ⦃t⦄, S t → T t := fun _ h => .inl h
  have tj : T j := .inr (.inl rfl)
  have tk : T k := .inr (.inr rfl)
  have card : (side T).card = 7 := by
    have e : side T = insert j (insert k (side S)) := by ext; simp [T,or_comm,or_left_comm]
    rw [e,Finset.card_insert_of_notMem (by simp [v.ne,b]),
      Finset.card_insert_of_notMem (by simp [c]),five]
  have thinT : Thin K T := by
    intro t x y h e f p q
    rcases h with old|rfl|rfl
    · exact thin old e f (mt (fun z => sub z) p) (mt (fun z => sub z) q)
    · exact single_exit g u.symm v (fun h => c (h ▸ a)) (sub a) tk e f p q
    exact single_exit g v.symm w (fun h => b (h.symm ▸ d)) tj (sub d) e f p q
  have hi : width K T ≤ ((side T).erase i |>.erase l).card := by
    apply thinT.count
    intro t x h e f
    rw [Finset.mem_erase,Finset.mem_erase,mem_side]
    refine ⟨?_,?_,h⟩
    · rintro rfl
      exact f ((thin d w.symm e c (mt (fun z => sub z) f)) ▸ tk)
    rintro rfl
    exact f ((thin a u e b (mt (fun z => sub z) f)) ▸ tj)
  rw [Finset.card_erase_of_mem (by simp [ne.symm,sub d]),
    Finset.card_erase_of_mem (mem_side.mpr (sub a)),card] at hi
  have total := sum_sides T
  have lo := six g internal (S := T) (by omega) (by omega)
  omega

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
