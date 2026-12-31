import MettapediaFourColor.AngleCircleChoice

/-!
# From finite row checks to a palette on arbitrary spherical inputs
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

noncomputable def solved (V B : Book) (p : Rule) (a : ℕ) :=
  indexed V a && (covers B a (kept V (mirror a)) && checked travel B 19 a) && serves p B a

theorem ready_pair {x y : Patch} (e : layer.extend.pairs x y) :
    Ready x ∧ Ready y ∧ together (spin turnWord) x y :=
  ⟨⟨e.1.1,e.2.1⟩,⟨e.1.2.1,e.2.2⟩,e.1.2.2⟩

theorem finish {B D V : Book} {p : Rule}
    (ok : certified rootMoves D 9 starts)
    (done : (allLabels D).all (solved V B p)) : Endgame := by
  have item := fun a h => Bool.and_eq_true_iff.mp (List.all_eq_true.mp done a h)
  have both := fun a h => Bool.and_eq_true_iff.mp (item a h).1
  have all : (allLabels D).all (indexed V) := List.all_eq_true.mpr (fun a h => (both a h).1)
  have test : certified travel B 19 (borders D V) := by
    refine List.all_eq_true.mpr ?_
    intro r m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact (both a h).2
  have valid : (allLabels D).all (serves p B) := List.all_eq_true.mpr (fun a h => (item a h).2)
  have rule := fun {x : Patch} (r : Ready x) => approved p ok all test valid r
  refine ⟨10,19,0,?_⟩
  change Nonempty (Palette layer.extend)
  refine ⟨⟨fun x => mode (p.kind (mark x.1)),reading p,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x y e
    exact congrArg mode (rule (ready_pair e).1).1
  · intro x y e
    obtain ⟨r,_,t⟩ := ready_pair e
    have m := (rule r).2.1
    rw [t.2.1] at m
    exact congrArg mode m
  · intro x y e h
    have r := (ready_pair e).1
    have z := (rule r).2.2
    have v : p.kind (mark x.1) = 1 := by
      unfold mode at h
      split_ifs at h
      assumption
    rw [purpose,v,top_mark r.good,decode_code (regular (centre r.good).here)] at z
    exact thin_of_test _ z
  · intro x y e h
    have r := (ready_pair e).1
    have z := (rule r).2.2
    have v : p.kind (mark x.1) = 2 := by
      unfold mode at h
      split_ifs at h
      assumption
    rw [purpose,v,top_mark r.good,decode_code (regular (centre r.good).here)] at z
    exact tiled_of_test _ z
  · intro x y e _
    have t := (ready_pair e).2.2
    rw [reading,reading,← t.1,t.2.1]
    exact p.symmetric _ _
  · intro x y e h
    have r := (ready_pair e).1
    have z := (rule r).2.2
    apply read_closed p ok all test r
    unfold mode at h
    unfold purpose at z
    split_ifs at h with a b
    simp only [a,b,↓reduceIte] at z
    exact z

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
