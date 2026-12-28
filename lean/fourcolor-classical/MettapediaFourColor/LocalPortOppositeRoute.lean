import MettapediaFourColor.LocalPortOppositeBudget
import MettapediaFourColor.LocalPortOppositeDisk
import MettapediaFourColor.LocalPortHingeBend

/-!
# Choosing either exit, even with no return path from the other

An opening at the middle five forces at least 9/4 as many openings at
*each* opposite spoke. A six can divert at most one copy back toward
the source, so at least 5/4 copies reach the remaining edge of a bend.
All comparisons use one class of the same exterior. A nonempty cycle
of such instructions therefore lifts an actual starting colouring.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Rows Atlas Blocked Lead dart rate Bend Rise)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p q : W → Ink} {P : (W → Ink) → Prop} {S : W → Prop}
  {e a b : G.Dart} [G.LocallyFinite]

abbrev Cuts (R : Data G) :=
  ∀ ⦃h J Y⦄, Rows R h J Y → RimAt R h (spokes J) →
    PlanarCuts (outer G h J) (rim J Y)

theorem split [Fintype W] [DecidableEq W] (cuts : Cuts R) (f : Triple.Turn R S h J Y)
    (d : Blocked R S P) (i : Fin 7) (exit : i = 4 ∨ i = 5) :
    9 * count P G h (J 1) ≤ 4 * count P G h (J i) := by
  have st : Stable (outer G h J) P := by
    apply Triple.restrict d.stable
    rintro k ((rfl|rfl|rfl)|rfl)
    exacts [f.run 2 (by decide),f.run 1 (by decide),f.run 0 (by decide),f.sh]
  have eq := ports f.row st f.order (cuts f.row f.order) d.no
  have g := f.amplify d
  rcases exit with rfl|rfl <;> omega

/-- A directed comparison using one specified opposite exit. -/
inductive Send (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | via {h : W} {J Y : Fin 7 → W} (f : Triple.Turn R S h J Y)
      (i : Fin 7) (exit : i = 4 ∨ i = 5) {a b : G.Dart} :
      Lead R S a (dart (f.row.wheel.spoke 1)) →
      Lead R S (dart (f.row.wheel.spoke i)) b → Send R S a b

/-- Send directly or turn through a six. We can also use any of the
earlier two-branch comparisons where both branches arrive. -/
inductive Step (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | direct {e a : G.Dart} : Send R S e a → Step R S e a
  | both {e a : G.Dart} : Rise R S e a → Step R S e a
  | bend {e a : G.Dart} {u x y h v : W} (uv : G.Adj u v) (ux : G.Adj u x) (uy : G.Adj u y) :
      S u → G.degree u = 6 → (Bend R u y x h v ∨ Bend R u v h x y) →
      Send R S e (dart uv) → Lead R S (dart ux) e → Lead R S (dart uy) a →
      Step R S e a

section Count
variable [Fintype W] [DecidableEq W] (cuts : Cuts R) (d : Blocked R S P)
include cuts d

theorem Send.grow (s : Send R S e a) : 9 * rate P e ≤ 4 * rate P a := by
  cases s with
  | via f i exit l m =>
    have g : 9 * rate P (dart (f.row.wheel.spoke 1)) ≤ 4 * rate P (dart (f.row.wheel.spoke i)) :=
      split cuts f d i exit
    exact (mul_le_mul_of_nonneg_left (l.compare d) (by decide : (0:ℤ) ≤ 9)).trans
      (g.trans (mul_le_mul_of_nonneg_left (m.compare d) (by decide)))

theorem Step.grow (s : Step R S e a) : 5 * rate P e ≤ 4 * rate P a := by
  have pos : 0 ≤ rate P e := nonneg
  cases s with
  | direct u => have := u.grow cuts d; omega
  | both u => have := Triple.Feeds.grow u d; omega
  | bend uv ux uy su six bend step back out =>
    have hi : rate P (dart uv) ≤ rate P (dart uy) + rate P (dart ux) :=
      Bend.upper d su six bend
    have top := step.grow cuts d
    have l := back.compare d
    have m := out.compare d
    omega

theorem increase (chain : Relation.TransGen (Step R S) e a) (pos : 0 < rate P e) :
    rate P e < rate P a := by
  induction chain with
  | single s => have := s.grow cuts d; omega
  | tail _ s ih => have := s.grow cuts d; omega

end Count

theorem transport [Finite W] (atlas : Atlas R) (cuts : Cuts R)
    (chain : Relation.TransGen (Step R S) e a) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ (Vertex.Proper G q ∨ Defect G a.fst a.snd q) := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,t,u⟩ := done
    exact ⟨q,t,.inl u⟩
  have d : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => done ⟨q,r,ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p,start,.refl⟩
  obtain ⟨q,u,t⟩ := counted.mp (pos.trans (increase cuts d chain pos))
  exact ⟨q,t,.inr u⟩

theorem closes [Finite W] (atlas : Atlas R) (cuts : Cuts R)
    (chain : Relation.TransGen (Step R S) e e) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra fail
  have d : Blocked R S (Vertex.Route (erase G S) p) :=
    ⟨atlas,.orbit _ p,fun q t ok => fail ⟨q,t,ok⟩⟩
  exact (increase cuts d chain (counted.mpr ⟨p,start,.refl⟩)).false

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
