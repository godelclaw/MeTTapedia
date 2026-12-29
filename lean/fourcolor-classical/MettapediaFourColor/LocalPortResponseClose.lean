import MettapediaFourColor.LocalPortResponseCorner

/-!
# Where the four exits force a colouring

Two gains suffice if the second arrives at *any* spoke of another
seven whose middle load is at most the starting one. Indeed
(9/4)(5/4) = 45/16 > 44/16 = 11/4. The rows can overlap or
coincide. A different closing move tests the far triangle of a six.
Each result keeps the route in the specified exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Blocked Rows Atlas Lead rate dart)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p : W → Ink} {P : (W → Ink) → Prop} {S : W → Prop}
  {e a b : G.Dart} [G.LocallyFinite]

/-- An entrance to the failed gain can be anywhere along a chain of
transfers. The final strict comparison takes place in its last chart. -/
inductive Stop (R : Data G) (S : W → Prop) : G.Dart → Prop
  | corner {h : W} {J Y : Fin 7 → W} (f : Triple.Turn R S h J Y)
      (first : ∀ i : Fin 7, i.val < 3 → G.degree (J i) = 5)
      (close : remote G S J Y) : Stop R S (dart (f.row.wheel.spoke 1))
  | returnTo {h : W} {J Y : Fin 7 → W} (f : Triple.Turn R S h J Y)
      (i : Fin 7) {e a : G.Dart}
      (high : Send R S e a)
      (grow : Step R S a (dart (f.row.wheel.spoke i)))
      (back : Lead R S (dart (f.row.wheel.spoke 1)) e) : Stop R S e

theorem Stop.zero [Fintype W] [DecidableEq W] (cuts : Cuts R) (d : Blocked R S P)
    (close : Stop R S e) : ¬ 0 < rate P e := by
  cases close with
  | corner f first site => exact empty d cuts f first site
  | returnTo f i high grow back =>
    have u := high.grow cuts d
    have v := grow.grow cuts d
    have y := back.compare d
    have z : 4 * rate P (dart (f.row.wheel.spoke i)) ≤
        11 * rate P (dart (f.row.wheel.spoke 1)) := ((profile cuts d f).range i).2
    omega

theorem closes [Finite W] (atlas : Atlas R) (cuts : Cuts R)
    (chain : Relation.ReflTransGen (Pass R S) e a) (close : Stop R S a)
    (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨q,r,g|g⟩ := transport atlas cuts chain start
  · exact ⟨q,r,g⟩
  by_contra fail
  have d : Blocked R S (Vertex.Route (erase G S) p) :=
    ⟨atlas,.orbit _ p,fun w t ok => fail ⟨w,t,ok⟩⟩
  exact close.zero cuts d (counted.mpr ⟨q,g,r⟩)

def patch (h : W) (J Y : Fin 7 → W) (left : Bool) (x : W) : Prop :=
  core h J x ∨ if left then x = J 3 ∨ x = J 4 ∨ x = Y 4
                        else x = J 6 ∨ x = J 5 ∨ x = Y 6

def sight (G : SimpleGraph W) [G.LocallyFinite] (J Y : Fin 7 → W) (left : Bool) : Prop :=
  if left then G.degree (J 3) = 6 ∧ G.degree (J 4) = 5 ∧ G.degree (Y 4) = 5
          else G.degree (J 6) = 6 ∧ G.degree (J 5) = 5 ∧ G.degree (Y 6) = 5

theorem repair [Finite W] (atlas : Atlas R) (cuts : Cuts R) (b : Rows R h J Y)
    (r : RimAt R h (spokes J)) (d : Divides (erase G (· = h)) (spokes J))
    (first : ∀ i : Fin 7, i.val < 3 → G.degree (J i) = 5)
    (left : Bool) (side : sight G J Y left)
    (i : Fin 7) (start : Defect G h (J i) p) :
    ∃ q, Vertex.Route (erase G (patch h J Y left)) p q ∧ Vertex.Proper G q := by
  have sites (j : Fin 7) (k : j.val < 3) : patch h J Y left (J j) := by
    left; left
    fin_cases j
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    all_goals contradiction
  let f : Triple.Turn R (patch h J Y left) h J Y := ⟨b,r,d,.inl (.inr rfl),sites⟩
  apply closes atlas cuts (.single (.through f i 1)) (.corner f first _) start
  cases left <;> simp only [sight,Bool.false_eq_true,ite_true,ite_false] at side
  · exact .inr ⟨.inr (.inl rfl),side.1,⟨.inr (.inr (.inl rfl)),side.2.1⟩,
      ⟨.inr (.inr (.inr rfl)),side.2.2⟩⟩
  exact .inl ⟨.inr (.inl rfl),side.1,⟨.inr (.inr (.inl rfl)),side.2.1⟩,
    ⟨.inr (.inr (.inr rfl)),side.2.2⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
