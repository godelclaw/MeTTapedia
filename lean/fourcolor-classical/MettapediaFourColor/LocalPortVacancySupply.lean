import MettapediaFourColor.LocalPortVacancyAnchor
import MettapediaFourColor.LocalPortVacancyFan

/-!
# Geometric supply from connectivity and a condition on neighbours

A connected region of fives and sixes spans from every internal edge
when each vertex sees at most one neighbour outside. Only the local
rotations and the connectivity of the induced graph are used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable {a b v w : W}

def OneOutside (G : SimpleGraph W) (s : Finset W) :=
  ∀ x ∈ s, ∀ i, G.Adj x i → i ∉ s → ∀ j, G.Adj x j → j ∉ s → i = j

variable [G.LocallyFinite] [Finite W]

theorem OneOutside.fan (o : OneOutside G s) (low : Low G s)
    (geo : WheelGeometricDomain.Data R)
    (mx : x ∈ s) (my : y ∈ s) (mv : v ∈ s) (e : G.Adj x y) (a : G.Adj x v) :
    Sheet G s x y x v := by
  rcases low _ mx with five|six
  · obtain ⟨_,r,_⟩ := RimAt.around geo five e
    exact cross_fan r geo.triangular (by decide) (o _ mx) my mv e a
  obtain ⟨_,r,_⟩ := RimAt.around geo six e
  exact cross_fan r geo.triangular (by decide) (o _ mx) my mv e a

theorem OneOutside.follow (o : OneOutside G s) (low : Low G s)
    (geo : WheelGeometricDomain.Data R)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y)
    (v : (↑s : Set W)) (walk : (G.induce (↑s : Set W)).Reachable ⟨x,mx⟩ v) :
    ∃ w, Sheet G s x y v.val w := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact ⟨y,.start⟩
  | @tail i j _ edge ih =>
    obtain ⟨w,e⟩ := ih
    obtain ⟨mi,mw,iw⟩ := e.valid mx my xy
    exact ⟨i.val,(e.compose (o.fan low geo mi mw j.property iw edge)).swap⟩

theorem OneOutside.supply (o : OneOutside G s) (low : Low G s)
    (geo : WheelGeometricDomain.Data R)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y) : Spanned G s x y :=
  fun i mi => o.follow low geo mx my xy ⟨i,mi⟩ (conn _ _)

theorem OneOutside.all_edges (o : OneOutside G s) (low : Low G s)
    (geo : WheelGeometricDomain.Data R)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y)
    (ma : a ∈ s) (mb : b ∈ s) (ab : G.Adj a b) : Sheet G s x y a b := by
  obtain ⟨w,e⟩ := o.supply low geo conn mx my xy a ma
  obtain ⟨_,mw,aw⟩ := e.valid mx my xy
  exact e.compose (o.fan low geo ma mw mb aw ab)

theorem OneOutside.neighbour (o : OneOutside G s) (low : Low G s) (mx : x ∈ s) :
    ∃ y ∈ s, G.Adj x y := by
  by_contra fail
  have one : (G.neighborFinset x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i mi j mj
    have e := (mem_neighborFinset _ _ _).mp mi
    have f := (mem_neighborFinset _ _ _).mp mj
    exact o _ mx _ e (fun m => fail ⟨i,m,e⟩) _ f (fun m => fail ⟨j,m,f⟩)
  rw [card_neighborFinset_eq_degree] at one
  rcases low _ mx with h|h <;> omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
