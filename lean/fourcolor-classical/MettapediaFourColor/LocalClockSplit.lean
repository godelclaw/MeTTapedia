import MettapediaFourColor.LocalClockStart

/-!
Switch the component of l in the primal two-colour graph.
The difference of the two integrated face potentials is constant
along any walk of exterior faces carrying first bit 1. Its different
values on the two rim arcs certify separation.
-/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

structure Closed (G : SimpleGraph V) (R : V → V → V) (d : V → V → Ink)
    (S : V → V → Prop) : Prop where
  glue : ∀ ⦃x y⦄, G.Adj x y → (S x (R x y) ↔ S y x)
  step : ∀ ⦃x y⦄, G.Adj x y → (d x y).1 = 1 → (d y x).1 = 1 → (S x y ↔ S y x)

/-- Membership in the least closed set of darts containing (l,k). -/
def island (G : SimpleGraph V) (R : V → V → V) (d : V → V → Ink)
    (l k x y : V) := ∀ S, Closed G R d S → S l k → S x y

theorem closed (G : SimpleGraph V) (R : V → V → V) (d : V → V → Ink) (l k : V) :
    Closed G R d (island G R d l k) := by
  constructor
  · intro x y e
    exact ⟨fun h S t z => (t.glue e).mp (h S t z),fun h S t z => (t.glue e).mpr (h S t z)⟩
  intro x y e a b
  exact ⟨fun h S t z => (t.step e a b).mp (h S t z),fun h S t z => (t.step e a b).mpr (h S t z)⟩

theorem keepO (p : Paint G R i j k l m d) (t : island G R d l k x y) : (d x y).1 = 1 :=
  t (fun u v => (d u v).1 = 1)
    ⟨fun _ _ h => by rw [p.glue h],fun _ _ _ a b => iff_of_true a b⟩ (by rw [p.kl])

theorem fluctuation (a b c d : Ink) (e : a + b = c + d) : a+c = b+d :=
  (show ∀ a b c d : Ink, a+b = c+d → a+c = b+d by decide +kernel) _ _ _ _ e

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem separate (g : Geometry G) (p : Rim G (around D) i j k l m)
    (h : Paint G (around D) i j k l m d) (nt : ¬TaitColorable G) :
    ¬island G (around D) d l k i m ∧ ¬island G (around D) d l k j i := by
  have t := h.single g (around_rho D sphere g) p
  let a : Ink := (0,1)
  let H := tracks G (diff d) a
  have z : ¬H.Reachable l m := t.apart g nt (by decide)
  obtain ⟨w,b⟩ := sides_of_single D sphere g (t.recolour l a)
  let S := fun x y => d x y + w x y ≠ w l m
  have u : Closed G (around D) d S := by
    refine ⟨fun x y e => by unfold S; rw [h.glue e,b.glue e],?_⟩
    intro x y e v r
    have eq : d x y + d y x = w x y + w y x := by
      rw [b.edge e,recolour_eq e,delta]
      split
      · exact (show ∀ u v : Ink, u.1 = 1 → v.1 = 1 →
          u+v = exchangeInk (0,1) (u+v) by decide +kernel) _ _ v r
      rfl
    unfold S
    rw [fluctuation _ _ _ _ eq]
  have at_rim (x y : V) (e : G.Adj x y) (r : hub i j k l m x y) :
      S y x ↔ d y x ≠ recolour G l a (diff d) s(x,y) := by
    rw [← b.edge e,centre_constant p b r]
    unfold S
    exact (show ∀ a b c : Ink, (a+b ≠ c ↔ a ≠ c+b) by decide +kernel) _ _ _
  have ok : S l k := by
    rw [at_rim k l p.kl (.inr (.inr (.inl ⟨rfl,rfl⟩))),
      Sym2.eq_swap (a := k),recolour_eq p.kl.symm,ite_eq_left (show H.Reachable l l from .refl l),
      delta,h.centre (.inr (.inr (.inl ⟨rfl,rfl⟩))),h.kl]
    decide
  have ni : ¬H.Reachable l i := by
    intro q
    apply z
    refine q.trans (Adj.reachable (Adj.symm ((on_track p.mi).mpr ?_)))
    rw [delta,h.mi,h.centre (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))]
    decide
  refine ⟨fun q => ?_,fun q => ?_⟩
  · have v := q S u ok
    rw [at_rim m i p.mi (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))),recolour_eq p.mi,
        ite_eq_right z,delta,h.centre (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))),zero_add] at v
    exact v rfl
  have v := q S u ok
  rw [at_rim i j p.ij (.inl ⟨rfl,rfl⟩),recolour_eq p.ij,ite_eq_right ni,
    delta,h.centre (.inl ⟨rfl,rfl⟩),zero_add] at v
  exact v rfl

end
end FourColor.Augment.Local.Clock
