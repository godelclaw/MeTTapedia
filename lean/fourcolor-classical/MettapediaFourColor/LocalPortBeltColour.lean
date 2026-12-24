import MettapediaFourColor.LocalPortBeltTransfer

/-!
# Colouring from any outer six on the alternating rim

Start at its spoke opposite the incident five, in the direction
with a six at the outer tip. A failure would make one of the
weak comparisons around the hub strict. All the counts use
the class of this one starting colouring. The hub itself is
retained in the common exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {o : W} {k : ℕ} [NeZero k] {l : Fin k → W}

namespace Belt
variable (f : Belt R o) [Finite W] (atlas : Atlas R)
include f atlas

theorem retained : ¬ band R o o := by
  rintro (e|⟨a,b,c,t⟩)
  · exact e.ne rfl
  have inv := Corner.rotate R atlas.geo.triangular c
  have rev := Corner.rotate R atlas.geo.triangular t
  rcases f c with ⟨d,_,_⟩|⟨d,_,_⟩
  · obtain ⟨r,row,l,u⟩ := RimAt.start atlas.geo d inv
    have e : Corner R a (r 2) b := by
      have q : Corner R a (r 2) (r 1) := row.order 1
      rwa [u] at q
    exact row.dist.ne (by decide : (2 : Fin 5) ≠ 0) ((corner_left_unique e rev).trans l.symm)
  obtain ⟨r,row,l,u⟩ := RimAt.start atlas.geo d inv
  have e : Corner R a (r 2) b := by
    have q : Corner R a (r 2) (r 1) := row.order 1
    rwa [u] at q
  exact row.dist.ne (by decide : (2 : Fin 6) ≠ 0) ((corner_left_unique e rev).trans l.symm)

theorem each (c : RimAt R o l) (j : Fin k)
    (five : G.degree (l (j + 1 + 1)) = 5) :
    ∃ (h : W) (r : Fin 6 → W), RimAt R h r ∧ r 1 = l (j + 1 + 1) ∧ r 2 = l (j + 1) ∧
      ∀ p, Defect G h (r 4) p →
        ∃ q, Vertex.Route (erase G (band R o)) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨h,r,row,hx,hv,send⟩ :=
    f.transfer atlas.geo (c.order (j + 1)) (c.order j) five
  refine ⟨h,r,row,hx,hv,?_⟩
  intro p start
  let P := Vertex.Route (erase G (band R o)) p
  by_contra miss
  have d : Blocked R (band R o) P := ⟨atlas,.orbit _ _,fun q t ok => miss ⟨q,t,ok⟩⟩
  have eq := f.constant d c j five
  have z := (send.tight d eq.ge eq.ge).2.2
  exact z.not_gt (counted.mpr ⟨p,start,.refl⟩)

theorem source :
    ∃ w : G.Dart, band R o w.fst ∧
      ∀ p, Defect G w.fst w.snd p →
        ∃ q, Vertex.Route (erase G (band R o)) p q ∧ Vertex.Proper G q := by
  have pos := lt_of_lt_of_le (by decide : 0 < 5) (atlas.geo.minimum_degree o)
  let _ : NeZero (G.degree o) := ⟨pos.ne'⟩
  obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj o).mp pos
  obtain ⟨r,c,_⟩ := RimAt.around atlas.geo (k := G.degree o) rfl e
  obtain ⟨i,five⟩ : ∃ i, G.degree (r i) = 5 := by
    rcases f (c.order 0) with ⟨u,_⟩|⟨_,u,_⟩
    · exact ⟨_,u⟩
    exact ⟨_,u⟩
  let j := i - 1 - 1
  have d : G.degree (r (j + 1 + 1)) = 5 := by
    have e : j + 1 + 1 = i := by
      unfold j
      rw [sub_add_cancel,sub_add_cancel]
    rwa [e]
  obtain ⟨h,l,t,a,b,win⟩ := f.each atlas c j d
  have e : Corner R h (r (j + 1)) (r (j + 1 + 1)) := by
    have t' : Corner R h (l 2) (l 1) := t.order 1
    rwa [a,b] at t'
  exact ⟨dart (t.spoke 4),.inr ⟨_,_,c.order (j + 1),Corner.rotate R atlas.geo.triangular e⟩,win⟩

theorem colour (supply : ∀ w : G.Dart, ∃ p, Defect G w.fst w.snd p) :
    ∃ p, Vertex.Proper G p := by
  obtain ⟨w,_,step⟩ := f.source atlas
  obtain ⟨p,start⟩ := supply w
  obtain ⟨q,_,ok⟩ := step p start
  exact ⟨q,ok⟩

end Belt
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
