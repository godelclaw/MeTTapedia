import MettapediaFourColor.LocalPortBlinkSlack
import MettapediaFourColor.LocalPortBlinkRefill

/-!
# Two flanks and a far side from every exterior colouring
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

def PortAt (G H : SimpleGraph W) (p : W → Ink) (u v : W) :=
  ∃ q, Vertex.Route H p q ∧ Defect G u v q

/-- Each opening uses the same class. The witnesses may differ, and
any two can be connected by exchanges on that common graph. -/
structure Options (G H : SimpleGraph W) (p : W → Ink) (x y h : W) (v7 : Fin 7 → W) :
    Prop where
  middle : PortAt G H p x y
  first : PortAt G H p h x
  second : PortAt G H p h y
  after : PortAt G H p h (v7 4)
  before : PortAt G H p h (v7 0)
  far : PortAt G H p h (v7 5) ∨ PortAt G H p h (v7 6)

omit [G.LocallyFinite] in
theorem PortAt.between {H : SimpleGraph W} (ok : Vertex.Proper H p)
    (reach : Vertex.Route H p q) (e : PortAt G H p u v) : PortAt G H q u v := by
  obtain ⟨r,k,l⟩ := e
  exact ⟨r,(Moment.reverse ok reach).trans k,l⟩

variable (geo : WheelGeometricDomain.Data R) (f : Moment.Triangle.Rows R x y h v7)
  (d₀ : Divides (holeAt G x) (Moment.Triangle.first y h v7))
  (d₁ : Divides (holeAt G y) (Moment.Triangle.second h x v7))

variable (d₂ : Divides (holeAt G h) (Moment.Triangle.third x y v7))
include geo f d₀ d₁ d₂

/-- Start anywhere in the triple exterior, with no supplied fault.
The conclusion holds separately for each actual Kempe class. -/
theorem options [Finite W] (ok : Vertex.Proper (erase G (Moment.Triangle.inside x y h)) p) :
    let H := erase G (Moment.Triangle.inside x y h)
    (∃ q, Vertex.Route H p q ∧ Vertex.Proper G q) ∨ Options G H p x y h v7 := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G (Moment.Triangle.inside x y h)
  let P := Vertex.Route H p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · exact .inl done
  have no (q) (e : P q) (v : Vertex.Proper G q) := done ⟨q,e,v⟩
  obtain ⟨a,c,l,r,_,size,t,x0,y1,j,k,u,m⟩ := populations (P := P)
    geo f d₀ d₁ d₂ (Stable.orbit H p) no
  obtain ⟨q,path,hq⟩ := first_two f d₀ d₁ ok
  have nonempty : (Moment.slice (holeAt G h) P).Nonempty :=
    ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,path⟩⟩
  have big := Finset.card_pos.mpr nonempty
  have pos : 0 < 10 * (a + c) := size ▸ Int.natCast_pos.mpr big
  have open_at (i j) (gt : 0 < Moment.count P G i j) : PortAt G H p i j := by
    obtain ⟨q,d,e⟩ := Moment.counted.mp gt
    exact ⟨q,e,d⟩
  refine .inr ⟨open_at _ _ ?_,open_at _ _ ?_,open_at _ _ ?_,
    open_at _ _ ?_,open_at _ _ ?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  rcases lt_or_ge 0 c with cc|cc
  · exact .inl (open_at _ _ (by omega))
  exact .inr (open_at _ _ (by omega))

theorem route_to_side [Finite W] {t' : W}
    (ok : Vertex.Proper (erase G (Moment.Triangle.inside x y h)) p)
    (side : t' = v7 0 ∨ t' = v7 4) :
    ∃ q, Vertex.Route (erase G (Moment.Triangle.inside x y h)) p q ∧
      (Vertex.Proper G q ∨ Defect G h t' q) := by
  rcases options geo f d₀ d₁ d₂ ok with ⟨q,r,g⟩|o
  · exact ⟨q,r,.inl g⟩
  have hit : PortAt G (erase G (Moment.Triangle.inside x y h)) p h t' :=
    side.elim (fun e => e.symm ▸ o.before) (fun e => e.symm ▸ o.after)
  obtain ⟨q,r,d⟩ := hit
  exact ⟨q,r,.inr d⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
