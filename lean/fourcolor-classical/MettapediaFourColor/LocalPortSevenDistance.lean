import MettapediaFourColor.LocalPortSevenTours

/-!
# Excluding every simultaneous pair if at most three positions are reachable

The shortest forward distance between two openings in a common
word is at most three. Changing the first index and normalizing the
first three colours exposes one of the five tested words.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord Seven
variable {d : I → G.Dart} {w : W}
namespace Cycle

variable (g : Geometry G) (few : Few D u m f)
include sphere g few

theorem Few.layout_of (c : Cycle D u d) (x : Offered D u m f d w)
    (at_zero : freeAt w 0) : ∃ v, Offered D u m f d v ∧ layout v ∧
      v 0 = 0 ∧ v 1 = A ∧ v 2 = B ∧ ∀ i j, v i = v j ↔ w i = w j := by
  have short := Few.short sphere g c few
  have sole := (sole_iff (short.full x)).mp at_zero
  have adj := Offered.proper sphere g c x
  let e := Equiv.swap (w 0) (0 : Ink)
  let r := e ∘ w
  have h : Offered D u m f d r := Offered.rename sphere g x _ _
  have s : r 0 = 0 := Equiv.swap_apply_left _ _
  have t : 0 ≠ r 1 := by rw [← s]; exact e.injective.ne (adj 0)
  let a := Equiv.swap (r 1) A
  let y := a ∘ r
  have l : Offered D u m f d y := Offered.rename sphere g h _ _
  have z : y 0 = 0 := by
    change a (r 0) = 0
    rw [s]
    exact Equiv.swap_apply_of_ne_of_ne t (by decide)
  have one : y 1 = A := Equiv.swap_apply_left _ _
  have ne : 0 ≠ y 2 := by
    rw [← z]
    exact a.injective.ne (e.injective.ne (fun u => (by decide : (2 : I) ≠ 0) (sole 2 u.symm)))
  have diff : A ≠ y 2 := by rw [← one]; exact a.injective.ne (e.injective.ne (adj 1))
  let b := Equiv.swap (y 2) B
  let v := b ∘ y
  have wv : Offered D u m f d v := Offered.rename sphere g l _ _
  have zero : v 0 = 0 := by
    change b (y 0) = 0
    rw [z]
    exact Equiv.swap_apply_of_ne_of_ne ne (by decide)
  have fst : v 1 = A := by
    change b (y 1) = A
    rw [one]
    exact Equiv.swap_apply_of_ne_of_ne diff (by decide)
  have snd : v 2 = B := Equiv.swap_apply_left _ _
  have names (i j) : v i = v j ↔ w i = w j :=
    (b.injective.eq_iff.trans a.injective.eq_iff).trans e.injective.eq_iff
  exact ⟨_,wv,classify (Offered.proper sphere g c wv) (short.full wv) zero fst snd
    (fun j u => sole j ((names _ _).mp u)),zero,fst,snd,names⟩

private theorem position (c : Cycle D u d) (x : Offered D u m f d w) {s}
    (pair : tandem w s) :
    ∃ b v, Cycle D u b ∧ Offered D u m f b v ∧ layout v ∧ Sole v s := by
  obtain ⟨i,l,r⟩ := pair
  have x' := x.root i
  have c' := reroot c i
  have z := (sole_iff ((Few.short sphere g c few).full x)).mp r
  obtain ⟨v,t,a,_,_,_,names⟩ := Few.layout_of sphere g few c' x' (by
    obtain ⟨k,y⟩ := l
    exact ⟨k,fun j ne => y _ (by simpa using ne : i+j ≠ i)⟩)
  exact ⟨_,v,c',t,a,fun j e => add_left_cancel (z (i+j) ((names _ _).mp e))⟩

theorem Few.no_one (c : Cycle D u d) (v) (x : Offered D u m f d v) :
    ¬tandem v 1 := by
  intro pair
  obtain ⟨_,_,a,y,h,k⟩ := position sphere g few c x pair
  exact (Few.short sphere g a few).no_near (funext (h.1 k) ▸ y)

theorem Few.no_two (c : Cycle D u d) (v) (x : Offered D u m f d v) :
    ¬tandem v 2 := by
  intro pair
  obtain ⟨_,_,a,y,h,k⟩ := position sphere g few c x pair
  apply (Few.short sphere g a few).no_mid _ (Few.no_one sphere g few a)
  rcases h.2.1 k with u|u
  · exact .inl (funext u ▸ y)
  exact .inr (funext u ▸ y)

theorem Few.no_three (c : Cycle D u d) (v) (x : Offered D u m f d v) :
    ¬tandem v 3 := by
  intro pair
  obtain ⟨_,_,a,y,h,k⟩ := position sphere g few c x pair
  apply (Few.short sphere g a few).no_far _ (fun j l =>
    ⟨Few.no_one sphere g few a j l,Few.no_two sphere g few a j l⟩)
  rcases h.2.2.1 k with u|u
  · exact .inl (funext u ▸ y)
  exact .inr (funext u ▸ y)

theorem Few.unique (c : Cycle D u d) (x : Offered D u m f d w) {i j : I}
    (a : freeAt w i) (b : freeAt w j) : i = j := by
  have tests (i j : I) : i = j ∨ i+1 = j ∨ i+2 = j ∨ i+3 = j ∨
      j+1 = i ∨ j+2 = i ∨ j+3 = i :=
    (show ∀ i j : I, i = j ∨ i+1 = j ∨ i+2 = j ∨ i+3 = j ∨
      j+1 = i ∨ j+2 = i ∨ j+3 = i by decide +kernel) i j
  rcases tests i j with u|u|u|u|u|u|u
  · exact u
  all_goals cases u
  all_goals exfalso
  · exact Few.no_one sphere g few c _ x ⟨_,a,b⟩
  · exact Few.no_two sphere g few c _ x ⟨_,a,b⟩
  · exact Few.no_three sphere g few c _ x ⟨_,a,b⟩
  · exact Few.no_one sphere g few c _ x ⟨_,b,a⟩
  · exact Few.no_two sphere g few c _ x ⟨_,b,a⟩
  exact Few.no_three sphere g few c _ x ⟨_,b,a⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
