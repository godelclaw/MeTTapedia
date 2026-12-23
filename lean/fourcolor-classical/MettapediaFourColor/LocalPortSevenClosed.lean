import MettapediaFourColor.LocalPortSevenChords
import MettapediaFourColor.LocalPortMatching
import MettapediaFourColor.LocalPortTransfer

/-!
# A mark between two heptagons

If neither side can reach four positions then every mixed trajectory
stays at the original undirected mark. Even after arbitrarily many
changes of side, its fields are exactly the original fixed-mark class.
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

abbrev Still (D : Data G) (m : G.Dart) (f : Sym2 V → Ink) :=
  ∀ ⦃n : G.Dart⦄ ⦃h⦄, Tour D (left D m) (m,f) (n,h) →
    n = m ∧ Walk G m.fst m.snd f h

include sphere in
theorem Few.still (g : Geometry G) (o : Opened G m.fst m.snd f)
    (size : (rim D (left D m)).card = 7) (low : Few D (left D m) m f) :
    Still D m f ∧ Locked G m.fst m.snd f := by
  obtain ⟨d,c,rfl⟩ := index (m := m) rfl size
  obtain ⟨p,b⟩ := integrate D sphere g o
  obtain ⟨l,a⟩ := Few.conditions sphere g c low o b
  refine ⟨fun n h w => ?_,l⟩
  obtain ⟨_,e,t⟩ := Chords.still sphere g c o b l a w
  obtain ⟨ne,rfl⟩ := Prod.mk.inj e
  exact ⟨ne,t⟩

theorem Still.roam (a : Still D m f) (b : Still D m.symm f) {z : Station G}
    (w : Roam D (m, f) z) :
    (z.1 = m ∨ z.1 = m.symm) ∧ Walk G m.fst m.snd f z.2 := by
  induction w with
  | refl => exact ⟨.inl rfl,.refl⟩
  | tail _ step ih =>
    cases step with
    | reverse l k =>
      change (l = m ∨ l = m.symm) ∧ Walk G m.fst m.snd f k at ih
      rcases ih with ⟨rfl|rfl,t⟩
      · exact ⟨.inr rfl,t⟩
      exact ⟨.inl rfl,t⟩
    | @around l n k h s =>
      change (l = m ∨ l = m.symm) ∧ Walk G m.fst m.snd f k at ih
      rcases ih with ⟨rfl|rfl,t⟩
      · have x := a ((along t).trans s)
        exact ⟨.inl x.1,x.2⟩
      have x := b ((along (walk_swap t)).trans s)
      exact ⟨.inr x.1,walk_swap x.2⟩

theorem Still.exact (a : Still D m f) (b : Still D m.symm f) :
    Roam D (m,f) (n,h) ↔ (n = m ∨ n = m.symm) ∧ Walk G m.fst m.snd f h := by
  refine ⟨a.roam b,?_⟩
  rintro ⟨e,t⟩
  have v : Roam D (m,f) (m,h) := .single (.around (along t))
  rcases e with rfl|rfl
  · exact v
  exact v.tail (.reverse _ _)

include sphere in
theorem both (g : Geometry G) (o : Opened G m.fst m.snd f)
    (l : (rim D (left D m)).card = 7) (r : (rim D (outer D m)).card = 7)
    (a : Few D (left D m) m f) (b : Few D (outer D m) m.symm f) :
    Sealed D (m,f) ∧
    ∀ n : G.Dart, ∀ h, Roam D (m,f) (n,h) ↔ (n = m ∨ n = m.symm) ∧ Walk G m.fst m.snd f h := by
  obtain ⟨x,locked⟩ := Few.still sphere g o l a
  obtain ⟨y,_⟩ := Few.still sphere g (m := m.symm) (reverse_valid o) r b
  refine ⟨fun n h t => ?_,fun _ _ => x.exact y⟩
  obtain ⟨e,v⟩ := (x.exact y).mp t
  rcases e with rfl|rfl
  · exact locked _ v
  exact (locked _ v).swap

end Cycle


end
end FourColor.Augment.Local.Port.Dual
