import MettapediaFourColor.LocalPortMixedFanFit

/-!
# Reading disjoint paths in the disk of a single petal
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G E : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}

/-- A witness separating two paths of complementary colours. We need
only equal bits along the paths. The temporary field in a vacant region
is not required to be proper. -/
def Constant (E : SimpleGraph W) (p : W → Ink) (d : Ink) (b : W → F2) :=
  ∀ ⦃i j⦄, E.Adj i j → bit d (p i) = bit d (p j) → b i = b j

variable {i j k v w : W} {b : W → F2} {d : Ink} {P : Palette}

theorem Constant.follow (c : Constant E p d b)
    (link : (Vertex.chains E p d).Reachable i j) : b i = b j := by
  rw [reachable_iff_reflTransGen] at link
  induction link with
  | refl => rfl
  | tail _ e ih =>
    exact ih.trans (c e.1 ((show ∀ x y a : Ink, x+y = a → bit a x = bit a y
        by decide +kernel) _ _ _ e.2))

theorem barrier (disk : Divides E ![i, j, k, v, w])
    (turn : bit d (p i) ≠ bit d (p j)) :
    ∃ b, Constant E p d b ∧ (b i = b k → b j ≠ b v ∧ b j ≠ b w) := by
  have t : Turn (p ∘ (![i, j, k, v, w] : Fin 5 → W)) d 0 := by
    simpa [Turn] using turn
  obtain ⟨z,ne,_,b,f,pick⟩ := disk p d 0 t
  refine ⟨b,f,fun hit => ?_⟩
  have choose (x y : Fin 5)
      (e : b ((![i, j, k, v, w] : Fin 5 → W) x) = b ((![i, j, k, v, w] : Fin 5 → W) y)) :
      between 0 z x ↔ between 0 z y := by rw [← pick,← pick,e]
  have isolate := (show ∀ z : Fin 5, z ≠ 0 → (between 0 z 0 ↔ between 0 z 2) →
      ¬ (between 0 z 1 ↔ between 0 z 3) ∧ ¬ (between 0 z 1 ↔ between 0 z 4)
      by decide +kernel) z ne (choose 0 2 hit)
  exact ⟨fun e => isolate.1 (choose 1 3 e),fun e => isolate.2 (choose 1 4 e)⟩

theorem different {u x y : Ink} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y) :
    bit (u+x) u ≠ bit (u+x) y :=
  (show ∀ u x y : Ink, u ≠ x → u ≠ y → x ≠ y → bit (u+x) u ≠ bit (u+x) y
    by decide +kernel) _ _ _ ux uy xy

theorem together {u x : Ink} : bit (u+x) u = bit (u+x) x :=
  (show ∀ u x : Ink, bit (u+x) u = bit (u+x) x by decide +kernel) _ _

theorem Palette.first_axis (P : Palette) : P.l + P.x = P.a + P.y :=
  (show ∀ l a x y : Ink, l ≠ a → l ≠ x → l ≠ y → a ≠ x → a ≠ y → x ≠ y →
    l+x = a+y by decide +kernel) _ _ _ _ P.la P.lx P.ly P.ax P.ay P.xy

theorem Palette.next_axis (P : Palette) : P.a + P.x = P.l + P.y :=
  (show ∀ l a x y : Ink, l ≠ a → l ≠ x → l ≠ y → a ≠ x → a ≠ y → x ≠ y →
    a+x = l+y by decide +kernel) _ _ _ _ P.la P.lx P.ly P.ax P.ay P.xy

/-- Left and right terminals, the middle vertex, and the two
observations surrounding each pair. The boundary is allowed to repeat. -/
structure Cap (G : SimpleGraph W) (h l a : W) (t : Tile W)
    (s : List (Tile W)) (r m : W) : Prop where
  layout : Layout G h l a (t::s) r m
  left : G.Adj h l
  right : G.Adj h r
  mid : G.Adj h m
  middle : G.Adj l m
  start : G.Adj l a
  first : Divides (erase G (· = t.u)) ![l,a,t.x,t.v,h]
  even : ∀ i ∈ t::s, G.Adj h i.v ∧ G.Adj i.v i.h
  sides : ∀ i ∈ t::s, G.Adj i.x i.h
  touch : ∀ i ∈ t::s, G.Adj i.v i.x

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

theorem contact {i : W} (mi : ¬ I i) :
    i ≠ t.u :=
  fun e => mi (e.symm ▸ show I t.u from .inr (.head _))

theorem Cap.edge (c : Cap G h l a t s r m) (i) (mi : i ∈ t::s) :
    (J).Adj i.x i.h := ⟨(c.layout.rim i mi).1,(c.layout.rim i mi).2,c.sides i mi⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
