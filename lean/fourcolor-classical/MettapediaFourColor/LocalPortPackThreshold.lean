import MettapediaFourColor.LocalPortPackDirect

/-!
# How many neighbours suffice for an inward move?

A five needs one, a six two, a seven four. On a seven the full
three-site rule also lets us use some triples without a fourth site.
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

def spokesIn (G : SimpleGraph W) (s : Finset W) (x : W) :=
  s.filter (G.Adj x)

@[simp] theorem mem_spokesIn : y ∈ spokesIn G s x ↔ y ∈ s ∧ G.Adj x y :=
  Finset.mem_filter

variable [DecidableEq W] [G.LocallyFinite] [Finite W]

open Packs

private theorem fourth {i j k : Fin 7} (a : i ≠ 0) (b : j ≠ 0) (c : k ≠ 0)
    (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) :
    Heptagon.Spread i j ∨ Heptagon.Spread i k ∨ Heptagon.Spread j k :=
  (show ∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
     Heptagon.Spread i j ∨ Heptagon.Spread i k ∨ Heptagon.Spread j k by
     decide +kernel) i j k a b c e f g

theorem Directs.four (d : Triple.Atlas R) (cut : SevenCuts R) (sub : t ⊆ s)
    (deg : G.degree x = 7) (n : 3 < (spokesIn G t x).card) : Directs G s t x := by
  obtain ⟨y,hy,z,hz,v,hv,w,hw,yz,yv,yw,zv,zw,vw⟩ := Finset.three_lt_card.mp n
  simp only [mem_spokesIn] at hy hz hv hw
  obtain ⟨r,rim,ee⟩ := RimAt.around d.geo deg hy.2
  obtain ⟨i,rfl⟩ := rim.covers hz.2
  obtain ⟨j,rfl⟩ := rim.covers hv.2
  obtain ⟨k,rfl⟩ := rim.covers hw.2
  subst y
  have pair {l m} (ml : r l ∈ t) (mm : r m ∈ t) (spread : Heptagon.Spread l m) :
      Directs G s t x := by
    refine Directs.seven d cut rim spread ?_
    intro u h
    have a : r u ∈ t := by
      rcases h with rfl|rfl|rfl
      exacts [hy.1,ml,mm]
    exact ⟨sub a,.here a⟩
  rcases fourth (mt (congrArg r) yz.symm) (mt (congrArg r) yv.symm)
    (mt (congrArg r) yw.symm) (mt (congrArg r) zv) (mt (congrArg r) zw)
    (mt (congrArg r) vw) with a|a|a
  · exact pair hz.1 hv.1 a
  · exact pair hz.1 hw.1 a
  exact pair hv.1 hw.1 a

def need (n : ℕ) := if n = 5 then 1 else if n = 6 then 2 else 4

theorem Directs.inward (d : Triple.Atlas R) (cut : SevenCuts R) (sub : t ⊆ s)
    (deg : G.degree x ≤ 7) (n : need (G.degree x) ≤ (spokesIn G t x).card) :
    Directs G s t x := by
  have low := d.geo.minimum_degree x
  rcases (by omega : G.degree x = 5 ∨ G.degree x = 6 ∨ G.degree x = 7) with h|h|h
  · rw [h] at n
    obtain ⟨y,m⟩ := Finset.card_pos.mp (show 0 < (spokesIn G t x).card from n)
    obtain ⟨u,v⟩ := mem_spokesIn.mp m
    exact Pull.direct (.five h v (sub u) (.root u)) d
  · rw [h] at n
    obtain ⟨y,m,z,k,l⟩ := Finset.one_lt_card.mp (show 1 < (spokesIn G t x).card from n)
    obtain ⟨u,v⟩ := mem_spokesIn.mp m
    obtain ⟨i,j⟩ := mem_spokesIn.mp k
    exact Pull.direct (.six h v j l (sub u) (sub i) (.root u) (.root i)) d
  rw [h] at n
  exact .four d cut sub h n

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
