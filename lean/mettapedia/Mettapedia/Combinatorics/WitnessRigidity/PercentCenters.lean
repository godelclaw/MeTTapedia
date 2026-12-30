import Mettapedia.Combinatorics.WitnessRigidity.PercentArms
import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerView

/-!
# A skipped center forced by two active neighbors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

/-- Exactly the second active neighbor makes a zero ineligible to
pay for a revealed, occupied edge. -/
def Crowded (G : I → I → Prop) (x : Bits I) (k : I) :=
  ∃ i j, i ≠ j ∧ G k i ∧ G k j ∧ x i = true ∧ x j = true

def hot (G : I → I → Prop) (side : I → Bool) (t : Bool) (x : Bits I) (S : Finset I) :=
  S.filter (fun k => Crowded G x k ∧ side k ≠ t)

/-- Counts for an ordered pair of blocks and one arm color. -/
structure ArmProfile (G : I → I → Prop) (d : B → Block I) (a c : B)
    (side : I → Bool) (t : Bool) (h r e f : ℕ) (x : Bits I) : Prop where
  pass : Pass d x
  stars : Stars G d a c side t x h
  active : hits d a c side t x = r
  live : idle G side t x (shared d a c x) = e
  centers : (hot G side t x (shared d a c x)).card ≤ f

variable {u v k : Fin h → I}

omit [Fintype I] in
theorem centers_on {D : I → I → Prop} {P : Bits I → Prop}
    (hc : Cell D d a c U z w) (h : Corners G d P) (hw : ∀ y, w y ≠ 0 → P y)
    (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hx : w x ≠ 0) (hu : U = outside d a c x) (hu' : U = outside d a c y)
    (ha : Pairs u v) (hk : Function.Injective k)
    (ht : ∀ j, Star G d a c side t x (u j) (v j) (k j))
    (hy : Partners (used d a c U z w) (recordOf (d a) U z) (recordOf (d c) U z) w x y) :
    count u v y ≤ (hot G side t y (shared d a c y)).card := by
  apply card_le_card_of_injOn k _ hk.injOn
  intro j hj
  obtain ⟨hl',hr'⟩ := (mem_filter.mp hj).2
  have g := ht j
  have hh' := g.after hn (hc.frozen _ hx) hu
  have ht' : SkippedStar (residual (tested G d a c x) U) (view I) (view I)
      (recordOf (d a) U z x) (recordOf (d c) U z x) (u j) (v j) (k j) :=
    ⟨⟨⟨g.first,.inr fun ha => hn (g.left.2 _ ha).symm,.inl (g.skip a)⟩,hh'.left.2⟩,
      ⟨⟨g.second,.inl fun ha => hn (g.right.2 _ ha),.inl (g.skip a)⟩,hh'.right.2⟩,
      hh'.unseenL,hh'.unseenR,hh'.first,hh'.second⟩
  have hh := ht'.double (h.sound hc hn hw hx)
    (around.cross (hc.slice.active x hx) hy.2) (hc.slice.follow _ hy.1) hl' hr'
  refine mem_filter.mpr ⟨?_,⟨u j,v j,ha.2.2 _ _,hl _ _ g.first,hl _ _ g.second,hl',hr'⟩,
    fun he => hs _ _ g.first (g.colorL.trans he.symm)⟩
  rw [← read_overlap (hc.frozen _ hy.1) hu']
  exact mem_inter.mpr ⟨hh.1.1,hh.2.1⟩

omit [Fintype I] in
theorem centers (hc : Cell G d a c U z w)
    (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hx : w x ≠ 0) (hu : U = outside d a c x) (hu' : U = outside d a c y)
    (ha : Pairs u v) (hk : Function.Injective k)
    (ht : ∀ j, Star G d a c side t x (u j) (v j) (k j))
    (hy : Partners (used d a c U z w) (recordOf (d a) U z) (recordOf (d c) U z) w x y) :
    count u v y ≤ (hot G side t y (shared d a c y)).card :=
  centers_on hc (corners hc.valid (fun _ => True)) (by simp) hs hl hn hx hu hu' ha hk ht hy

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
