import Mettapedia.Combinatorics.WitnessRigidity.InterleavingSerial

/-!
# Two independent adversaries survive arbitrary interleaving
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
def Crosses (a : Profile X) (b : Profile Y) (R : X → Y → Prop) :=
  ∀ p q, a.dual p → b.dual q → ∃ x y, p x ∧ q y ∧ R x y

theorem Joint.cross (hs : Joint R g h) : Crosses g.summary h.summary R := by
  intro p q hp hq
  induction hs with
  | @endAt x y h =>
    exact ⟨x,y,Classical.byContradiction hp,Classical.byContradiction hq,h⟩
  | left i _ ih => exact ih (fun hn => hp ⟨i,hn⟩) hq
  | right i _ ih => exact ih hp (fun hn => hq ⟨i,hn⟩)
  | @seeLeft I a f h _ ih =>
    have hh : ∃ i, (f i).summary.dual p := by
      by_contra hn
      exact hp (fun i => Classical.byContradiction (fun hi => hn ⟨i,hi⟩))
    obtain ⟨i,hi⟩ := hh
    exact ih i hi hq
  | @seeRight I a f g _ ih =>
    have hh : ∃ i, (f i).summary.dual q := by
      by_contra hn
      exact hq (fun i => Classical.byContradiction (fun hi => hn ⟨i,hi⟩))
    obtain ⟨i,hi⟩ := hh
    exact ih i hp hi

theorem Crosses.swap (hc : Crosses a b R) : Crosses b a (fun y x => R x y) := by
  intro q p hq hp
  obtain ⟨x,y,hx,hy,h⟩ := hc p q hp hq
  exact ⟨y,x,hy,hx,h⟩

theorem Crosses.image (hc : Crosses a b R) (hp : a.dual p) :
    b (fun y => ∃ x, p x ∧ R x y) := by
  apply Profile.transversal.mpr
  intro q hq
  obtain ⟨x,y,hx,hy,h⟩ := hc p q hp hq
  exact ⟨y,hy,x,hx,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
