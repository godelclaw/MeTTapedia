import MettapediaFourColor.LocalSides
import MettapediaFourColor.LocalHistory

/-!
# How many of the initial pairs can survive?

Suppose every compulsory edge is on the same side of the cut.
The other side is independent. Every full matching must spend one
edge per vertex on that side. Cubicity then fixes its overlap with
the initial matching exactly, even if signs change at every step.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q : V → F2}

def OneSide (G : SimpleGraph V) (p : V → F2) :=
  ∀ i j, (req G p).Adj i j → p i ≠ 0

def zeros (p : V → F2) := Finset.univ.filter (fun i => p i = 0)

theorem OneSide.out (o : OneSide G p) (e : Good G p) [DecidableRel G.Adj]
    (g : Geometry G) :
    6 * (zeros p).card + 2 * size (req G p) = 3 * Fintype.card V := by
  have b := balance g (base e) 0
  have c := count e
  have j := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => p i = 0)
  rw [Finset.card_univ] at j
  have k := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (Free (req G p))) (fun i => p i = 0)
  have f : (Finset.univ.filter (Free (req G p))).filter (fun i => p i = 0) = zeros p := by
    ext x
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right,fun a => ⟨fun y h => o x y h a,a⟩⟩
  rw [f] at b k
  unfold rank at c
  unfold zeros at *
  simp only [ne_eq] at b
  omega

private def bag (M : SimpleGraph V) := M.edgeFinset
private theorem has {x y : V} : s(x,y) ∈ bag M ↔ M.Adj x y := mem_edgeFinset

theorem OneSide.across (o : OneSide G p) (h : PairingChange G M) :
    size (M \ req G p) = ((zeros p).filter (fun i => ¬ Free M i)).card := by
  classical
  have pick (i : V) : ∃ t, ∀ j, M.Adj i j → j = t := by
    by_cases f : Free M i
    · exact ⟨i,fun j e => (f j e).elim⟩
    obtain ⟨j,a⟩ := not_forall_not.mp f
    exact ⟨j,fun _ e => h.unique e a⟩
  choose t pick using pick
  have send (x : V) (m : x ∈ (zeros p).filter (fun i => ¬ Free M i)) :
      M.Adj x (t x) ∧ p x = 0 := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    obtain ⟨y,d⟩ := not_forall_not.mp b
    exact ⟨pick x y d ▸ d,(Finset.mem_filter.mp a).2⟩
  change (bag (M \ req G p)).card = _
  symm
  apply Finset.card_bij (fun i _ => s(i,t i))
  · intro x r
    obtain ⟨a,b⟩ := send x r
    exact has.mpr ⟨a,fun e => o x (t x) e b⟩
  · intro x a y b k
    rcases Sym2.eq_iff.mp k with e|e
    · exact e.1
    have d := send y b
    have w := send x a
    exact (o x y ⟨h.sub (e.2.symm ▸ w.1),w.2.trans d.2.symm⟩ w.2).elim
  · have give (x y : V) (a : M.Adj x y) (b : p x = 0) :
        x ∈ (zeros p).filter (fun i => ¬ Free M i) ∧ s(x,t x) = s(x,y) := by
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,
        fun z => z y a⟩,by rw [← pick x y a]⟩
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := has.mp m
    have diff : p x ≠ p y := fun e => b ⟨h.sub a,e⟩
    have := (show ∀ x y : F2, x ≠ y → x = 0 ∨ y = 0 by decide +kernel) _ _ diff
    rcases this with z|z
    · exact ⟨x,(give x y a z).1,(give x y a z).2⟩
    · exact ⟨y,(give y x a.symm z).1,((give y x a.symm z).2).trans (Sym2.eq_swap ..)⟩

theorem OneSide.turnover (o : OneSide G p) (e : Good G p) [DecidableRel G.Adj]
    (g : Geometry G) (s : State G M q) (done : rank M = 0) :
    3 * size (req G p \ M) = 2 * size (req G p) := by
  have y : ∀ i, ¬Free M i := by
    intro i f
    have : 0 < rank M := Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
    exact (Nat.not_lt_of_ge done.le) this
  have r : PairingChange G M := ⟨s.sub,s.unique⟩
  have v := o.across r
  simp only [y,not_false_eq_true,Finset.filter_true] at v
  have := o.out e g
  have := delta (req G p) M
  have := count r
  omega

theorem OneSide.residual (o : OneSide G p) (e : Good G p) [DecidableRel G.Adj]
    (g : Geometry G) (s : State G M q) (keep : req G p ≤ M) :
    4 * size (req G p) ≤ 3 * rank M := by
  have m : State G M p :=
    ⟨s.sub,s.unique,fun i j a b h => b (keep ⟨a,h⟩)⟩
  have b := balance g m 0
  have h := o.out e g
  have j := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => p i = 0)
  rw [Finset.card_univ] at j
  have k := Finset.card_filter_le (Finset.univ.filter (Free M)) (fun i => p i = 0)
  simp only [ne_eq] at b
  unfold zeros at h
  unfold rank
  omega

end
end FourColor.Augment.Local
