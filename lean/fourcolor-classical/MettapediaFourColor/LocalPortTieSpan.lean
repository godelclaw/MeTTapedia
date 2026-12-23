import MettapediaFourColor.LocalPortThread
import MettapediaFourColor.LocalPortCrown

/-!
# Colouring a row between two seams

The index of a seam is also the number of petals to its left.
A span records the previous colour and the last colour used. A
join forbids one terminal colour. Both keep the actual path.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Tie
local notation "A" => ink 1
local notation "B" => ink 2
local notation "C" => ink 3
variable {n i j : ℕ} {u v h : Ink} {w : ℕ → Ink}

def Span (w : ℕ → Ink) (h : Ink) (i j : ℕ) (u v : Ink) :=
  ∃ f : ℕ → Ink, f i = u ∧ f j = v ∧ ∀ l, i ≤ l → l < j →
    f l ≠ f (l + 1) ∧ f (l + 1) ≠ h ∧ f (l + 1) ≠ w l ∧ f (l + 1) ≠ w (l + 1)

def Joins (w : ℕ → Ink) (h : Ink) (i j : ℕ) (u v : Ink) :=
  ∃ a, Span w h i j u a ∧ a ≠ v

theorem point : Span w h i i u u :=
  ⟨fun _ => u,rfl,rfl,fun _ l r => by omega⟩

theorem Span.thenSpan {k : ℕ} {a : Ink} (p : Span w h i j u v) (q : Span w h j k v a)
    (le : i ≤ j) (ge : j ≤ k) : Span w h i k u a := by
  obtain ⟨f,fi,fj,hf⟩ := p
  obtain ⟨g,gj,gk,hg⟩ := q
  let r := fun t => if t ≤ j then f t else g t
  have left (t) (l : t ≤ j) : r t = f t := ite_eq_left l
  have right (t) (l : j ≤ t) : r t = g t := by
    rcases l.eq_or_lt with rfl|lt
    · exact (left _ le_rfl).trans (fj.trans gj.symm)
    exact ite_eq_right (not_le.mpr lt)
  refine ⟨r,(left _ le).trans fi,(right _ ge).trans gk,fun t l m => ?_⟩
  rcases lt_or_ge t j with b|b
  · rw [left t b.le,left (t + 1) b]
    exact hf _ l b
  rw [right t b,right (t + 1) (by omega)]
  exact hg _ b m

theorem Span.next {a : Ink} (p : Span w h i j u v) (le : i ≤ j)
    (e : v ≠ a) (l : a ≠ h) (s : a ≠ w j) (t : a ≠ w (j + 1)) :
    Span w h i (j + 1) u a := by
  refine p.thenSpan ⟨fun r => if r = j then v else a,by simp, by simp, ?_⟩ le (by omega)
  intro k lo hi
  obtain rfl : j = k := by omega
  simpa using And.intro e (And.intro l (And.intro s t))

theorem stripe (even : n % 2 = 0) (bits : ∀ l ≤ n, l % 2 = 0 → w (i + l) = 0)
    (diff : u ≠ v) : Joins w 0 i (i + n) u v := by
  obtain ⟨f,start,last,g⟩ := Thread.path n (fun l => w (i + l)) 0 v u v bits diff
    (fun _ => rfl) (fun o => by omega)
  refine ⟨f n,⟨fun t => f (t-i),by simpa,by simp,?_⟩,last⟩
  intro t lo hi
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lo
  simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using g l (by omega)

theorem stripeFrom (even : n % 2 = 0) (bits : ∀ l ≤ n, l % 2 = 0 → w l = 0)
    (diff : u ≠ v) : Joins w 0 0 n u v := by
  simpa using stripe (i := 0) (w := w) even (by simpa) diff

theorem loosen (even : n % 2 = 0) (bits : ∀ l ≤ n, l % 2 = 0 → w l = 0)
    (atOne : ∃ t ≤ n, w t = A) : Joins w 0 0 n A A := by
  obtain ⟨t,lt,x⟩ := atOne
  have odd : t%2 ≠ 0 := by
    intro e
    exact (by decide +kernel : A ≠ 0) (x.symm.trans (bits t lt e))
  obtain ⟨j,rfl⟩ : ∃ j, t = j + 1 := ⟨t-1,by omega⟩
  obtain ⟨a,p,d⟩ := stripeFrom (n := j) (w := w) (by omega)
    (fun l h => bits l (by omega)) (by decide +kernel : A ≠ B)
  have f := bits j (by omega) (by omega)
  have g := bits (j + 2) (by omega) (by omega)
  have first := p.next (by omega) d (by decide +kernel) (by rw [f]; decide +kernel)
    (by rw [x]; decide +kernel)
  have second := first.next (a := C) (by omega) (by decide +kernel) (by decide +kernel)
    (by rw [x]; decide +kernel) (by rw [g]; decide +kernel)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j + 2 ≤ n by omega)
  obtain ⟨b,last,ne⟩ := stripe (i := j + 2) (n := m) (w := w) (by omega)
    (fun l le r => bits _ (by omega) (by omega)) (by decide +kernel : C ≠ A)
  rw [← hm] at last
  exact ⟨b,second.thenSpan last (by omega) (by omega),ne⟩

end Tie
end
end FourColor.Augment.Local.Port.Wheel.Fan
