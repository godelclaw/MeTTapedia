import MettapediaFourColor.LocalPortRibbonBand

/-!
# One turn repairs a wheel with one unmatched five

Try the initial lists and then the lists with 2 and 3 exchanged
on the arc containing zero. If both attempts fail, the forced path
reads alternately 2 and 3 on the far side. Exchanging 0 and 1 on
that arc instead lets us start with 1. The adjusted path avoids the
changed slots and still ends in 2, unless the forbidden colours
have a single break on an odd path.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n k : ℕ} [NeZero k]
open Fin.NatCast
open EvenWheelBoundaryReading (Index)

variable {L : Layout n k} {T : Set (Fin k)} {r : ℕ → Fin k} {w : Word k}

theorem direct (b : Arch L T r) (p : Named w) (e : Layout.Takes T w 0)
    (h : Joins (n + 3) (w ∘ r) (ink 3) (ink 2)) : L.Ready w := by
  obtain ⟨x,path,start,last⟩ := h
  refine install b path (u := ink 2) ?_ last (by decide +kernel) ?_ ?_ ?_
  · rw [start]; decide +kernel
  · rw [p.zero,p.one]; decide +kernel
  · rw [start,p.one,p.two,p.three]; decide +kernel
  intro i hi l adj
  rcases b.slots i hi l adj with eq|hit
  · rw [eq]; exact path.clear i hi
  rw [(e _).mpr hit]
  exact path.live _ hi

theorem flip_entry (e : Layout.Takes T w 0) (j : Fin k) :
    Layout.Takes T (act swap j w) 0 := by
  intro i
  rw [← e i,act]
  split
  · rfl
  exact (show ∀ x : Ink, swap x = 0 ↔ x = 0 by decide +kernel) _

theorem change_regular (b : Arch L T r) (regular : ¬ SingleBreak (n + 3) (w ∘ r))
    (p : Named w) (e : Layout.Takes T w 0)
    (j : Fin k) (lt : 1 < j)
    (stop₁ : ¬ L.Ready w) (stop₂ : ¬ L.Ready (act swap j w)) : L.Ready (act low j w) := by
  obtain ⟨x,f,first,last⟩ := forced (n := n + 3) (a := w ∘ r) (u := ink 3) (v := ink 2)
    (by decide +kernel) (by decide +kernel)
    (fun i hi => mt (e _).mp (b.open_slot i hi)) (mt (direct b p e) stop₁)
  have e' := flip_entry e j
  obtain ⟨y,g,_,last'⟩ := forced (n := n + 3) (a := act swap j w ∘ r) (u := ink 3) (v := ink 2)
    (by decide +kernel) (by decide +kernel)
    (fun i hi => mt (e' _).mp (b.open_slot i hi)) (mt (direct b (fresh p lt) e') stop₂)
  have same (i) (hi : i ≤ n + 3) (beyond : ∀ t, i ≤ t → t < n + 3 → j < r t) :
      adjust x i = x i ∧ x i ≠ ink 1 := by
    refine splice f g first last last' regular i hi ?_
    intro l h bound
    have le := beyond l h bound
    have out : ¬ between 1 j (r l) := by unfold between; omega
    exact ite_eq_right out
  have beginAt : adjust x 0 = ink 1 := by
    have no : ¬ ∃ m ≤ 0, x m = ink 2 := by simp [first,show ink 3 ≠ ink 2 by decide +kernel]
    rw [adjust,ite_eq_right no,first]
    decide +kernel
  have third : (3 : Fin k) ≤ j := by
    by_contra! h
    have eq := (same 0 (Nat.zero_le _) (fun l _ hl => h.trans (b.later l hl))).1
    exact (by decide +kernel : ink 1 ≠ ink 3) (beginAt.symm.trans (eq.trans first))
  have endpoint : adjust x (n + 3) = ink 2 :=
    (same _ le_rfl (fun _ _ _ => by omega)).1.trans last
  have short : act low j w 0 = ink 1 ∧ act low j w 1 = 0 := by
    have out : ¬ between 1 j 1 := by unfold between; omega
    simp only [act,ite_eq_right out,p.zero,p.one]
    simp only [between,Fin.not_lt_zero, false_and, or_self, ite_false]
    decide +kernel
  have from3 : between 1 j 3 := by
    have len := p.length
    have one : (1 : Fin k).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have three : (3 : Fin k).val = 3 := by
      change 3 % k = 3
      exact Nat.mod_eq_of_lt (by omega)
    exact .inl ⟨by omega,third⟩
  have two : act low j w 2 = ink 2 := (ite_eq_left (inside p lt)).trans p.two
  have three : act low j w 3 = 0 := (ite_eq_left from3).trans p.three
  have path := adjusted f
  refine install b path (u := ink 3) ?_ ?_ (by decide +kernel) ?_ ?_ ?_
  · rw [beginAt]; decide +kernel
  · rw [endpoint]; decide +kernel
  · rw [short.1,short.2]; decide +kernel
  · rw [beginAt,short.2,two,three]; decide +kernel
  intro i hi l adj
  have original : adjust x (i + 1) ≠ w l := by
    rcases b.slots i hi l adj with eq|hit
    · rw [eq]; exact path.clear i hi
    rw [(e _).mpr hit]
    exact path.live _ hi
  unfold act
  split
  · exact original
  next outside =>
    obtain ⟨eq,ne⟩ := same (i + 1) hi (fun t h ht => by
      obtain ⟨lo,le⟩ := b.order i hi l adj t h ht
      unfold between at outside
      omega)
    exact (show ∀ s t : Ink, s ≠ 0 → s ≠ ink 1 → s ≠ t → s ≠ low t by decide +kernel)
      _ _ (path.live _ hi) (eq.symm ▸ ne) original

theorem solve_regular (b : Arch L T r) (p : Named w) (e : Layout.Takes T w 0)
    (regular : ¬ SingleBreak (n + 3) (w ∘ r)) : Reaches L.Ready w := by
  apply lift p
  intro j lt
  exact or_iff_not_imp_left.mpr fun h =>
    or_iff_not_imp_left.mpr fun h' => change_regular b regular p e j lt h h'

theorem change_end (b : Band L T r) (p : Named w) (e : Layout.Takes T w 0)
    (j : Fin k) (lt : 1 < j)
    (stop₁ : ¬ L.Ready w) (stop₂ : ¬ L.Ready (act swap j w)) : L.Ready (act low j w) :=
  change_regular b.toArch (fun h => by have := b.even; have := h.1; omega) p e j lt stop₁ stop₂

theorem solve (b : Band L T r) (p : Named w) (e : Layout.Takes T w 0) : Reaches L.Ready w :=
  solve_regular b.toArch p e (fun h => by have := b.even; have := h.1; omega)

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
