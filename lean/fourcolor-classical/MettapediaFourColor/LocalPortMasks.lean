import MettapediaFourColor.LocalPortWeave

/-!
# Which sets of boundary positions can be switched?

For a fixed difference mark the transitions of a proposed switch
mask. Each must be a turn of the colour word. Both members of a
matched pair must be marked together. These two conditions suffice
on every ring, by cancelling one marked pair at a time.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts
variable {b : W → F2} {t u : Fin k → F2}

def Flat (H : SimpleGraph W) (p : W → Ink) (a : Ink) (b : W → F2) :=
  ∀ ⦃x y⦄, H.Adj x y → bit a (p x) = bit a (p y) → b x = b y

def changes (t : Fin k → F2) (i : Fin k) := t i ≠ t (i+1)

structure Allows (H : SimpleGraph W) (p : W → Ink) (a : Ink) (z : Fin k → W)
    (t : Fin k → F2) : Prop where
  active : ∀ i, changes t i → Turn (p ∘ z) a i
  both : ∀ i j, Pair H p a z i j → (changes t i ↔ changes t j)

theorem changes_add (t u : Fin k → F2) (i : Fin k) :
    changes (t + u) i ↔ ¬ (changes t i ↔ changes u i) :=
  (show ∀ x y v w : F2, x+v ≠ y+w ↔ ¬(x ≠ y ↔ v ≠ w)
    by decide +kernel) _ _ _ _

theorem Allows.add (e : Allows H p a z t) (f : Allows H p a z u) :
    Allows H p a z (t + u) where
  active i h := by
    apply Classical.byContradiction
    intro no
    exact (changes_add _ _ _).mp h (iff_of_false (mt (e.active i) no) (mt (f.active i) no))
  both i j same := by rw [changes_add,changes_add,e.both i j same,f.both i j same]

theorem constant (n : ∀ i, ¬changes t i) (j : Fin k) : t 0 = t j := by
  induction j using WellFounded.induction (measure (fun i : Fin k => i.val)).wf with
  | _ j ih =>
    by_cases start : j.val = 0
    · rw [show j = 0 from Fin.ext start]
    let i : Fin k := ⟨j.val-1,by omega⟩
    have step : i+1 = j := by
      apply Fin.ext
      have v : i.val + 1 < k := by simp only [i]; omega
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt v]
      simp only [i]
      omega
    exact (ih i (show i.val < j.val by simp only [i]; omega)).trans
      ((not_not.mp (n i) : t i = t (i+1)).trans (congrArg t step))

variable (disk : PlanarCuts H z)
include disk

theorem restrict (flat : Flat H p a b) : Allows H p a z (b ∘ z) where
  active i change eq := change (flat (disk.rim i) eq)
  both i j same := by
    obtain ⟨f,g⟩ := disk.reflect same.1 same.2 b flat
    simp only [changes, Function.comp_apply, f, g]
    exact ne_comm

def marks (t : Fin k → F2) := Finset.univ.filter (changes t)

theorem peel (yes : Allows H p a z t) (c : changes t i) :
    ∃ j s, Pair H p a z i j ∧ Flat H p a s ∧ (∀ r, s (z r) ≠ 0 ↔ between i j r) ∧
      (marks (t + s ∘ z)).card < (marks t).card := by
  obtain ⟨j,pair,_⟩ := disk.paired (yes.active i c)
  have cj := (yes.both _ _ pair).mp c
  obtain ⟨ne,s,flat,pos⟩ := pair
  have sep : Flat H p a s := flat
  have jumps := shore_jumps ne (t := s ∘ z) pos
  have less : marks (t + s ∘ z) ⊂ marks t := by
    have subset (l) (h : changes (t + s ∘ z) l) : changes t l := by
      by_contra no
      have skip : ¬changes (s ∘ z) l := by
        rw [changes,jumps]
        rintro (rfl|rfl) <;> contradiction
      exact (changes_add _ _ _).mp h (iff_of_false no skip)
    refine ⟨fun x h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,subset x (Finset.mem_filter.mp h).2⟩,?_⟩
    intro back
    have h := (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨Finset.mem_univ i,c⟩))).2
    exact (changes_add _ _ _).mp h (iff_of_true c ((jumps i).mpr (.inl rfl)))
  exact ⟨j,s,⟨ne,s,flat,pos⟩,sep,pos,Finset.card_lt_card less⟩

theorem lift (yes : Allows H p a z t) : ∃ f, Flat H p a f ∧ f ∘ z = t := by
  induction t using WellFounded.induction (measure (fun u : Fin k → F2 => (marks u).card)).wf with
  | _ t ih =>
    by_cases ready : ∀ i, ¬changes t i
    · exact ⟨fun _ => t 0,fun _ _ _ _ => rfl,funext (constant ready)⟩
    push Not at ready
    obtain ⟨i,c⟩ := ready
    obtain ⟨_,s,_,sep,_,less⟩ := disk.peel yes c
    obtain ⟨f,a,e⟩ := ih _ less (yes.add (disk.restrict sep))
    refine ⟨f+s,fun x y edge h => ?_,?_⟩
    · rw [Pi.add_apply,Pi.add_apply,a edge h,sep edge h]
    funext l
    change (f ∘ z) l + (s ∘ z) l = t l
    rw [e,Pi.add_apply]
    exact (show ∀ x y : F2, x+y+y = x by decide +kernel) _ _

theorem allows_iff : Allows H p a z t ↔ ∃ f, Flat H p a f ∧ f ∘ z = t :=
  ⟨disk.lift,fun ⟨_,h,e⟩ => e ▸ disk.restrict h⟩

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
