import MettapediaFourColor.LocalPortTernaryRepair
import MettapediaFourColor.LocalPortPlateRestore

/-!
# Colouring an arbitrary chart by successive choices

Each step picks one interior colour. It has to differ from the colours
already present on its earlier neighbours and its contacts on the rim.
All later steps see the same choice. A successful calculation gives a
single colouring of the chart, including every contact at every cell.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

structure Pick (r : ℕ) where
  cell : ℕ
  prior : List ℕ
  sites : List (Fin r)

namespace Pick
variable {r k : ℕ}

def Holds (l : List (Pick r)) (w : Word r) (p : ℕ → Ink) :=
  ∀ a ∈ l, (∀ i ∈ a.prior, p a.cell ≠ p i) ∧ (∀ j ∈ a.sites, p a.cell ≠ w j)

def Fills (l : List (Pick r)) (w : Word r) := ∃ p, Holds l w p

/-- No later choice overwrites the current cell or a neighbour read here. -/
def fresh : List (Pick r) → Bool
  | [] => true
  | a :: l => decide (a.cell ∉ a.prior) &&
    l.all (fun b => decide (b.cell ≠ a.cell ∧ b.cell ∉ a.prior)) && fresh l

variable [NeZero k]

def mask : List (Pick (k + 1)) → (ℕ → Ink) → ℕ
  | [], _ => Ternary.full k
  | a :: l, p =>
    someOf (palette.filter fun c => a.prior.all fun i => decide (c ≠ p i)) fun c =>
      Ternary.away k (someOf a.sites fun j => Ternary.mark j c) &&&
        mask l (fun i => if i = a.cell then c else p i)

theorem read_mask {w : Word (k + 1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (l : List (Pick (k + 1))) (valid : fresh l) (p : ℕ → Ink) (h : Seen (mask l p) w) :
    ∃ q, Holds l w q ∧ ∀ i, (∀ a ∈ l, a.cell ≠ i) → q i = p i := by
  induction l generalizing p with
  | nil => exact ⟨p, by simp [Holds], fun _ _ => rfl⟩
  | cons a l ih =>
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
    obtain ⟨⟨own, untouched⟩, tail⟩ := valid
    simp only [mask, Ternary.seen_some, List.mem_filter, List.all_eq_true, decide_eq_true_eq,
      Ternary.seen_and, Ternary.seen_away, Ternary.seen_mark hw ok] at h
    obtain ⟨c, ⟨_, earlier⟩, outer, rest⟩ := h
    obtain ⟨q, done, keep⟩ := ih tail _ rest
    have qa : q a.cell = c :=
      (keep _ fun b hb => (untouched b hb).1).trans (ite_eq_left rfl)
    refine ⟨q, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · rw [qa]
        refine ⟨?_, fun j hj e => outer ⟨j, hj, e.symm⟩⟩
        intro i hi
        rw [keep _ fun b hb eq => (untouched b hb).2 (eq.symm ▸ hi),
          ite_eq_right (show i ≠ b.cell from fun e => own (e ▸ hi))]
        exact earlier i hi
      exact done b m
    intro i hi
    rw [keep _ fun b hb => hi b (List.mem_cons_of_mem _ hb)]
    exact ite_eq_right (hi a List.mem_cons_self).symm

theorem sound (l : List (Pick (k + 1))) (valid : fresh l) :
    Ternary.Sound (Fills l) (mask l (fun _ => 0)) := by
  intro w hw ok h
  obtain ⟨q, done, _⟩ := read_mask hw ok l valid _ h
  exact stop ⟨q, done⟩

theorem solve (l : List (Pick (k + 1))) (valid : fresh l) (passes : List ℕ)
    (test : Ternary.check k (sweep k (mask l (fun _ => 0)) passes) = 0) :
    ∀ w, Proper w → Reaches (Fills l) w :=
  Ternary.route (sweep_sound passes (sound l valid)) test

end Pick

variable (P : Plate) (l : List (Pick P.k))

def Covers : Prop :=
  ∀ c i, (∃ d, P.tip c i = P.base d ∧ ∃ a ∈ l,
    (a.cell = c.val ∧ d.val ∈ a.prior) ∨ (a.cell = d.val ∧ c.val ∈ a.prior)) ∨
    (∃ j, P.tip c i = P.rim j ∧ ∃ a ∈ l, a.cell = c.val ∧ j ∈ a.sites)

instance : Decidable (Covers P l) := by unfold Covers; infer_instance

theorem possible (cover : Covers P l) (w : Word P.k) (ok : Pick.Fills l w) : P.Possible w := by
  obtain ⟨p, good⟩ := ok
  let m := fun i : P.Label => Fin.addCases (motive := fun _ => Ink)
    (fun c : P.Cell => p c.val) w i
  have inside (c : P.Cell) : m (P.base c) = p c.val := by simp [m, base]
  have rim (j) : m (P.rim j) = w j := by simp [m, Plate.rim]
  refine ⟨m, rim, ?_⟩
  intro c i
  rw [inside]
  rcases cover c i with ⟨d, eq, a, ha, e⟩ | ⟨j, eq, a, ha, ac, jh⟩
  · rw [eq, inside]
    rcases e with ⟨ac, h⟩ | ⟨ad, h⟩
    · rw [← ac]
      exact (good a ha).1 _ h
    rw [← ad]
    exact ((good a ha).1 _ h).symm
  rw [eq, rim, ← ac]
  exact (good a ha).2 _ jh

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
