import MettapediaFourColor.LocalPortOrbitAverage

/-!
# Separating a pairing at one actual return

At a turn the return has the opposite orientation. All other
connections are nested or disjoint. The two shorter lists of turns
can be handled independently, using prices on the original words.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {k : ℕ} [NeZero k] {b : Measure k} {a : Ink}
  {m : Fin k → Fin k} {t : Fin k → F2} {X : Set (Word k)} {cost : Word k → ℤ}

def pieces (i j : Fin k) (s : List (Fin k)) (side : Bool) :=
  s.filter fun u => decide (i ≠ u ∧ j ≠ u) && (decide (between i j u) == side)

/-- The depth is an optional truncation. At zero stop requesting arcs.
This loses tests but never imposes a false return. -/
def lists (b : Fin k → F2) : ℕ → List (Fin k) → List (Arcs k)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | n+1, i :: s => do
    let j ← s.filter fun j => decide (b i ≠ b j)
    let left ← lists b n (pieces i j s true)
    let right ← lists b n (pieces i j s false)
    pure ((i,j) :: (left ++ right))

def turns (b : Fin k → F2) :=
  (List.finRange k).filter fun i => decide (b i ≠ b (i+1))

variable {w : Word k}

theorem split_closed (diag : Diagram w a m) {i : Fin k} {s : List (Fin k)}
    (closed : ∀ l ∈ i :: s, Turn w a l ∧ m l ∈ i :: s)
    (side : Bool) :
    ∀ l ∈ pieces i (m i) s side, Turn w a l ∧ m l ∈ pieces i (m i) s side := by
  intro l hl
  simp only [pieces, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hl ⊢
  obtain ⟨hl,⟨il,jl⟩,same⟩ := hl
  obtain ⟨turn,paired⟩ := closed l (List.mem_cons_of_mem _ hl)
  have active := (diag.moved i).mpr (closed _ List.mem_cons_self).1
  have nest := diag.nested i l active ((diag.moved l).mpr turn) il jl
  have jump : i ≠ m l := fun e => jl (by rw [e,diag.inv])
  exact ⟨turn,(List.mem_cons.mp paired).resolve_left jump.symm,
    ⟨jump,fun e => il (diag.inv.injective e)⟩,by simpa only [nest] using same⟩

theorem listed (diag : Diagram w a m) (depth : ℕ) (s : List (Fin k))
    (closed : ∀ l ∈ s, Turn w a l ∧ m l ∈ s) :
    ∃ ps ∈ lists (bit a ∘ w) depth s, supplied m ps := by
  induction depth generalizing s with
  | zero => exact ⟨[],by simp [lists],by simp [supplied]⟩
  | succ n ih =>
    cases s with
    | nil => exact ⟨[],by simp [lists],by simp [supplied]⟩
    | cons i s =>
      obtain ⟨act,h⟩ := closed i List.mem_cons_self
      have ne := (diag.moved i).mpr act
      have back := (List.mem_cons.mp h).resolve_left ne
      obtain ⟨x,hx,cx⟩ := ih _ (split_closed diag closed true)
      obtain ⟨y,hy,cy⟩ := ih _ (split_closed diag closed false)
      refine ⟨(i,m i) :: (x ++ y),?_,?_⟩
      · simp only [lists,List.bind_eq_flatMap,List.mem_flatMap,List.mem_filter,
          decide_eq_true_eq]
        exact ⟨m i,⟨back,diag.reversed i ne⟩,x,hx,y,hy,by simp⟩
      · intro ij hin
        rcases List.mem_cons.mp hin with rfl|u
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [arcBit, between], diag.arc act⟩
        · exact (List.mem_append.mp u).elim (cx _) (cy _)

theorem at_turns (diag : Diagram w a m) (depth : ℕ) :
    ∃ ps ∈ lists (bit a ∘ w) depth (turns (bit a ∘ w)), supplied m ps := by
  apply listed diag
  intro i hi
  simp only [turns, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi ⊢
  refine ⟨hi,(diag.moved (m i)).mp ?_⟩
  rw [diag.inv]
  exact ((diag.moved i).mpr hi).symm

/-- Verify a bound by starting only at negative prices. A list of
requests depends on the layers and the pairing. Consequently it can
be reused at all the words reached by these requests. -/
def from_negative (depth : ℕ) (f : Ink → Word k → ℤ)
    (budget : ∀ w ∈ X, ∑ a ∈ splits, f a w ≤ cost w)
    (check : ∀ w ∈ X, ∀ a ≠ 0, f a w < 0 →
      ∀ ps ∈ lists (bit a ∘ w) depth (turns (bit a ∘ w)), 0 ≤ roll (f a) a ps w) :
    OrbitPrice X cost where
  price := f
  budget := budget
  orbit := by
    intro w _ a nz m h
    obtain ⟨ps,mem,ok⟩ := at_turns h.1 depth
    refine by_negative _ _ _ ps ok ?_
    intro t ht neg
    have same : bit a ∘ paint w a t = bit a ∘ w := funext fun _ => paint_bit _
    apply check _ (h.2 t ht) _ nz neg
    rwa [same]

end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
