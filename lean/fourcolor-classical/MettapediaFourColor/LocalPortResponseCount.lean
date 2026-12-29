import MettapediaFourColor.LocalPortResponseTest

/-!
# Exact response of the four free spokes

Every count uses the same class stable under switches outside the
hub and its three consecutive fives. Each term keeps the entire
extension to the path. Writing its labels in place gives a common
factor of 64, and the isolated hub gives a further factor of four.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Rows path free)
open Triangle.Frame (write writes)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p q : W → Ink} {P : (W → Ink) → Prop} [DecidableEq W]
variable (b : Rows R h J Y)

local notation "E" => outer G h J
local notation "F" => erase G (· = h)
local notation "z" => rim J Y
local notation "put" => (fun p => write p (J 2) (J 1) (J 0))

include b

variable [Fintype W]

theorem measure (st : Stable E P) (i : Fin 7) :
    (∑ p ∈ slice E P, fee (p ∘ z) i) = 64 * openings (slice F P) (spokes J) i := by
  unfold openings slice
  rw [Finset.sum_filter,Finset.sum_filter,← writes (J 2) (J 1) (J 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have step (a c d : Ink) :
      let q := put p a c d
      (if Vertex.Proper F q ∧ P q then uniqueAt (q ∘ spokes J) i else 0) =
      if Vertex.Proper E p ∧ P p then
        (if path (inner (p ∘ z) 0) a c d then uniqueAt (trial (p ∘ z) a c d) i else 0) else 0 := by
    intro q
    obtain ⟨ok,same,eq,x,y,w⟩ := once b p a c d
    change q (J 2) = a at x
    change q (J 1) = c at y
    change q (J 0) = d at w
    have admission : Vertex.Proper F q ↔
        Vertex.Proper E p ∧ path (inner (p ∘ z) 0) a c d := by
      rw [frame b q,ok,eq,x,y,w]
      rfl
    by_cases prop : Vertex.Proper E p
    · have hq : P q ↔ P p := st prop same
      have raw (j : Fin 8) : q (z j) = p (z j) := congrFun eq j
      have atRim : q ∘ spokes J = trial (p ∘ z) a c d := by
        funext j
        fin_cases j
        exacts [w,raw 4,raw 5,raw 6,raw 7,x,y]
      simp only [admission,prop,true_and,hq,atRim]
      split_ifs <;> simp_all only [and_true,true_and,and_false,
        not_false_eq_true]
    have bad : ¬Vertex.Proper F q := fun g => prop (admission.mp g).1
    simp [bad,prop]
  simp only [step]
  split_ifs with hp
  · exact fee_eq _ _
  simp

/-- Each pair of adjacent free spokes, from an end towards the middle,
responds to one and the same count at the middle five. -/
theorem ports (st : Stable E P) (r : RimAt R h (spokes J))
    (disk : PlanarCuts E z) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    count P G h (J 6) + 9 * count P G h (J 5) = 23 * count P G h (J 1) ∧
    count P G h (J 3) + 9 * count P G h (J 4) = 23 * count P G h (J 1) ∧
    count P G h (J 1) ≤ count P G h (J 6) + count P G h (J 3) := by
  have eq := equal_sum disk st.closed (avoid b st r no)
  have s : Stable F P := Triple.restrict st fun _ e => .inr e
  dsimp only at eq
  simp only [measure b st,r.opening_count s] at eq
  change 64 * (4 * count P G h (J 6)) + 9 * (64 * (4 * count P G h (J 5))) =
      23 * (64 * (4 * count P G h (J 1))) ∧
    64 * (4 * count P G h (J 3)) + 9 * (64 * (4 * count P G h (J 4))) =
      23 * (64 * (4 * count P G h (J 1))) ∧
    64 * (4 * count P G h (J 1)) ≤
      64 * (4 * count P G h (J 6)) + 64 * (4 * count P G h (J 3)) at eq
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
