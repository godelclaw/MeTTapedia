import MettapediaFourColor.LocalSharedDeparture
import MettapediaFourColor.LocalConflictWalk

/-!
# An edgewise optimal schedule around a loop

On arrival at a new sign field keep every edge which is still
permitted and insert its compulsory edges. This is a gate in Hamming
distance. Its distance from the input plus its distance to any valid
arrival is exactly the direct distance from input to that arrival.

One lap from the empty matching finds a periodic starting matching.
The following lap minimizes the number of changes of *each edge*
among all closed schedules of the given fields, simultaneously.
Neither ranks nor the maximum cost of a single step are optimized.
-/

namespace FourColor.Augment.Local.Departure
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N K : SimpleGraph V} {q : V → F2}

def tick (M N : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if e ∈ M.edgeSet ↔ e ∈ N.edgeSet then 0 else 1

theorem tick_card [Fintype V] [DecidableEq V] (M N : SimpleGraph V) :
    (∑ e, tick M N e) = (changeEdges M N).card := by
  have eq (e : Sym2 V) : tick M N e = if e ∈ changeEdges M N then 1 else 0 := by
    obtain ⟨x,y⟩ := e
    simp only [tick,mem_edgeSet,← change_iff_mem_changeEdges,Change]
    by_cases a : M.Adj x y <;> by_cases b : N.Adj x y <;> simp [a,b]
  simp_rw [eq]
  rw [← Finset.sum_filter]
  simp

theorem tick_triangle (M N K : SimpleGraph V) (e : Sym2 V) :
    tick M K e ≤ tick M N e + tick N K e := by
  unfold tick
  split_ifs <;> first | decide | tauto

theorem gate (M : SimpleGraph V) (k : State G K q) (e : Sym2 V) :
    tick M (pad (req G q) M) e + tick (pad (req G q) M) K e = tick M K e := by
  obtain ⟨x,y⟩ := e
  have same (a : M.Adj x y ↔ K.Adj x y) : (pad (req G q) M).Adj x y ↔ K.Adj x y := by
    refine ⟨fun h => h.elim (fun d => forced k d) (fun d => a.mp d.1),fun h => ?_⟩
    exact .inr ⟨a.mpr h,fun r => exclude k r h⟩
  simp only [tick,mem_edgeSet]
  split_ifs <;> first | decide | tauto

def roll (M : SimpleGraph V) : List (Field G) → SimpleGraph V
  | [] => M
  | p :: ps => roll (pad (req G p.val) M) ps

def price (M : SimpleGraph V) : List (Field G) → Sym2 V → ℕ
  | [] => 0
  | p :: ps => tick M (pad (req G p.val) M) + price (pad (req G p.val) M) ps

/-- Each step stores its actual arrival. Costs count changes separately
at every unordered edge, including both ends of a closed schedule. -/
inductive Schedule (G : SimpleGraph V) :
    SimpleGraph V → List (Field G) → SimpleGraph V → (Sym2 V → ℕ) → Prop
  | nil (M : SimpleGraph V) : Schedule G M [] M 0
  | cons {M N K : SimpleGraph V} {p : Field G} {ps : List (Field G)} {c : Sym2 V → ℕ} :
      State G N p.val → Schedule G N ps K c → Schedule G M (p :: ps) K (tick M N + c)

theorem greedy (a : PairingChange G M) (ps : List (Field G)) :
    PairingChange G (roll M ps) ∧ Schedule G M ps (roll M ps) (price M ps) := by
  induction ps generalizing M with
  | nil => exact ⟨a,.nil _⟩
  | cons p ps ih =>
    have n := update_state a p.property
    obtain ⟨b,h⟩ := ih (M := pad (req G p.val) M) ⟨n.sub,n.unique⟩
    exact ⟨b,.cons n h⟩

private theorem roll_mono_at (ps : List (Field G)) {x y : V} (h : M.Adj x y → N.Adj x y) :
    (roll M ps).Adj x y → (roll N ps).Adj x y := by
  induction ps generalizing M N with
  | nil => exact h
  | cons p ps ih =>
    rw [roll,roll]
    exact ih fun e => e.imp id (fun a => ⟨h a.1,a.2⟩)

theorem stable (M : SimpleGraph V) (ps : List (Field G)) :
    roll (roll M ps) ps = roll M ps := by
  ext x y
  by_cases a : M.Adj x y
  · have le := roll_mono_at ps (M := roll M ps) (fun _ => a)
    exact ⟨le,fun b => roll_mono_at ps (M := M) (fun _ => b) b⟩
  by_cases b : (roll M ps).Adj x y
  · exact ⟨fun _ => b,fun _ => roll_mono_at ps (M := M) (fun _ => b) b⟩
  exact ⟨roll_mono_at ps (fun h => (b h).elim),fun h => (b h).elim⟩

variable {ps : List (Field G)} {c : Sym2 V → ℕ}

/-- The extra cost paid by any competing schedule pays for the
distance between the final matchings. -/
theorem Schedule.compare (h : Schedule G N ps K c) (M : SimpleGraph V) (e : Sym2 V) :
    price M ps e + tick (roll M ps) K e ≤ tick M N e + c e := by
  induction h generalizing M with
  | nil => simp [price,roll]
  | @cons A B C p qs d b _ ih =>
    have step := ih (pad (req G p.val) M)
    have path := gate M b e
    have triangle := tick_triangle M A B e
    simp only [price,roll,Pi.add_apply]
    omega

theorem Schedule.fixed_start (h : Schedule G M ps K c) : price M ps ≤ c := by
  intro e
  have r := h.compare M e
  have z : tick M M e = 0 := by simp [tick]
  change price M ps e ≤ c e
  omega

/-- Reserve the last step for an externally specified matching Z. -/
theorem Schedule.fixed_ends (h : Schedule G M ps K c) (Z : SimpleGraph V) :
    price M ps + tick (roll M ps) Z ≤ c + tick K Z := by
  intro e
  have r := h.compare M e
  have z : tick M M e = 0 := by simp [tick]
  have t := tick_triangle (roll M ps) K Z e
  change price M ps e + tick (roll M ps) Z e ≤ c e + tick K Z e
  omega

def periodic (ps : List (Field G)) : SimpleGraph V := roll ⊥ ps

theorem closed_optimum (ps : List (Field G)) :
    PairingChange G (periodic ps) ∧
    Schedule G (periodic ps) ps (periodic ps) (price (periodic ps) ps) ∧
    ∀ A d, Schedule G A ps A d → price (periodic ps) ps ≤ d := by
  have a : PairingChange G (periodic ps) :=
    (greedy (M := ⊥) ⟨bot_le,fun _ _ _ e => e.elim⟩ ps).1
  have k : roll (periodic ps) ps = periodic ps := stable _ _
  have s := (greedy a ps).2
  rw [k] at s
  refine ⟨a,s,fun A d other e => ?_⟩
  have t := other.compare (periodic ps) e
  rw [k] at t
  change price (periodic ps) ps e ≤ d e
  omega

/-- The same periodic schedule works for all nonnegative edge prices. -/
theorem minimum_toll [Fintype V] (w : Sym2 V → ℕ) (h : Schedule G M ps M c) :
    (∑ e, w e * price (periodic ps) ps e) ≤ ∑ e, w e * c e :=
  Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ ((closed_optimum ps).2.2 _ _ h e)

end
end FourColor.Augment.Local.Departure
