import Mettapedia.Combinatorics.WitnessRigidity.LiftMenus

/-!
# A sound quadratic system for partial support containment

Each group either uses no slot or chooses one entry of its row.
Each slot stores a binary word. The equation for a physical letter
compares its ternary mark with the selected bit. Invalid letters
have mark minus one, so even unintended assignments are sound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

open Lift
variable {G B D L : Type*}

abbrev Aux (G B D L : Type*) := (G × D) ⊕ (L × B)
abbrev Checks (G B D L : Type*) := (G × D) ⊕ (G × D × D) ⊕ (L × B) ⊕ (G × B)

def mark (x y : F) := x^2 - (y-x)^2

def Bit (a : F) : Prop := a = 0 ∨ a = 1

theorem legal (x y : F) : Bit (mark x y) ↔ (x = 0 → y = 0) := by
  unfold Bit
  revert x y
  decide

theorem mark_zero (x : F) : mark x 0 = 0 := by simp [mark]

theorem mark_one (x : F) : mark x 1 = 1 ↔ x = 1 := by revert x; decide

theorem bit_test (a : F) : a^2-a = 0 ↔ Bit a := by unfold Bit; revert a; decide

def selectBit (z : Vec (Aux G B D L)) (g : G) (d : D) := z (.inl (g,d))
def payload (z : Vec (Aux G B D L)) (l : L) (j : B) := z (.inr (l,j))

structure Admissible (z : Vec (Aux G B D L)) : Prop where
  choices : ∀ g d, Bit (selectBit z g d)
  unique : ∀ g d e, d ≠ e → selectBit z g d * selectBit z g e = 0
  slots : ∀ l j, Bit (payload z l j)

variable [Fintype D] {f : G → D → L} {z : Vec (Aux G B D L)}

def decode (f : G → D → L) (z : Vec (Aux G B D L)) (i : G × B) :=
  ∑ d, selectBit z i.1 d * payload z (f i.1 d) i.2

theorem Admissible.bit (a : Admissible z) (f : G → D → L) (i : G × B) :
    Bit (decode f z i) := by
  classical
  by_cases used : ∃ d, selectBit z i.1 d = 1
  · obtain ⟨d,hd⟩ := used
    rw [decode,sum_eq_single d,hd,one_mul]
    · exact a.slots ..
    · intro e _ ne
      have off := a.unique i.1 e d ne
      rw [hd,mul_one] at off
      rw [off,zero_mul]
    simp
  have zero (d) := (a.choices i.1 d).resolve_right (fun v => used ⟨_,v⟩)
  simp [decode,zero,Bit]

variable [DecidableEq D]

def system (f : G → D → L) (p : Point (G × B) (Vec (Aux G B D L))) :
    Vec (Checks G B D L)
  | .inl (g,d) => (selectBit p.2.2 g d)^2 - selectBit p.2.2 g d
  | .inr (.inl (g,d,e)) => if d = e then 0 else selectBit p.2.2 g d * selectBit p.2.2 g e
  | .inr (.inr (.inl (l,j))) => (payload p.2.2 l j)^2 - payload p.2.2 l j
  | .inr (.inr (.inr i)) => mark (p.1 i) (p.2.1 i) - decode f p.2.2 i

theorem quadratic (f : G → D → L) : Quadratic (system (B := B) f) := by
  apply components.mpr
  rintro (⟨g,d⟩|⟨g,d,e⟩|⟨l,j⟩|⟨g,j⟩) p q r
  · simp [polar,system,selectBit]; ring
  · by_cases eq : d = e <;> simp [polar,system,selectBit,eq]; ring
  · simp [polar,system,payload]; ring
  simp [polar,system,mark,decode,selectBit,payload,add_mul,mul_add,sum_add_distrib]
  ring

theorem solution (f : G → D → L) (x y : Vec (G × B)) (z : Vec (Aux G B D L)) :
    system f (x,y,z) = 0 ↔ Admissible z ∧ ∀ i, mark (x i) (y i) = decode f z i := by
  constructor
  · intro a
    refine ⟨⟨fun g d => (bit_test _).mp (congrFun a (.inl (g,d))),?_,
      fun l j => (bit_test _).mp (congrFun a (.inr (.inr (.inl (l,j)))))⟩,
      fun i => sub_eq_zero.mp (congrFun a (.inr (.inr (.inr i))))⟩
    intro g d e ne
    simpa [system,ne] using congrFun a (.inr (.inl (g,d,e)))
  rintro ⟨a,ok⟩
  funext k
  rcases k with ⟨g,d⟩|⟨g,d,e⟩|⟨l,j⟩|i
  · exact (bit_test _).mpr (a.choices ..)
  · by_cases eq : d = e
    · simp [system,eq]
    simpa [system,eq] using a.unique g d e eq
  · exact (bit_test _).mpr (a.slots ..)
  exact sub_eq_zero.mpr (ok i)

theorem sound (f : G → D → L) (x y : Vec (G × B)) (z : Vec (Aux G B D L))
    (ok : system f (x,y,z) = 0) : Valid x y := by
  obtain ⟨a,eq⟩ := (solution ..).mp ok
  intro i
  exact (legal ..).mp (by rw [eq]; exact a.bit ..)

theorem baseline (f : G → D → L) (x : Vec (G × B)) : system f (x,0,0) = 0 := by
  apply (solution ..).mpr
  constructor
  · constructor <;> simp [selectBit,payload,Bit]
  simp [decode,selectBit,mark_zero]

end Mettapedia.Combinatorics.WitnessRigidity.Routing
