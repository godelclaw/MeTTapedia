import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftAverage

/-!
# Local substitution allows repeated uses of a player's input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {I U V Y : Type*} [Fintype I] [Fintype V]

/-- Each old player reads a function of one new input. The read map need
not be injective. -/
theorem localize {R : Input V Y → Prop} {n : ℕ} (h : Count R True n)
    (e : V → I) (f : V → Letter U → Letter Y) :
    Count (fun x => R (fun v => f v (x (e v)))) True n := by
  obtain ⟨A,c,p⟩ := h
  let L : Fin n → I → Letter U → Prop := fun j i u => ∀ v, e v = i → A j v (f v u)
  have read (j : Fin n) (x : Input I U) :
      On L j x ↔ On A j (fun v => f v (x (e v))) := by
    exact ⟨fun a v => a _ v rfl,fun a i v e' => by rw [← e']; exact a v⟩
  have b : Covers (fun x => R (fun v => f v (x (e v)))) univ univ L := by
    constructor
    intro x _
    rw [c.right _ (live_all _)]
    simp only [read]
  refine ⟨L,b,fun _ => ⟨b,?_⟩⟩
  intro x _ i hi j hj a d
  exact (p trivial).unique _ (live_all _) i hi j hj ((read i x).mp a) ((read j x).mp d)

def blocks (x : Input (U × V) Unit) (u : U) : Bool := decide (∀ v, x (u,v) () = true)

theorem realize [LinearOrder V] [Fintype U] [DecidableEq U] {B : Type*} [Fintype B]
    {F : (U → Bool) → Prop} {C : B → U → Option Bool} (h : DisjointCover F C) :
    Count (fun x : Input (U × V) Unit => F (blocks x)) True (price C (Fintype.card V)) := by
  apply lift h blocks (fun b j => fee (Fintype.card V) (C b j))
  intro b u
  exact localize (test_cost (I := V) () (C b u)) (fun v => (u,v)) (fun _ x => x)

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
