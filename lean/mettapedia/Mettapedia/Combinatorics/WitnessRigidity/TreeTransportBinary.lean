import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportBest

/-!
# Optimal couplings for a catalogue of binary observers

One reading may be defined by different tests on the source and target.
On a common ground set the exact criterion is compatibility of splits.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y I : Type*}

def Crossing (s t : X → Prop) : Prop :=
  ∃ x y u v, (s x ∧ t x) ∧ (s y ∧ ¬ t y) ∧ (¬ s u ∧ ¬ t u) ∧ (¬ s v ∧ t v)

theorem aligned_split (s t : X → Prop) :
    Aligned (split s s) (split t t) ↔ ¬ Crossing s t := by
  constructor
  · rintro h ⟨x,y,u,v,⟨hsx,htx⟩,⟨hsy,hty⟩,⟨hsu,htu⟩,⟨hsv,htv⟩⟩
    exact h x y u v (by simp [split_prefers,hsx,hsy,hsu,hsv])
      (by simp [split_prefers,htx,hty,htu,htv])
  intro h x y u v hs ht
  apply h
  rw [split_prefers] at hs ht
  by_cases hx : s x <;> by_cases hy : t x
  · exact ⟨x,y,u,v,by grind⟩
  · exact ⟨y,x,v,u,by grind⟩
  · exact ⟨v,u,y,x,by grind⟩
  exact ⟨u,v,x,y,by grind⟩

theorem ultra_split (s : X → Prop) : Ultra (split s s) := by
  refine ⟨fun x => by simp [split,mismatch],?_,?_⟩
  · intro x y
    simp [split,mismatch,iff_comm]
  intro x y z
  by_cases hx : s x <;> by_cases hy : s y <;> by_cases hz : s z <;>
    norm_num [split,mismatch,hx,hy,hz]

variable [Fintype X] [Fintype Y]

theorem simultaneous (s : I → X → Prop) (t : I → Y → Prop) :
    (∀ p q, Law p → Law q → ∃ π, Joint p q π ∧ ∀ i,
      cost π (split (s i) (t i)) = |mean p (bit (s i)) - mean q (bit (t i))|) ↔
      Coherent (fun i => split (s i) (t i)) := by
  constructor
  · intro h
    apply Universal.coherent
    intro p q hp hq
    obtain ⟨π,hπ,he⟩ := h p q hp hq
    exact ⟨π,hπ,fun i ρ hρ => (he i).le.trans (split_bounds hρ _ _)⟩
  intro hc p q hp hq
  obtain ⟨π,hπ,hs⟩ := hc.stable hp hq
  exact ⟨π,hπ,fun i => (hs i).split_cost hπ⟩

theorem split_criterion (s : I → X → Prop) :
    Universal (fun i => split (s i) (s i)) ↔ ∀ i j, ¬ Crossing (s i) (s j) := by
  rw [universal_iff (fun i => (ultra_split (s i)).four)]
  exact forall_congr' fun i => forall_congr' fun j => aligned_split _ _


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
