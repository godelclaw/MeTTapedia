import MettapediaFourColor.StraightDemandSupply

/-!
# Six disjoint pairs, with demand recomputed after each choice

The selected pentagons are distinct. Their high vertices and
their colouring components need not be disjoint.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

variable [DecidableEq W]

inductive Picks (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] [DecidableEq W] :
    Finset W → List (W × W × W) → Prop where
  | nil (B) : Picks G B []
  | take {B h a b more} :
      7 ≤ G.degree h →
      G.degree h - 6 < (requests G (Fives G \ B) h).card →
      a ∈ Fives G \ B → b ∈ Fives G \ B →
      ReachHigh G a h → ReachHigh G b h → a ≠ b → ¬G.Adj a b →
      Picks G (insert a (insert b B)) more → Picks G B ((h,a,b) :: more)

def endpoints : List (W × W × W) → List W
  | [] => []
  | (_,a,b) :: more => a :: b :: endpoints more

omit [Fintype W] [DecidableEq W] in
theorem endpoints_length (l : List (W × W × W)) :
    (endpoints l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨h,a,b⟩ := p
    simp only [endpoints,List.length_cons,ih]
    omega

theorem Picks.fresh {l : List (W × W × W)} (s : Picks G S l) :
    (endpoints l).Nodup ∧ ∀ x ∈ endpoints l, x ∈ Fives G \ S := by
  induction s with
  | nil => simp [endpoints]
  | @take B h a b more _ _ ma mb _ _ ne _ _ ih =>
    obtain ⟨nd,new⟩ := ih
    have m (x) (hx : x ∈ endpoints more) : x ∈ Fives G \ B ∧ x ≠ a ∧ x ≠ b := by
      have u := new x hx
      simp only [Finset.mem_sdiff,Finset.mem_insert,not_or] at u
      exact ⟨Finset.mem_sdiff.mpr ⟨u.1,u.2.2.2⟩,u.2.1,u.2.2.1⟩
    rw [endpoints]
    constructor
    · simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨ne,fun h => (m a h).2.1 rfl⟩,fun h => (m b h).2.2 rfl,nd⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|r
    · exact ma
    · exact mb
    exact (m x r).1

theorem pick_pairs (supply : SeparatedSupply G) (n : ℕ) (B : Finset W)
    (room : B.card + 2 * n ≤ 12) : ∃ l, Picks G B l ∧ l.length = n := by
  induction n generalizing B with
  | zero => exact ⟨[],.nil B,rfl⟩
  | succ n ih =>
    obtain ⟨h,high,full,a,ma,b,mb,ah,bh,ne,far⟩ := surviving supply B (by omega)
    have less : (insert a (insert b B)).card + 2 * n ≤ 12 := by
      have := Finset.card_insert_le a (insert b B)
      have := Finset.card_insert_le b B
      omega
    obtain ⟨l,s,size⟩ := ih _ less
    exact ⟨_,.take high full ma mb ah bh ne far s,by simp [size]⟩

theorem six_pairs (supply : SeparatedSupply G) :
    ∃ l, Picks G ∅ l ∧ l.length = 6 ∧ (endpoints l).Nodup ∧ (endpoints l).length = 12 := by
  obtain ⟨l,s,size⟩ := pick_pairs supply 6 ∅ (by simp)
  exact ⟨l,s,size,s.fresh.1,by rw [endpoints_length,size]⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
