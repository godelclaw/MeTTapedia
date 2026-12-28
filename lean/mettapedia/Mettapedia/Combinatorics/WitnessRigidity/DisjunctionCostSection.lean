import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostLift

/-!
# Which distinctions survive forcing the additional bit high
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}
variable {V W D' U' : Pool (X × Bool)} {w : X × Bool → Bool}

theorem copied_of_live (h : w ∈ live (force e) (exposed S)) :
    ∃ p ∈ live e S, p ∘ Prod.fst = w := by
  obtain ⟨hw,hv⟩ := mem_filter.mp h
  rcases mem_insert.mp hw with rfl|hw
  · obtain ⟨x,y,h⟩ := hv
    exact (h rfl).elim
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  exact ⟨p,mem_filter.mpr ⟨hp,hv⟩,rfl⟩

theorem force_count (S : Pool X) (e : Y → X) :
    (live (force e) (exposed S)).card ≤ (live e S).card := by
  have h : live (force e) (exposed S) ⊆ copied (live e S) :=
    fun _ hw => mem_image.mpr (copied_of_live hw)
  exact (card_le_card h).trans card_image_le

theorem force_pull (S : Pool X) (e : Y → X) :
    pull (force e) (exposed S) ⊆ pull e S := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    by_cases hc : Varies (w ∘ force e)
    · obtain ⟨p,hp,rfl⟩ := copied_of_live (mem_filter.mpr ⟨hw,hc⟩)
      exact pull_wire e (mem_filter.mp hp).1
    exact mem_union_right _ (constant_iff.mp hc)
  exact mem_union_right _ hv

def base (V : Pool (X × Bool)) :=
  (live id (V.erase Prod.snd)).image fun w => w ∘ (fun x => (x,true))

theorem base_sub (h : V ⊆ exposed S) : base V ⊆ S := by
  intro p hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := mem_erase.mp (mem_filter.mp hw).1
  obtain ⟨p,hs,rfl⟩ := mem_image.mp ((mem_insert.mp (h h₂)).resolve_left h₁)
  exact hs

theorem agree_base (h : V ⊆ exposed S) {x y : X} (he : Agree (base V) x y)
    (b : Bool) : Agree V (x,b) (y,b) := by
  intro w hw
  by_cases hv : Varies w
  · by_cases hs : w = Prod.snd
    · rw [hs]
    have hh : w ∘ (fun x => (x,true)) ∈ base V :=
      mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_erase.mpr ⟨hs,hw⟩,hv⟩,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ((mem_insert.mp (h hw)).resolve_left hs)
    exact he _ hh
  exact not_ne_iff.mp fun hn => hv ⟨_,_,hn⟩

def demand (p : X → Bool) (w : X × Bool → Bool) : Pool (X × Bool) :=
  {p ∘ Prod.fst} ∪ {w}

theorem recover (h : V ⊆ exposed S) (hd : Determines V (demand p w))
    (hf : w ∘ honest p = f) : Determines (base V) {f} := by
  intro x y he g hg
  obtain rfl := mem_singleton.mp hg
  have hp : p x = p y :=
    hd (agree_base h he true) _ (mem_union_left _ (mem_singleton_self _))
  have hr : Agree V (honest p x) (honest p y) := by
    unfold honest
    rw [hp]
    exact agree_base h he _
  rw [← hf]
  exact hd hr _ (mem_union_right _ (mem_singleton_self _))

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
