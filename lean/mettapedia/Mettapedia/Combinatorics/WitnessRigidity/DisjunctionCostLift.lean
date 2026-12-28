import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetProjection

/-!
# Exposing a shared negation as an independent Boolean input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}
variable {V W D' U' : Pool (X × Bool)} {w : X × Bool → Bool}

def copied (S : Pool X) := S.image (fun p => p ∘ (Prod.fst : X × Bool → X))
def exposed (S : Pool X) := insert Prod.snd (copied S)
def honest (p : X → Bool) (x : X) := (x,!p x)
def force (e : Y → X) (y : Y) := (e y,true)

theorem copied_mem (hp : p ∈ S) : p ∘ (Prod.fst : X × Bool → X) ∈ copied S :=
  mem_image.mpr ⟨p,hp,rfl⟩

theorem dup (h : Builds S T k n) : Builds (exposed S) (exposed T) k n := by
  induction h with
  | stop => exact .stop _
  | bin op hp hq _ ih =>
    rw [exposed,copied,image_insert,insert_comm] at ih
    exact .bin op (mem_insert_of_mem (copied_mem hp)) (mem_insert_of_mem (copied_mem hq)) ih
  | inv hp _ ih =>
    rw [exposed,copied,image_insert,insert_comm] at ih
    exact .inv (mem_insert_of_mem (copied_mem hp)) ih

def Covers (p : X → Bool) (S : Pool X) (V : Pool (X × Bool)) :=
  ∀ q ∈ S, ∃ w ∈ V, w ∘ honest p = q

theorem Covers.more (h : Covers p S V) (he : w ∘ honest p = q) :
    Covers p (insert q S) (insert w V) := by
  intro r hr
  rcases mem_insert.mp hr with rfl|hr
  · exact ⟨_,mem_insert_self _ _,he⟩
  obtain ⟨u,hu,hu'⟩ := h r hr
  exact ⟨u,mem_insert_of_mem hu,hu'⟩

theorem Covers.lift (h : Covers p S V) (g : Builds S T k n) :
    ∃ W, Builds V W k n ∧ Covers p T W := by
  induction g generalizing V with
  | stop => exact ⟨_,.stop _,h⟩
  | @bin _ _ _ _ r s op hr hs _ ih =>
    obtain ⟨u,hu,heu⟩ := h r hr
    obtain ⟨v,hv,hev⟩ := h s hs
    obtain ⟨W,hw,hc⟩ := ih (h.more (w := binary op u v) (by rw [← heu,← hev]; rfl))
    exact ⟨W,.bin op hu hv hw,hc⟩
  | @inv _ _ _ _ r hr _ ih =>
    obtain ⟨u,hu,heu⟩ := h r hr
    obtain ⟨W,hw,hc⟩ := ih (h.more (w := flip u) (by rw [← heu]; rfl))
    exact ⟨W,.inv hu hw,hc⟩

theorem detach (h : Builds S U 0 a) (hp : p ∈ U)
    (g : Builds (insert (flip p) U) T k b) (ho : f ∈ T) :
    ∃ W w, Builds (exposed S) W k (a+b) ∧ w ∈ W ∧ p ∘ Prod.fst ∈ W ∧ w ∘ honest p = f := by
  have hc : Covers p (insert (flip p) U) (exposed U) := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨_,mem_insert_self _ _,rfl⟩
    exact ⟨_,mem_insert_of_mem (copied_mem hq),rfl⟩
  obtain ⟨W,hw,hc'⟩ := hc.lift g
  obtain ⟨w,hw',he⟩ := hc' _ ho
  exact ⟨W,w,by simpa using (dup h).chain hw,hw',
    hw.sub (mem_insert_of_mem (copied_mem hp)),he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
