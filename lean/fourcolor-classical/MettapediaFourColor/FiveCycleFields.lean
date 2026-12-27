import MettapediaFourColor.FiveCycleReadings
import MettapediaFourColor.GraphTraceAlignment

/-!
# From complete colourings to ordered alternatives and back
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

open BirkhoffFiveBasis
variable {V : Type} {G : SimpleGraph V} (u : Fin 5 → V)

abbrev Side (G : SimpleGraph V) (u : Fin 5 → V) := GraphTrace G (List.ofFn u)

def view (k : G.Coloring Color) : Fin 5 → Color := fun j => k (u j)

variable (edges : ∀ i, G.Adj (u i) (u (i + 1))) (closed : KempeClosed (Side G u))
  (k : G.Coloring Color)

include edges in
theorem proper : Proper (view u k) :=
  ⟨k.valid (edges 0),k.valid (edges 1),k.valid (edges 2),k.valid (edges 3),k.valid (edges 4)⟩

include closed in
theorem named {i j : Fin 5} (h : Names (view u k) i j) : Side G u (word i j) := by
  obtain ⟨g,eq⟩ := h
  have read : Side G u (Reading (view u k)) := ⟨k,by rw [List.map_ofFn]; rfl⟩
  exact eq ▸ (closed _ read).1 g

include edges closed in
theorem of_cone (c : Cone (view u k)) : ∃ i, A (Side G u) i := by
  obtain ⟨i,h | h⟩ := classify _ (proper u edges k)
  · exact ⟨i,named u closed k h.2.2⟩
  · exact (h.1 c).elim

include edges closed in
theorem of_fan (j : Fin 5) (d : RootDifferent (view u k) j) : Fan (Side G u) j := by
  obtain ⟨i,h | h⟩ := classify _ (proper u edges k)
  · exact .inl ((h.1 j d).symm ▸ (show A (Side G u) i from named u closed k h.2.2))
  · have state : B (Side G u) i := named u closed k h.2.2.2
    rcases h.2.1 j d with rfl | rfl | rfl
    · exact .inr (.inl state)
    · exact .inr (.inr (.inl state))
    · exact .inr (.inr (.inr state))

include edges closed in
theorem of_pair (j : Fin 5) (d : k (u (j - 1)) = k (u (j + 1))) : Pair (Side G u) j := by
  obtain ⟨i,h | h⟩ := classify _ (proper u edges k)
  · have state : A (Side G u) i := named u closed k h.2.2
    rcases h.2.1 j d with rfl | rfl
    · exact .inr (.inl state)
    · exact .inr (.inr state)
  · exact .inl ((h.2.2.1 j d).symm ▸ (show B (Side G u) i from named u closed k h.2.2.2))

include closed in
theorem compatible {W : Type} {H : SimpleGraph W} (v : Fin 5 → W)
    (other : KempeClosed (Side H v))
    (p : ∃ i, A (Side G u) i) (q : ∃ i, A (Side H v) i)
    (pq : Responses (Side G u) (Side H v)) (qp : Responses (Side H v) (Side G u)) :
    ∃ a : G.Coloring Color, ∃ b : H.Coloring Color, ∀ i, a (u i) = b (v i) := by
  obtain ⟨_,⟨a,atA⟩,⟨b,atB⟩⟩ := common closed other p q pq qp
  obtain ⟨aligned,agrees⟩ := GraphTraceAlignment.align (List.ofFn v) b
    ((List.ofFn u).map a) (by simp) (atB.symm.trans atA)
  have pointwise : (fun i => aligned (v i)) = (fun i => a (u i)) :=
    List.ofFn_injective (by simpa only [List.map_ofFn,Function.comp_def] using agrees)
  exact ⟨a,aligned,fun i => (congrFun pointwise i).symm⟩

end FourColor.FiveCycleChoice
