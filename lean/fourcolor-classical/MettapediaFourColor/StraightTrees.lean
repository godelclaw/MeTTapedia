import MettapediaFourColor.StraightRigid

/-!
# Small spanning trees witness whole components
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

/-- Each new vertex gives one edge to an earlier vertex. Lists
are stored with the last added vertex first. -/
def Attached (H : SimpleGraph V) (p : V → Ink) (d : Ink) (r : V) :
    List (V × V) → Prop
  | [] => True
  | (x,y) :: ps => H.Adj x y ∧ p x + p y = d ∧ y ∈ r :: ps.map Prod.fst ∧
      Attached H p d r ps

variable {r : V} {ps : List (V × V)}

theorem reaches (tree : Attached H p d r ps) {x} (hit : x ∈ r :: ps.map Prod.fst) :
    (Vertex.chains H p d).Reachable r x := by
  induction ps generalizing x with
  | nil =>
    simp at hit
    exact hit.symm ▸ Reachable.refl r
  | cons pair ps ih =>
    obtain ⟨i,j⟩ := pair
    rw [Attached] at tree
    rcases List.mem_cons.mp hit with h|h
    · exact h.symm ▸ Reachable.refl r
    change x ∈ i :: ps.map Prod.fst at h
    rcases List.mem_cons.mp h with rfl|a
    · exact (ih tree.2.2.2 tree.2.2.1).trans
        ((show (Vertex.chains H p d).Adj x j from ⟨tree.1,tree.2.1⟩).symm.reachable)
    exact ih tree.2.2.2 (List.mem_cons_of_mem _ a)

def Together (H : SimpleGraph V) (p : V → Ink) (c d : Ink) :=
  ∀ i j, (p i = c ∨ p i = d) → (p j = c ∨ p j = d) →
    (Vertex.chains H p (c + d)).Reachable i j

theorem together {c : Ink} (r : V) (ps : List (V × V)) (tree : Attached H p (c + d) r ps)
    (all : ∀ i, p i = c ∨ p i = d → i ∈ r :: ps.map Prod.fst) :
    Together H p c d := by
  intro i j u v
  exact (reaches tree (all i u)).symm.trans (reaches tree (all j v))

theorem Together.symm {c : Ink} (t : Together H p c d) : Together H p d c := by
  intro i j u v
  rw [add_comm]
  exact t _ _ u.symm v.symm

theorem step [DecidableEq V] (r : V) (ps : List (V × V)) (tree : Attached H p d r ps)
    (closed : ∀ i j, i ∈ r :: ps.map Prod.fst → H.Adj i j → p i + p j = d →
      j ∈ r :: ps.map Prod.fst)
    (nz : d ≠ 0) (out : ∀ i, q i = if i ∈ r :: ps.map Prod.fst then p i + d else p i) :
    Vertex.Step H p q := by
  refine ⟨d,nz,r,?_⟩
  funext i
  have eq : (Vertex.chains H p d).Reachable r i ↔ i ∈ r :: ps.map Prod.fst := by
    refine ⟨?_,reaches tree⟩
    intro path
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact List.mem_cons_self
    | tail _ e ih => exact closed _ _ ih e.1 e.2
  rw [out,Vertex.flip]
  simp only [eq]

end Rigid

end
end FourColor.Augment.Local.Straight
