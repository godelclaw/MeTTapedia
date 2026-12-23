import Mettapedia.Combinatorics.WitnessRigidity.ContingentHorizon
import Mathlib.Data.Finset.Powerset

/-!
# The cost of an observation cover

A report can be compatible with any number of hidden states, and a
state can produce several reports. Count a set only once even when
several different reports conceal it. The resulting family is the
nonempty part of a simplicial complex.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {I C X A O W : Type*}

def together (r : I → C → Prop) (s : Finset I) := ∃ c, ∀ i ∈ s, r i c

noncomputable def faces [Fintype I] (r : I → C → Prop) : Finset (Finset I) := by
  classical
  exact univ.filter (fun s => s.Nonempty ∧ together r s)

variable [Fintype I] {r : I → C → Prop} {s t : Finset I}

@[simp] theorem mem_faces : s ∈ faces r ↔ s.Nonempty ∧ together r s := by
  classical
  simp [faces]

theorem subface (hs : s ∈ faces r) (sub : t ⊆ s) (ne : t.Nonempty) : t ∈ faces r := by
  obtain ⟨_,c,hc⟩ := mem_faces.mp hs
  exact mem_faces.mpr ⟨ne,c,fun i hi => hc i (sub hi)⟩

def reports (f : I → C) (i : I) (c : C) := f i = c

/-- For disjoint observation classes the sum over classes is exact. -/
theorem count_reports [Fintype C] [DecidableEq C] (f : I → C) :
    (faces (reports f)).card = ∑ c : C, (2 ^ (univ.filter (fun i => f i = c)).card - 1) := by
  classical
  let G (c : C) := (univ.filter (fun i => f i = c)).powerset.erase ∅
  have spec (s : Finset I) (c : C) :
      s ∈ G c ↔ s.Nonempty ∧ ∀ i ∈ s, f i = c := by
    simp [G,Finset.subset_iff,Finset.nonempty_iff_ne_empty]
  have eq : faces (reports f) = univ.biUnion G := by
    ext s
    simp [spec,together,reports]
  have dis : Set.PairwiseDisjoint (↑(univ : Finset C)) G := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro s ha hb
    obtain ⟨⟨i,hi⟩,h⟩ := (spec _ _).mp ha
    exact ne ((h _ hi).symm.trans (((spec _ _).mp hb).2 _ hi))
  rw [eq,card_biUnion dis]
  refine sum_congr rfl fun c _ => ?_
  unfold G
  rw [card_erase_of_mem (by simp),card_powerset]

namespace System

variable (M : System X A O W)

/-- The index type need only describe the unfinished part of the system. -/
def covered (r : I → C → Prop) (e : I → X) (p : Set X) :=
  M.wins p 0 ∨ ∃ t ∈ faces r, p = e '' (t : Set I)

theorem cover_bound {e : I → X}
    (next : ∀ p a o, M.covered r e (M.post p a o))
    {p : Set X} (hp : M.covered r e p) {n : ℕ} (h : M.wins p n) :
    M.wins p (faces r).card := by
  refine cutoff (J := M.covered r e) (fun t _ => next t) (faces r)
    (fun t => e '' (t : Set I)) ?_ hp h
  exact fun _ ht no => ht.resolve_left no

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
