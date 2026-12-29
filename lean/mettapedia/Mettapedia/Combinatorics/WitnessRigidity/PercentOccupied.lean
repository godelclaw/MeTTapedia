import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeLaw
import Mettapedia.Combinatorics.WitnessRigidity.PercentPosterior

/-!
# Tracking a single change of occupancy in a matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {a : ℝ} {m : Bits I → ℝ}

def occupied (K : Finset (I × I)) (x : Bits I) :=
  K.filter fun p => x p.1 = true ∨ x p.2 = true

@[simp] theorem occupied_iff :
    p ∈ occupied K x ↔ p ∈ K ∧ (x p.1 = true ∨ x p.2 = true) := by
  simp [occupied]

theorem occupied_active (hp : p ∈ K) (hi : Incident p i) (hx : x i = true) :
    p ∈ occupied K x := by
  rcases hi with rfl|rfl <;> simp [hx,hp]

theorem occupied_erase (hg : Induced G K) (hs : ∀ i j, G i j → G j i) (hp : p ∈ K)
    (hi : Incident p i) (hx : Legal G x) (ho : x i = true) :
    occupied K (toggle i x) = (occupied K x).erase p := by
  ext q
  by_cases hh : q = p
  · subst q
    have hu := hg.arc _ hp
    have hn := hg.different _ hp
    rcases hi with rfl|rfl
    · simp [ho,toggle_else (Ne.symm hn),hx hu ho]
    · simp [ho,toggle_else hn,hx (hs _ _ hu) ho]
  by_cases hq : q ∈ K
  · have hl : q.1 ≠ i := fun h => hh (hg.disjoint hq hp (Or.inl h) hi)
    have hr : q.2 ≠ i := fun h => hh (hg.disjoint hq hp (Or.inr h) hi)
    simp [hh,toggle_else hl,toggle_else hr]
  · simp [hq]

theorem ticket_erase {J : Type*} [DecidableEq J] {A S : Finset J} {j : J} (hj : j ∈ A) (hn : j ∉ S) :
    ticket (A.erase j) S = 100 * ticket A S := by
  have he : S ⊆ A.erase j ↔ S ⊆ A :=
    ⟨fun h => h.trans (erase_subset _ _),
      fun h i hi => mem_erase.mpr ⟨fun e => hn (e ▸ hi),h hi⟩⟩
  simp only [ticket,he]
  split
  · have hh := card_erase_add_one hj
    conv_rhs => rw [← hh,pow_succ]
    ring
  · simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
