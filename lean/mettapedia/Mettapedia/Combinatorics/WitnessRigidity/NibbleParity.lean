import Mettapedia.Combinatorics.WitnessRigidity.NibbleBlocks

/-!
# Uniform parity constraints and a translation that flips one observed bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable {G : Finset (Finset V)} {r : ℕ}


def equalSums (G : Finset (Finset V)) : AddSubgroup ((V → Bit) × Bit) where
  carrier := {x | ∀ B ∈ G, ∑ i ∈ B, x.1 i = x.2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy B hb
    simp only [Prod.fst_add,Pi.add_apply,Prod.snd_add,sum_add_distrib,hx B hb,hy B hb]
  neg_mem' := by
    intro x hx B hb
    simp only [Prod.fst_neg,Pi.neg_apply,Prod.snd_neg,sum_neg_distrib,hx B hb]

abbrev Color (G : Finset (Finset V)) := ↥(equalSums G)

def label (x : Color G) (v : V) := x.val.1 v

def phase (x : Color G) := x.val.2

theorem label_add (x y : Color G) (v : V) :
    label (x+y) v = label x v + label y v := rfl

theorem phase_add (x y : Color G) :
    phase (x+y) = phase x + phase y := rfl

theorem Apart.flip (hg : Apart G) (hr : ∀ T ∈ G, T.card = r)
    (hs : S.card + 1 < 2*r) (hv : v ∉ S) :
    ∃ x : Color G, label x v = 1 ∧ ∀ u ∈ S, label x u = 0 := by
  obtain ⟨y,b,hy,he⟩ := hg.short hr (S := insert v S)
    (by rwa [card_insert_of_notMem hv]) (fun i => if i = v then 1 else 0)
  refine ⟨⟨(y,b),he⟩,?_,?_⟩
  · exact (hy v (mem_insert_self ..)).trans (ite_eq_left rfl)
  intro u hu
  exact (hy u (mem_insert_of_mem hu)).trans (ite_eq_right (by rintro rfl; contradiction))

theorem Apart.phase_flip (hg : Apart G) (hv : ∀ T ∈ G, v ∉ T)
    (hn : ∀ T ∈ G, T.Nonempty) :
    ∃ x : Color G, phase x = 1 ∧ label x v = 0 := by
  obtain ⟨y,hy,he⟩ := hg.fill {v} (fun _ => 0) 1 (by
    intro T ht hs
    obtain ⟨u,hu⟩ := hn T ht
    have := mem_singleton.mp (hs hu)
    exact (hv T ht (this ▸ hu)).elim)
  exact ⟨⟨(y,1),he⟩,rfl,hy v (mem_singleton_self _)⟩

variable [Fintype V]

def silent (x : Color G) := univ.filter (fun v => label x v = 0)

@[simp] theorem silent_mem {x : Color G} : v ∈ silent x ↔ label x v = 0 := by simp [silent]

theorem silent_iff (S : Finset V) (x : Color G) :
    S ⊆ silent x ↔ ∀ v ∈ S, label x v = 0 := by simp [subset_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
