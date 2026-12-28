import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseChoice

/-!
# Choosing arms simultaneously in all pairs of blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]
variable {D : B → Finset I} {a c : B}

structure Apart (D : B → Finset I) (K : Finset I) : Prop where
  disjoint : ∀ a, Disjoint (D a) K
  unique : ∀ ⦃a c i⦄, i ∈ D a → i ∈ D c → a = c

def centers (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a : B) :=
  targets G (D a) K

def candidates (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a c : B) :=
  (centers G D K a ∩ centers G D K c).filter fun _ => a ≠ c

def bad (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a c : B) :=
  (candidates G D K a c).filter fun i =>
    first G (centers G D K a) (first G (D c) i) ≠ i

def pruned (G : I → I → Prop) (D : B → Finset I) (K : Finset I) (a c : B) :=
  candidates G D K a c \ (bad G D K a c ∪ bad G D K c a)

omit [Nonempty I] in
theorem candidate_iff : i ∈ candidates G D K a c ↔
    i ∈ centers G D K a ∧ i ∈ centers G D K c ∧ a ≠ c := by
  simp only [candidates,mem_filter,mem_inter,and_assoc]

theorem bad_center (h : i ∈ bad G D K a c) :
    i ∈ centers G D K a ∧ i ∈ centers G D K c ∧ a ≠ c :=
  candidate_iff.mp (mem_filter.mp h).1

theorem bad_extra (hg : Sparse G k) (hd : Apart D K) (h : i ∈ bad G D K a c) :
    (i,first G (D c) i) ∈ extra G (centers G D K a) (others (D a) (centers G D K a)) := by
  obtain ⟨hl,hr,hn⟩ := bad_center h
  obtain ⟨hu,hv⟩ := first_edge hr
  refine mem_filter.mpr ⟨mem_between.mpr ⟨hg.sym _ _ hv,hl,?_⟩,(mem_filter.mp h).2⟩
  refine mem_sdiff.mpr ⟨mem_univ _,fun hh => ?_⟩
  rcases mem_union.mp hh with ha|hc
  · exact hn (hd.unique ha hu)
  · exact disjoint_left.mp (hd.disjoint c) hu (targets_sub hc)

theorem row_bad [Fintype B] (hg : Sparse G k) (hd : Apart D K) (ha : (D a).card ≤ k) :
    ∑ c, (bad G D K a c).card ≤ 2 * (D a).card := by
  refine le_trans ?_ (hg.extra_le ha (hd.disjoint a))
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun s : Σ _ : B, I => (s.2,first G (D s.1) s.2))
  · intro p hp
    exact bad_extra hg hd (mem_sigma.mp hp).2
  · rintro ⟨c,i⟩ hc ⟨b,j⟩ hb he
    obtain ⟨rfl,hh⟩ := Prod.mk.inj he
    have hu := (first_edge (bad_center (mem_sigma.mp hc).2).2.1).1
    have hv := (first_edge (bad_center (mem_sigma.mp hb).2).2.1).1
    have ha : c = b := hd.unique hu (hh.symm ▸ hv)
    subst b
    rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
