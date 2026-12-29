import Mettapedia.Combinatorics.WitnessRigidity.ServiceTight

/-!
# Minimal tight families and a spare offer for strict improvements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

def atoms (d : X → Y) (s : Z → Y) (p q : ℕ) :=
  univ.filter (Atom d s p q)

theorem mem_atoms : u ∈ atoms d s p q ↔ Atom d s p q u := by simp [atoms]

omit [Fintype X] in
theorem Tight.atom (hu : Tight d s p q u) (hne : u.Nonempty) :
    ∃ a ⊆ u, Atom d s p q a := by
  let C := u.powerset.filter (fun t => Tight d s p q t ∧ t.Nonempty)
  have hc : u ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hu,hne⟩
  obtain ⟨a,ha,hm⟩ := C.exists_min_image card ⟨u,hc⟩
  obtain ⟨hs,ht,h₁⟩ := mem_filter.mp ha
  have he := mem_powerset.mp hs
  refine ⟨a,he,ht,h₁,fun v hv h₂ h₃ => eq_of_subset_of_card_le hv ?_⟩
  exact hm v (mem_filter.mpr ⟨mem_powerset.mpr (hv.trans he),h₂,h₃⟩)

theorem Atom.shared (hu : Atom d s p q u) (hv : Atom d s p q v) (h : Factor d s p q)
    {x : X} (hx : x ∈ u) (hy : x ∈ v) : u = v := by
  have ht := hu.1.meet hv.1 h
  have hn : (u ∩ v).Nonempty := ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  exact (hu.2.2 _ inter_subset_left ht hn).symm.trans (hv.2.2 _ inter_subset_right ht hn)

def core (d : X → Y) (s : Z → Y) (p q : ℕ) :=
  (univ.filter (Tight d s p q)).biUnion id

theorem Tight.in_core (hu : Tight d s p q u) : u ⊆ core d s p q :=
  fun _ hx => mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,hx⟩

theorem tight_core (h : Factor d s p q) : Tight d s p q (core d s p q) :=
  tight_union _ id h fun _ ht => (mem_filter.mp ht).2

theorem spare (h : Factor d s p q) (hl : Fintype.card X*q < Fintype.card Z*p) :
    ∃ z, z ∉ access d s (core d s p q) := by
  by_contra! hne
  have he := eq_univ_of_forall hne
  have ht := tight_core h
  unfold Tight at ht
  rw [he,card_univ] at ht
  exact hl.not_ge (ht.symm.trans_le (Nat.mul_le_mul_right q (card_le_univ _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
