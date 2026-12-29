import Mettapedia.Combinatorics.WitnessRigidity.ServiceAtomProduct

/-!
# The smallest tight family containing a request
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

def forced (d : X → Y) (s : Z → Y) (p q : ℕ) (x : X) :=
  univ.filter (fun y => (∃ u, Tight d s p q u ∧ x ∈ u) ∧ ∀ u, Tight d s p q u → x ∈ u → y ∈ u)

theorem mem_forced {x y : X} :
    y ∈ forced d s p q x ↔
      (∃ u, Tight d s p q u ∧ x ∈ u) ∧ ∀ u, Tight d s p q u → x ∈ u → y ∈ u := by
  simp [forced]

theorem Tight.forces (hu : Tight d s p q u) {x : X} (hx : x ∈ u) :
    x ∈ forced d s p q x ∧ forced d s p q x ⊆ u :=
  ⟨mem_forced.mpr ⟨⟨u,hu,hx⟩,fun _ _ h => h⟩,fun _ hy => (mem_forced.mp hy).2 u hu hx⟩

theorem tight_forced (h : Factor d s p q) (x : X) : Tight d s p q (forced d s p q x) := by
  let c := univ.filter (fun t => Tight d s p q t ∧ x ∈ t)
  by_cases hn : c.Nonempty
  · obtain ⟨r,hr,hm⟩ := c.exists_min_image card hn
    obtain ⟨ht,hx⟩ := (mem_filter.mp hr).2
    have he : forced d s p q x = r := by
      apply Subset.antisymm (ht.forces hx).2
      intro y hy
      refine mem_forced.mpr ⟨⟨r,ht,hx⟩,fun t h₁ h₂ => ?_⟩
      have hh : r ∩ t ∈ c :=
        mem_filter.mpr ⟨mem_univ _,ht.meet h₁ h,mem_inter.mpr ⟨hx,h₂⟩⟩
      have hr' := eq_of_subset_of_card_le inter_subset_left (hm _ hh)
      exact (mem_inter.mp (hr'.symm ▸ hy : y ∈ r ∩ t)).2
    rwa [he]
  have he : forced d s p q x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨t,ht,hx⟩ := (mem_forced.mp hy).1
    exact hn ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hx⟩⟩
  rw [he]
  exact tight_empty d s p q

theorem forced_iff (h : Factor d s p q) :
    Tight d s p q u ↔ ∀ x ∈ u, x ∈ forced d s p q x ∧ forced d s p q x ⊆ u := by
  refine ⟨fun ht _ hx => ht.forces hx,fun hc => ?_⟩
  have he : u.biUnion (forced d s p q) = u := by
    ext x
    rw [mem_biUnion]
    exact ⟨fun ⟨y,hy,hx⟩ => (hc y hy).2 hx,fun hx => ⟨x,hx,(hc x hx).1⟩⟩
  exact he ▸ tight_union u _ h (fun x _ => tight_forced h x)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
