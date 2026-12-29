import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingTransfer

/-!
# Tight families form a lattice and attain exact neighborhoods
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

def Tight (d : X → Y) (s : Z → Y) (p q : ℕ) (u : Finset X) :=
  u.card*q = (access d s u).card*p

def Atom (d : X → Y) (s : Z → Y) (p q : ℕ) (u : Finset X) :=
  Tight d s p q u ∧ u.Nonempty ∧
    ∀ v ⊆ u, Tight d s p q v → v.Nonempty → v = u

omit [Fintype X] in
theorem grow (h : u ⊆ v) : access d s u ⊆ access d s v := by
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_access.mp hz
  exact mem_access.mpr ⟨x,h hx,he⟩

omit [Fintype X] in
theorem join_access (d : X → Y) (s : Z → Y) (u v : Finset X) :
    access d s (u ∪ v) = access d s u ∪ access d s v := by
  ext
  simp only [mem_union,mem_access]
  grind

omit [Fintype X] in
theorem tight_empty (d : X → Y) (s : Z → Y) (p q : ℕ) : Tight d s p q ∅ := by
  simp [Tight,access]

theorem lattice (h : Factor d s p q) (hu : Tight d s p q u) (hv : Tight d s p q v) :
    Tight d s p q (u ∪ v) ∧ Tight d s p q (u ∩ v) ∧
    (access d s (u ∩ v)).card*p = (access d s u ∩ access d s v).card*p := by
  have ha := factor_hall.mp h (u ∪ v)
  have hb := factor_hall.mp h (u ∩ v)
  have hs : access d s (u ∩ v) ⊆ access d s u ∩ access d s v :=
    subset_inter (grow inter_subset_left) (grow inter_subset_right)
  have he : (u ∪ v).card*q + (u ∩ v).card*q =
      (access d s (u ∪ v)).card*p + (access d s u ∩ access d s v).card*p := by
    unfold Tight at hu hv
    rw [join_access,← add_mul,← add_mul,card_union_add_card_inter,card_union_add_card_inter,
      add_mul,add_mul,hu,hv]
  have hc := Nat.mul_le_mul_right p (card_le_card hs)
  unfold Tight
  omega

theorem Tight.join (hu : Tight d s p q u) (hv : Tight d s p q v) (h : Factor d s p q) :
    Tight d s p q (u ∪ v) := (lattice h hu hv).1

theorem Tight.meet (hu : Tight d s p q u) (hv : Tight d s p q v) (h : Factor d s p q) :
    Tight d s p q (u ∩ v) := (lattice h hu hv).2.1

theorem tight_union {I : Type*} (a : Finset I) (f : I → Finset X) (h : Factor d s p q)
    (ht : ∀ i ∈ a, Tight d s p q (f i)) : Tight d s p q (a.biUnion f) := by
  induction a using Finset.induction_on with
  | empty => exact tight_empty d s p q
  | @insert i a hi ih =>
    rw [biUnion_insert]
    exact (ht i (mem_insert_self _ _)).join (ih fun j hj => ht j (mem_insert_of_mem hj)) h

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
