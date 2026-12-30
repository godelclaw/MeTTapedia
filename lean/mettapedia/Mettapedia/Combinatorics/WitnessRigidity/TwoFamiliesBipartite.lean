import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesFree

/-!
# Sharpness for two zeros by complete bipartite graphs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

theorem colored {P : I → J} (hg : ∀ B ∈ G, Set.InjOn P B)
    (hp : ∀ i, P i ∈ L) (hl : L.card = b) (hb : 2 ≤ b) : Free G b := by
  intro S hs hk
  have hi : Set.InjOn P S := by
    intro i hi j hj he
    have hu : ({i,j} : Finset I) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
    have hc : ({i,j} : Finset I).card ≤ b := by
      have := card_insert_le i ({j} : Finset I)
      simp only [card_singleton] at this
      omega
    obtain ⟨B,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hu hc (by omega)
    exact hg B (hk (mem_powersetCard.mpr ⟨h₂,h₃⟩))
      (h₁ (mem_insert_self ..)) (h₁ (mem_insert_of_mem (mem_singleton_self _))) he
  have hh : S.image P ⊆ L := image_subset_iff.mpr fun _ _ => hp _
  have := card_le_card hh
  rw [card_image_of_injOn hi] at this
  omega

def edge (p : Fin m × Fin n) : Finset (Fin m ⊕ Fin n) := {.inl p.1,.inr p.2}

def bipartite (m n : ℕ) : Finset (Finset (Fin m ⊕ Fin n)) := univ.image edge

theorem bipartite_card (m n : ℕ) : (bipartite m n).card = m*n := by
  have hi : Function.Injective (edge (m := m) (n := n)) := by
    intro p q he
    have hu : Sum.inl p.1 ∈ edge q := he ▸ mem_insert_self ..
    have hv : Sum.inr p.2 ∈ edge q := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [edge] at hu hv
    exact Prod.ext hu hv
  rw [bipartite,card_image_of_injective _ hi]
  simp

theorem bipartite_size {B : Finset (Fin m ⊕ Fin n)} (h : B ∈ bipartite m n) :
    B ⊆ univ ∧ B.card = 2 := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  simp [edge]

theorem bipartite_free (m n : ℕ) : Free (bipartite m n) 2 := by
  apply colored (P := Sum.isLeft) (fun _ _ => ?_) (fun _ => mem_univ _) (by simp) le_rfl
  rename_i h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  intro i hi j hj he
  simp only [edge,mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem balanced (n : ℕ) : (n/2)*((n+1)/2) = n^2/4 := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · rw [show (n+1)/2=n/2 by omega,show n^2 = 4*((n/2)*(n/2)) by nlinarith]
    omega
  rw [show (n+1)/2=n/2+1 by omega,show n^2 = 4*((n/2)*(n/2+1))+1 by nlinarith]
  omega

theorem two_optimal (a r : ℕ) :
    (∀ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card ≤ a) →
      ∃ H : Finset (Finset I), H.card ≤ r ∧ Agrees G H 2) ↔ (a+2)^2/4 ≤ r := by
  constructor
  · intro h
    let m := (a+2)/2
    let n := (a+2+1)/2
    let U : Finset (Fin m ⊕ Fin n) := univ
    have hu : U.card = a+2 := by simp [U,m,n]; omega
    obtain ⟨H,hh,he⟩ := h _ (terms U (bipartite m n)) fun _ h' =>
      (terms_width hu (fun _ => bipartite_size) h').le
    have hl := ((bipartite_free m n).lower (fun _ => bipartite_size) he).trans hh
    rwa [bipartite_card,show m*n = (a+2)^2/4 from balanced _] at hl
  intro hr I G h
  obtain ⟨H,hc,he,_⟩ := two_upper h
  exact ⟨_,hc.trans hr,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
