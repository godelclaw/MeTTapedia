import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceFirst
import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceGrowth

/-!
# Many disjoint sets of repeated variables in small Boolean representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

variable {c r b : ℕ}

def Escapes (f : MvPolynomial V R) (k r b : ℕ) :=
  ∀ u : Finset V, u.card ≤ b →
    ∃ d ∈ f.support, d.support.card ≤ k ∧ r < (repeats d \ u).card

def Packed (f : MvPolynomial V R) (k r n : ℕ) :=
  ∃ A : Finset (Finset V), A.card = n ∧ A.card * (r+1) = (A.biUnion id).card ∧
    ∀ t ∈ A, t.card = r+1 ∧ footprint k f t

omit [Fintype V] in
theorem Escapes.pack (h : Escapes f k r b) (hs : n*(r+1) ≤ b+r+1) :
    Packed f k r n := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A,ha,hU,hh⟩ := ih (by omega)
    let u := A.biUnion id
    have hu : u.card ≤ b := by rw [← hU,ha]; omega
    obtain ⟨d,hd,hk,hr⟩ := h u hu
    obtain ⟨t,_,ht,hc⟩ := exists_subsuperset_card_eq
      (empty_subset (repeats d \ u)) (by simp : (∅ : Finset V).card ≤ r+1) hr
    have hp : Disjoint t u := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (ht h₁)).2 h₂
    have hn : t ∉ A := by
      intro hm
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < t.card)
      exact disjoint_left.mp hp hi (mem_biUnion.mpr ⟨t,hm,hi⟩)
    refine ⟨insert t A,by rw [card_insert_of_notMem hn,ha],?_,?_⟩
    · rw [card_insert_of_notMem hn,Nat.succ_mul,biUnion_insert,id_eq,
        card_union_of_disjoint hp,hc,hU,add_comm]
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨hc,d,hd,hk,ht.trans sdiff_subset⟩
    exact hh s hs

theorem escapes_of_floor (f : MvPolynomial V R) (hm : 16 ≤ m)
    (hv : Fintype.card V = m*m) (hn : n ≤ m^c)
    (hl : ∀ F, Lower F → Covers F m f → m^(4*r+c+4) < price F m n) :
    Escapes f m r (r*Nat.log 2 m) := by
  intro u hu
  by_contra! h
  have hh : Covers (extend (radius r) u) m f := h
  have h₁ := (bill_extend (radius r) u).trans (Nat.mul_le_mul_right _ (bill_radius _))
  rw [hv] at h₁
  have h₂ : price (extend (radius r) u) m n ≤ budget (m*m) m n r u.card :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _)
  exact not_lt_of_ge (h₂.trans (budget_bound hm hn hu))
    (hl _ (lower_extend (lower_radius _) _) hh)

theorem cycle_escapes (h : Agrees P) (hc : Cost P n)
    (hm : 16 ≤ Fintype.card V) (hn : n ≤ Fintype.card V ^ c)
    (hl : ¬ Cost (hamiltonian V R) (Fintype.card V ^ (4*r+c+4))) :
    Escapes P (Fintype.card V) r (r*Nat.log 2 (Fintype.card V)) := by
  apply escapes_of_floor P hm (Fintype.card_prod (α := V) (β := V)) hn
  intro F hf hh
  exact lt_of_not_ge (fun he => hl (Make.more (to_cycle h hc hf hh) he))

theorem perm_escapes (h : Correct P) (hc : Cost P n)
    (hm : 16 ≤ Fintype.card V) (hn : n ≤ Fintype.card V ^ c)
    (hl : ¬ Cost (permanent V R) (Fintype.card V ^ (4*r+c+4))) :
    Escapes P (Fintype.card V) r (r*Nat.log 2 (Fintype.card V)) := by
  apply escapes_of_floor P hm (Fintype.card_prod (α := V) (β := V)) hn
  intro F hf hh
  exact lt_of_not_ge (fun he => hl (Make.more (to_permanent h hc hf hh) he))

omit [Fintype V] in
theorem Escapes.half (h : Escapes f k r (r*b)) (hr : 0 < r) :
    Packed f k r (b/2+1) := by
  apply h.pack
  rw [Nat.succ_mul]
  have hh : b/2*(r+1) ≤ r*b := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (show r+1 ≤ r*2 by omega)).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
