import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesGroups

/-!
# Three finite minima for bounded-size binary tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Balance Circle

variable [Fintype I] {v : ℕ}

def limit (n u : ℕ) := sInf {m | Admissible m n (m*u)}

def pairMinimum (I : Type) (u : ℕ) :=
  sInf {m | ∃ G : Finset (Finset I), CoverTwo G ∧ G.card = m ∧ ∀ S ∈ G, S.card ≤ u}

def arrayMinimum (I : Type) (u : ℕ) :=
  sInf {m | ∃ G : Finset (Finset I), ArrayCovers G 2 ∧ G.card = m ∧ ∀ S ∈ G, S.card ≤ u}

theorem feasible (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    Admissible (limit (Fintype.card I) u) (Fintype.card I) (limit (Fintype.card I) u*u) := by
  apply Nat.sInf_mem (s := {m | Admissible m (Fintype.card I) (m*u)})
  exact ⟨Fintype.card I,1,by omega,Nat.mul_le_mul_left _ (by omega),by simp⟩

theorem pair_min (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    ∃ G : Finset (Finset I), CoverTwo G ∧ G.card = pairMinimum I u ∧ ∀ S ∈ G, S.card ≤ u := by
  obtain ⟨G,hg,_,hw⟩ := grouped hi hu (I := I) (k := 1) (by simp)
  exact Nat.sInf_mem (s := {m | ∃ G : Finset (Finset I), CoverTwo G ∧ G.card = m ∧
    ∀ S ∈ G, S.card ≤ u}) ⟨G.card,G,hg,rfl,hw⟩

theorem array_min (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    ∃ G : Finset (Finset I), ArrayCovers G 2 ∧ G.card = arrayMinimum I u ∧
      ∀ S ∈ G, S.card ≤ u := by
  obtain ⟨G,hg,_,hw⟩ := pair_min hi hu
  obtain ⟨H,he,_,hH⟩ := assemble hi (feasible hi hu) hg hw
  exact Nat.sInf_mem (s := {m | ∃ G : Finset (Finset I), ArrayCovers G 2 ∧ G.card = m ∧
    ∀ S ∈ G, S.card ≤ u}) ⟨H.card,H,he,rfl,hH⟩

omit [Fintype I] in
theorem ArrayCovers.at_least (h : ArrayCovers G 2) (hw : ∀ S ∈ G, S.card ≤ u) :
    arrayMinimum I u ≤ G.card :=
  Nat.sInf_le (show G.card ∈ {m | ∃ H : Finset (Finset I), ArrayCovers H 2 ∧
    H.card = m ∧ ∀ S ∈ H, S.card ≤ u} from ⟨G,h,rfl,hw⟩)

theorem sandwich (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    max (pairMinimum I u) (limit (Fintype.card I) u) ≤ arrayMinimum I u ∧
    arrayMinimum I u ≤ limit (Fintype.card I) u + pairMinimum I u + 1 := by
  obtain ⟨G,hg,he,hw⟩ := array_min hi hu
  constructor
  · rw [← he]
    apply max_le
    · unfold pairMinimum
      exact Nat.sInf_le ⟨G,hg.pair_cover,rfl,hw⟩
    unfold limit
    exact Nat.sInf_le (hg.threshold (by omega) hw)
  obtain ⟨P,hp,hc,hP⟩ := pair_min hi hu
  obtain ⟨T,ht,hr,hT⟩ := assemble hi (feasible hi hu) hp hP
  rw [← hc]
  exact (ht.at_least hT).trans hr

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
