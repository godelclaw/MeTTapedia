import Mettapedia.Combinatorics.WitnessRigidity.InterleavingIndices

/-!
# Every positive pair has the same local tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
def majority (p : Fin 3 → Prop) := ∀ a, ∃ b, b ≠ a ∧ p b

theorem third_color : ∀ a b t : Fin 3, a ≠ b → t ≠ a → t ≠ b →
    ∀ c, c ≠ t → c = a ∨ c = b := by decide

theorem majority_wins {p : Fin 3 → Prop} (hp : majority p) (a : Fin 3) (i : ℕ) :
    (level (i+1) a).guarantees p := by
  obtain ⟨b,hb,hb'⟩ := hp 0
  obtain ⟨c,hc,hc'⟩ := hp b
  have hex : ∀ a b : Fin 3, ∃ t, t ≠ a ∧ t ≠ b := by decide
  obtain ⟨t,ht,ht'⟩ := hex c b
  apply Tree.weaken _ _ (two a t i)
  intro z hz
  exact (third_color c b t hc ht ht' z hz).elim (fun h => h.symm ▸ hc') (fun h => h.symm ▸ hb')

variable {n : ℕ}

def piece (i : Fin n) : Tree (Fin 3) :=
  both (level (i.val+1) 0) (level (n-i.val-1+1) 1)

theorem score (p : Fin 3 → Prop) (i : Fin n) :
    (piece i).guarantees p ↔ majority p := by
  rw [piece,both_win]
  refine ⟨fun h a => ?_,fun hp => ⟨majority_wins hp _ _,majority_wins hp _ _⟩⟩
  by_contra hn
  have hh : ∀ c, p c → c = a := fun c hc => Classical.byContradiction fun he => hn ⟨c,he,hc⟩
  have hl := (one 0 a _).mp (Tree.weaken _ hh h.1)
  have hr := (one 1 a _).mp (Tree.weaken _ hh h.2)
  exact (by decide : (0 : Fin 3) ≠ 1) (hl.trans hr.symm)

theorem separate (i j : Fin n) (h : piece i ≤ piece j) : i = j := by
  have he := compare_indices (i := i.val+1) (j := n-i.val-1+1)
    (m := j.val+1) (n := n-j.val-1+1) (show (0 : Fin 3) ≠ 1 by decide) h
  omega

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
