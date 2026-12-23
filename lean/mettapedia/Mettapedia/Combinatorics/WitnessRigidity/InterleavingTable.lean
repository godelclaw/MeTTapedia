import Mettapedia.Combinatorics.WitnessRigidity.InterleavingUnion

/-!
# Realizing arbitrary finite-row interaction tables inside one local majority profile
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
variable {n : ℕ}
theorem majority_dual (p : Fin 3 → Prop) : (¬majority (fun x => ¬p x)) ↔ majority p := by
  constructor
  · intro hn a
    by_contra he
    apply hn
    intro b
    have hex : ∀ a b : Fin 3, ∃ t, t ≠ a ∧ t ≠ b := by decide
    obtain ⟨t,ha,hb⟩ := hex a b
    exact ⟨t,hb,fun h => he ⟨t,ha,h⟩⟩
  intro hp hn
  obtain ⟨a,_,ha⟩ := hp 0
  obtain ⟨b,hb,hb'⟩ := hp a
  have hex : ∀ a b : Fin 3, ∃ t, t ≠ a ∧ t ≠ b := by decide
  obtain ⟨t,ht,ht'⟩ := hex b a
  obtain ⟨c,hc,hc'⟩ := hn t
  exact hc' ((third_color b a t hb ht ht' c hc).elim
    (fun h => h.symm ▸ hb') (fun h => h.symm ▸ ha))

def probe (i : Fin n) := (piece i.succ).dual

def marked (s : Set (Fin n)) : Set (Fin (n+1)) :=
  insert 0 (Fin.succ '' s)

def offer (s : Set (Fin n)) := menu (marked s) ⟨0,Or.inl rfl⟩

theorem probe_score (i : Fin n) (p : Fin 3 → Prop) :
    (probe i).guarantees p ↔ majority p := by
  rw [probe,dual_force,score,majority_dual]

theorem offer_score (s : Set (Fin n)) (p : Fin 3 → Prop) :
    (offer s).guarantees p ↔ majority p := menu_score _ _ _

theorem test (i : Fin n) (s : Set (Fin n)) :
    Joint Eq (probe i) (offer s) ↔ i ∈ s := by
  refine (membership (marked s) ⟨0,Or.inl rfl⟩ i.succ).trans ?_
  simp [marked]

theorem arbitrary {Y : Type*} (P : Fin n → Y → Prop) :
    ∃ (g : Fin n → Tree (Fin 3)) (h : Y → Tree (Fin 3)),
      (∀ i p, (g i).guarantees p ↔ majority p) ∧
      (∀ j p, (h j).guarantees p ↔ majority p) ∧
      (∀ i j, Joint Eq (g i) (h j) ↔ P i j) :=
  ⟨probe,fun j => offer {i | P i j},probe_score,fun _ => offer_score _,fun i _ => test i _⟩

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
