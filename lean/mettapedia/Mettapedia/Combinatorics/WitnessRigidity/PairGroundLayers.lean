import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mettapedia.Combinatorics.WitnessRigidity.PairGroundExceptional

/-!
# Extending subsets away from exceptional rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def layer (G : Finset (Finset I)) (S : Finset I) (k : ℕ) :=
  ((core G).powersetCard k).filter fun X => ¬ X ⊆ S ∧ ∃ A ∈ G, X ⊆ A

theorem mem_layer : X ∈ layer G S k ↔
    X.card = k ∧ ¬ X ⊆ S ∧ ∃ A ∈ G, X ⊆ A := by
  rw [layer,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨hc,hn,A,ha,hs⟩ =>
    ⟨⟨hs.trans (in_core ha),hc⟩,hn,A,ha,hs⟩⟩

theorem Rows.top (h : Rows G C t D) (S : Finset I) : layer G S t ⊆ G := by
  intro X hx
  obtain ⟨hc,_,A,ha,hs⟩ := mem_layer.mp hx
  rwa [eq_of_subset_of_card_le hs ((h.size A ha).le.trans hc.ge)]

theorem base_layer (G : Finset (Finset I)) (S : Finset I) :
    (core G \ S).card ≤ (layer G S 1).card := by
  refine card_le_card_of_injOn (fun i => {i}) ?_ (by intro i _ j _ he; simpa using he)
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨A,ha,hs⟩ := mem_core.mp hi
  exact mem_layer.mpr ⟨card_singleton _,by simpa,_,ha,singleton_subset_iff.mpr hs⟩

theorem Rows.more (h : Rows G C t D) (hs : core (bad G C b) ⊆ S)
    (hk : k < t) (hx : X ∈ layer G S k) :
    b ≤ ((layer G S (k+1)).bipartiteAbove (· ⊆ ·) X).card := by
  obtain ⟨hc,hn,A,ha,hu⟩ := mem_layer.mp hx
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ A ⊆ X by
    intro he
    have := (h.size _ ha).ge.trans ((card_le_card he).trans hc.le)
    omega)
  have he : A ∉ bad G C b := fun he => hn (hu.trans ((in_core he).trans hs))
  have hn' (i) (hi : i ∈ choices G C A x) : i ∉ X :=
    fun hu' => disjoint_left.mp (h.disj _ ha) (hu hu') (mem_choices.mp hi).1
  refine (enough ha he hx).trans (card_le_card_of_injOn (fun i => insert i X) ?_ ?_)
  · intro i hi
    have hx'' : X ⊆ A.erase x := fun j hj => mem_erase.mpr
      ⟨fun he => hx' (he ▸ hj),hu hj⟩
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨?_,?_,_,(mem_choices.mp hi).2,
      insert_subset_insert i hx''⟩,subset_insert _ _⟩
    · rw [card_insert_of_notMem (hn' _ hi),hc]
    exact fun hh => hn ((subset_insert _ _).trans hh)
  intro i hi j _ he
  change insert i X = insert j X at he
  exact (mem_insert.mp (show i ∈ insert j X by rw [← he]; simp)).resolve_right (hn' _ hi)

theorem Rows.grow (h : Rows G C t D) (hs : core (bad G C b) ⊆ S)
    (hk : k < t) :
    (layer G S k).card * b ≤ (layer G S (k+1)).card * (k+1) := by
  apply card_mul_le_card_mul (· ⊆ ·) (fun _ => h.more hs hk)
  intro X hx
  have hc := (mem_layer.mp hx).1
  have hu : (layer G S k).bipartiteBelow (· ⊆ ·) X ⊆ X.powersetCard k := by
    intro A ha
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨hs,(mem_layer.mp ha).1⟩
  refine (card_le_card hu).trans ?_
  rw [card_powersetCard,hc,Nat.choose_succ_self_right]

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
