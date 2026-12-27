import Mettapedia.Combinatorics.WitnessRigidity.TournamentOrderLanguage

/-!
# Laminar blocks admit one common order

The two sides of a comparison are the unions of clusters that separate
the endpoints in each direction. Any numbering of these sets gives a tournament.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
open Finset
open scoped Classical

variable {A : Type*} {T : A → A → Prop} {s : Finset A} {B : A → Prop}
variable {f g : A → ℕ} {a b c p : A}

noncomputable section

def Nested (F : (A → Prop) → Prop) :=
  ∀ B, F B → ∀ D, F D → ∀ a, B a → D a →
    (∀ x, B x → D x) ∨ (∀ x, D x → B x)

variable [Fintype A] {F : (A → Prop) → Prop}

def wing (F : (A → Prop) → Prop) (x y : A) :=
  univ.filter (fun z => z = x ∨ ∃ D, F D ∧ D x ∧ ¬ D y ∧ D z)

theorem mem_wing {x y z : A} :
    z ∈ wing F x y ↔ z = x ∨ ∃ D, F D ∧ D x ∧ ¬ D y ∧ D z := by
  simp only [wing,mem_filter,mem_univ,true_and]

theorem wing_ne (F : (A → Prop) → Prop) (h : a ≠ b) : wing F a b ≠ wing F b a := by
  intro he
  have ha : a ∈ wing F a b := mem_wing.mpr (.inl rfl)
  rw [he] at ha
  obtain ⟨_,_,_,hn,hp⟩ := (mem_wing.mp ha).resolve_left h
  exact hn hp

theorem Nested.outer (h : Nested F) (hb : F B) (na : ¬ B a) (bb : B b) (bc : B c) :
    wing F a b ⊆ wing F a c := by
  intro z hz
  apply mem_wing.mpr
  rcases mem_wing.mp hz with rfl|⟨D,hd,da,nb,dz⟩
  · exact .inl rfl
  · refine .inr ⟨D,hd,da,fun dc => ?_,dz⟩
    exact (h B hb D hd c bc dc).elim (fun k => nb (k b bb)) (fun k => na (k a da))

theorem Nested.inner (h : Nested F) (hb : F B) (na : ¬ B a) (bb : B b) (bc : B c) :
    wing F b a ⊆ wing F c a := by
  intro z hz
  apply mem_wing.mpr
  rcases mem_wing.mp hz with rfl|⟨D,hd,db,nda,dz⟩
  · exact .inr ⟨B,hb,bc,na,bb⟩
  · rcases h B hb D hd b bb db with k|k
    · exact .inr ⟨D,hd,k c bc,nda,dz⟩
    · exact .inr ⟨B,hb,bc,na,k z dz⟩

theorem Nested.order (h : Nested F) : Common F := by
  let e := Fintype.equivFin (Finset A)
  let T (a b : A) := e (wing F a b) < e (wing F b a)
  refine common_iff.mpr ⟨T,⟨fun _ => lt_irrefl _,?_⟩,?_⟩
  · intro x y he
    exact ⟨fun h => h.not_gt,fun h => (le_of_not_gt h).lt_of_ne
      (fun hh => wing_ne F he (e.injective hh))⟩
  · intro B hb x _ nx y _ hy z _ hz
    unfold T
    rw [Subset.antisymm (h.outer hb nx hy hz) (h.outer hb nx hz hy),
      Subset.antisymm (h.inner hb nx hy hz) (h.inner hb nx hz hy)]

end

end Mettapedia.Combinatorics.WitnessRigidity.TournamentOrder
