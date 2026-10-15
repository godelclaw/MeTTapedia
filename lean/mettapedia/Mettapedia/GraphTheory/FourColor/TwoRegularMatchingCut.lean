import Mettapedia.GraphTheory.FourColor.DegreeOneBoundaryMatching

/-! # Cutting actual matching edges out of a two-regular graph

Remove one supported matching edge at each specified boundary vertex.
Those vertices acquire degree one and all other vertices keep degree two.
The endpoint-count theorem then supplies the exact outside matching.
-/

namespace Mettapedia.GraphTheory.FourColor.TwoRegularMatchingCut

open SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
  (G : SimpleGraph V) [DecidableRel G.Adj] (port : P → V) (localMate : P → P)

set_option backward.isDefEq.respectTransparency false

def Removed (x y : V) : Prop :=
  ∃ p, (x = port p ∧ y = port (localMate p)) ∨ (y = port p ∧ x = port (localMate p))

instance (x y : V) : Decidable (Removed port localMate x y) := by
  dsimp [Removed]
  infer_instance

omit [Fintype V] [DecidableEq V] [Fintype P] in
theorem removed_symm (x y : V) : Removed port localMate x y ↔ Removed port localMate y x := by
  constructor <;> rintro ⟨p,h⟩ <;> exact ⟨p,h.symm⟩

def cut : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Removed port localMate x y
  symm := ⟨by intro x y h; exact ⟨h.1.symm,fun h' => h.2 ((removed_symm port localMate y x).mp h')⟩⟩
  loopless := ⟨by intro x h; exact h.1.ne rfl⟩

instance : DecidableRel (cut G port localMate).Adj := by dsimp [cut]; infer_instance

omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableRel G.Adj] in
theorem cut_le : cut G port localMate ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] [Fintype P] in
theorem removed_at_port (injective : Function.Injective port)
    (involutive : Function.Involutive localMate) (p : P) (y : V) :
    Removed port localMate (port p) y ↔ y = port (localMate p) := by
  constructor
  · rintro ⟨q,h⟩
    rcases h with ⟨eq,hy⟩ | ⟨hy,eq⟩
    · have same := injective eq
      simpa only [same] using hy
    · have same := injective eq
      have back : localMate p = q := by rw [same,involutive q]
      simpa only [back] using hy
  · intro h
    exact ⟨p,Or.inl ⟨rfl,h⟩⟩

theorem degree_at_port (injective : Function.Injective port)
    (involutive : Function.Involutive localMate)
    (supported : ∀ p, G.Adj (port p) (port (localMate p)))
    (regular : ∀ v, G.degree v = 2) (p : P) : (cut G port localMate).degree (port p) = 1 := by
  have neighbors : (cut G port localMate).neighborFinset (port p) =
      (G.neighborFinset (port p)).erase (port (localMate p)) := by
    ext y
    simp only [mem_neighborFinset,cut,Finset.mem_erase,
      removed_at_port port localMate injective involutive]
    tauto
  rw [← card_neighborFinset_eq_degree,neighbors,
    Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (supported p)),
    card_neighborFinset_eq_degree,regular]

theorem degree_off_ports (v : V) (off : ¬ ∃ p, port p = v) :
    (cut G port localMate).degree v = G.degree v := by
  have neighbors : (cut G port localMate).neighborFinset v = G.neighborFinset v := by
    ext y
    simp only [mem_neighborFinset,cut]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h,?_⟩
      rintro ⟨p,hp⟩
      rcases hp with hp | hp
      · exact off ⟨p,hp.1.symm⟩
      · exact off ⟨localMate p,hp.2.symm⟩
  rw [← card_neighborFinset_eq_degree,neighbors,card_neighborFinset_eq_degree]

theorem cut_degrees (injective : Function.Injective port)
    (involutive : Function.Involutive localMate)
    (supported : ∀ p, G.Adj (port p) (port (localMate p)))
    (regular : ∀ v, G.degree v = 2) (v : V) :
    (cut G port localMate).degree v = 1 ∨ (cut G port localMate).degree v = 2 := by
  classical
  by_cases hv : ∃ p, port p = v
  · obtain ⟨p,rfl⟩ := hv
    exact Or.inl (degree_at_port G port localMate injective involutive supported regular p)
  · exact Or.inr ((degree_off_ports G port localMate v hv).trans (regular v))

theorem cut_endpoints (injective : Function.Injective port)
    (involutive : Function.Involutive localMate)
    (supported : ∀ p, G.Adj (port p) (port (localMate p)))
    (regular : ∀ v, G.degree v = 2) (v : V) :
    (cut G port localMate).degree v = 1 ↔ ∃ p, port p = v := by
  constructor
  · intro h
    by_contra off
    rw [degree_off_ports G port localMate v off,regular] at h
    contradiction
  · rintro ⟨p,rfl⟩
    exact degree_at_port G port localMate injective involutive supported regular p

end Mettapedia.GraphTheory.FourColor.TwoRegularMatchingCut
