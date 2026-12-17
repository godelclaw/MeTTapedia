import Mettapedia.Combinatorics.WitnessRigidity.PairReadExact

/-!
# Recovering three signs with two adaptive linear probes

Their sum tells whether they agree. In the equal case read the last
one. Otherwise take a difference to identify the exceptional index.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

open Circuit
variable {X J : Type*} {V : Set (X → F)} {S : Set X}

def total (x : Fin 3 → F) := x 0 + x 1 + x 2

def detail (a : F) (x : Fin 3 → F) := if a = 0 then x 2 else x 1 - x 2

def sign3 (a b c : Bool) : Fin 3 → F :=
  ![if a then 1 else -1, if b then 1 else -1, if c then 1 else -1]

theorem decodable : ∀ a b c d e f : Bool,
    total (sign3 a b c) = total (sign3 d e f) →
    detail (total (sign3 a b c)) (sign3 a b c) =
      detail (total (sign3 d e f)) (sign3 d e f) →
    a = d ∧ b = e ∧ c = f := by decide

theorem injective {u v : Fin 3 → F}
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (p : total u = total v) (q : detail (total u) u = detail (total v) v) : u = v := by
  have rep (t : Fin 3 → F) (w : ∀ i, t i = 1 ∨ t i = -1) :
      ∃ a b c, t = sign3 a b c := by
    refine ⟨decide (t 0 = 1),decide (t 1 = 1),decide (t 2 = 1),?_⟩
    funext j
    fin_cases j <;> simp [sign3] <;> split <;> grind
  obtain ⟨a,b,c,rfl⟩ := rep u hu
  obtain ⟨d,e,f,rfl⟩ := rep v hv
  obtain ⟨rfl,rfl,rfl⟩ := decodable _ _ _ _ _ _ p q
  rfl

theorem first_low {u : X → Fin 3 → F} (h : ∀ j, (fun x => u x j) ∈ power V 1) :
    (fun x => total (u x)) ∈ power V 1 :=
  (power V 1).add_mem ((power V 1).add_mem (h 0) (h 1)) (h 2)

theorem second_low {u : X → Fin 3 → F} (h : ∀ j, (fun x => u x j) ∈ power V 1)
    (a : F) : (fun x => detail a (u x)) ∈ power V 1 := by
  unfold detail
  by_cases e : a = 0
  · simpa [e] using h 2
  simp only [e,↓reduceIte]
  exact (power V 1).sub_mem (h 1) (h 2)

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
