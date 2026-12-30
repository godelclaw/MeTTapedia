import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveOptions

/-!
# Promise-relative read-once lower bounds with linearly many parity checks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I A B : Type} [Fintype I] [AddCancelCommMonoid B] {G : I → I → Prop}
variable {side : I → Bool} {v : A → I → B} {a : A → B} {l h q b : ℕ}
variable {Q : A → Type} {P : ∀ j, Machine I (Q j)}

/-- Each label can set its own test, target and machine. Soundness and the
read-once condition are imposed only on its own cell. -/
def Resistant (G : I → I → Prop) (h l : ℕ) :=
  ∀ (A B : Type) [Fintype A] [AddCancelCommMonoid B]
    (v : A → I → B) (a : A → B) (Q : A → Type) [∀ j, Fintype (Q j)]
    (P : ∀ j, Machine I (Q j)), Fintype.card A ≤ 2^h → (∀ j, Light (v j) h) →
    Covers G (fun j => cell (v j) (a j)) (fun j => Wins (P j)) →
    (∀ j, On (P j) (cell (v j) (a j))) → ∃ j, 2^l < Fintype.card (Q j)

theorem Resistant.bits (hr : Resistant G h l) [Fintype A] [∀ j, Fintype (Q j)]
    {v : A → I → Fin h → ZMod 2} {a : A → Fin h → ZMod 2}
    (hk : Fintype.card A ≤ 2^h)
    (hc : Covers G (fun j => cell (v j) (a j)) (fun j => Wins (P j)))
    (hp : ∀ j, On (P j) (cell (v j) (a j))) :
    ∃ j, 2^l < Fintype.card (Q j) :=
  hr _ _ v a Q P hk (fun j => Light.bits (v j)) hc hp

theorem resistant {D : ℕ} (hd : 0 < D) (hn : 12*D*D ≤ Fintype.card I)
    (hg : Hard G side (Fintype.card I / D)) (hs : ∀ i j, G i j → G j i) (ha : Across G side) :
    Resistant G (Fintype.card I / divisor D) (Fintype.card I / D) := by
  intro A B _ _ v a Q _ P hk hv hc hp
  exact lower hd hn (Nat.div_mul_le_self _ _) hg hs ha hc hp
    (fun j => (hv j).compile (hp j)) (fun j => small _ _ (hv j).bound) hk

theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop),
        (∀ i j, G i j → G j i) ∧ Across G SkipHosts.color ∧
        (∀ i, (nb G i).card ≤ 100) ∧
        Resistant G ((m+m)/divisor D) ((m+m)/D) := by
  obtain ⟨D,_,hd,_,m₀,hm₀,h⟩ := ResidualMemory.all_large
  refine ⟨D,hd,m₀+12*D*D,by omega,?_⟩
  intro m hm
  obtain ⟨G,hs,ha,hk,_,hg⟩ := h m (by omega)
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  rw [← he] at hg
  exact ⟨G,hs,ha,hk,by rw [← he]; exact resistant hd (by omega) hg hs ha⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
