import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureCell

/-!
# Every correct affine observation distinguishes all nonsingleton prefix records
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {Z J : Type*} [Fintype J] {n d : ℕ}

def Solves (C : Cells I Z J) :=
  ∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → C.tag x = C.tag y → Allowed x → Allowed y

theorem collapse {C : Cells (Fin n) Z J} (h : Solves C)
    {p q : Equiv.Perm (Fin n)} (he : C.tag (corner p) = C.tag (corner q)) :
    shapes (ranked p) = shapes (ranked q) := by
  obtain ⟨u,hu,hp,hg⟩ := C.extend_tag (corner_pos p) (corner_pos q) he
  exact same_record hu (h _ _ (corner_pos p) hp hg.symm (corner_allowed p))

theorem originates {X : Type*} [Fintype X] (B : X → (I → ℝ) → Prop)
    (s : ↥(records B univ)) : ∃ x, shapes (B x) = s.val := by
  obtain ⟨x,_,he⟩ := mem_image.mp s.property
  exact ⟨x,he⟩

theorem transcripts [Fintype Z] {C : Cells (Fin n) Z J} (h : Solves C) :
    (labels n).card ≤ Fintype.card Z := by
  have hh (s : ↥(labels n)) : ∃ p : Equiv.Perm (Fin n), shapes (ranked p) = s.val := by
    exact originates ranked s
  choose p hp using hh
  have hi : Function.Injective (fun s => C.tag (corner (p s))) := by
    intro s t he
    exact Subtype.ext ((hp s).symm.trans ((collapse h he).trans (hp t)))
  simpa using Fintype.card_le_of_injective _ hi

theorem affine_lower {C : Cells (Fin (n+2)) (Fin d → Fin 3) (Fin d)}
    (h : Solves C) : (n+2).factorial / 2 ≤ 3 ^ d := by
  have ht := transcripts h
  simpa [number,Fintype.card_fun] using ht

/-- A fixed-length adaptive procedure records the sign of each affine query.
It may choose every query from the entire earlier transcript. -/
structure Protocol (I : Type*) (d : ℕ) where
  tag : (I → ℝ) → Fin d → Fin 3
  probe : (Fin d → Fin 3) → Fin d → (I → ℝ) → ℝ
  causal : ∀ t u i, (∀ j, j < i → t j = u j) → probe t i = probe u i
  affine : ∀ t j x y v, probe t j (extend x y v) =
    probe t j x + v * (probe t j x - probe t j y)
  run : ∀ x j, sign (probe (tag x) j x) = tag x j

omit [Fintype I] in
theorem Protocol.forced (P : Protocol I d) (x : I → ℝ) (t : Fin d → Fin 3)
    (h : ∀ i, sign (P.probe t i x) = t i) : P.tag x = t := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← P.run, P.causal (P.tag x) t i ih, h]

def Protocol.cells (P : Protocol I d) : Cells I (Fin d → Fin 3) (Fin d) where
  tag := P.tag
  probe := P.probe
  read := id
  affine := P.affine
  exact_tag := by
    intro t x _
    constructor
    · rintro rfl
      exact P.run x
    exact P.forced x t

theorem protocol_lower (P : Protocol (Fin (n+2)) d)
    (output : (Fin d → Fin 3) → Prop)
    (h : ∀ x, (∀ i, 0 < x i) → (output (P.tag x) ↔ Allowed x)) :
    (n+2).factorial / 2 ≤ 3 ^ d := by
  apply affine_lower (C := P.cells)
  intro x y hx hy he ha
  change P.tag x = P.tag y at he
  apply (h y hy).mp
  rw [← he]
  exact (h x hx).mpr ha

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
