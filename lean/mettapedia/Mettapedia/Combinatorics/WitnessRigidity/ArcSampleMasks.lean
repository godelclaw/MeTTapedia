import Mettapedia.Combinatorics.WitnessRigidity.IsolationEdges
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScore

/-!
# Vertex masks separating the two sides of the conflict promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


def blank : Bits I := fun _ => false

def inside (x y : Bits I) := ∀ i, y i = true → x i = true

/-- A nonempty mask must contain a violation, and all its vertices
must be selected in the input. -/
def solution (G : I → I → Prop) (x y : Bits I) :=
  y = blank ∨ (¬Legal G y ∧ inside x y)

omit [Fintype I] in
theorem blank_legal (G : I → I → Prop) : Legal G blank := by
  intro i _ _ hi
  cases hi

omit [Fintype I] in
theorem satisfies (G : I → I → Prop) (x : Bits I) : solution G x blank := Or.inl rfl

omit [Fintype I] in
theorem alone (hx : Legal G x) : Alone (solution G x) blank := by
  intro y
  refine ⟨?_,Or.inl⟩
  rintro (he|⟨hy,hs⟩)
  · exact he
  exact False.elim (hy fun i j he hi hj => hx he (hs i hi) (hs j hj))

theorem conflicts_sub (G : I → I → Prop) (h : inside x y) :
    conflicts G y ⊆ conflicts G x := by
  rintro ⟨i,j⟩ hp
  obtain ⟨he,hi,hj⟩ := conflict.mp hp
  exact conflict.mpr ⟨he,h i hi,h j hj⟩

theorem legal_allowed (hx : Legal G x) : Allowed G x := by
  have he : conflicts G x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ hp
    obtain ⟨he,hi,hj⟩ := conflict.mp hp
    exact hx he hi hj
  simp [Allowed,he]

theorem allowed_sub (hx : Allowed G x) (h : solution G x y) : Allowed G y := by
  rcases h with rfl|⟨_,hs⟩
  · exact legal_allowed (blank_legal _)
  exact (Nat.mul_le_mul_left 4 (card_le_card (conflicts_sub G hs))).trans hx

theorem forbidden (hx : ¬Allowed G x) : x ≠ blank ∧ solution G x x := by
  have hn := mt legal_allowed hx
  exact ⟨fun he => hn (he.symm ▸ blank_legal _),Or.inr ⟨hn,fun _ h => h⟩⟩

abbrev Arc (G : I → I → Prop) := ↥(arcs G)

theorem endpoints_ne (e : Arc G) : endpoints e.val ≠ blank :=
  fun he => endpoints_illegal (mem_arcs.mp e.property) (he.symm ▸ blank_legal _)

theorem hit_iff (e : Arc G) :
    solution G x (endpoints e.val) ↔ e.val ∈ conflicts G x := by
  have he := mem_arcs.mp e.property
  have hh : e.val ∈ conflicts G x ↔
      G e.val.1 e.val.2 ∧ x e.val.1 = true ∧ x e.val.2 = true := conflict
  rw [hh]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact False.elim (endpoints_ne e h)
    exact ⟨he,h _ ((endpoints_true _ _).mpr (Or.inl rfl)),
      h _ ((endpoints_true _ _).mpr (Or.inr rfl))⟩
  · rintro ⟨_,hi,hj⟩
    refine Or.inr ⟨endpoints_illegal he,?_⟩
    intro i h
    rcases (endpoints_true _ _).mp h with rfl|rfl <;> assumption

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
