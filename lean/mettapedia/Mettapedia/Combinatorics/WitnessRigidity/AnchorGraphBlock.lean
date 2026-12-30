import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphCover

/-!
# What an anchored filter prevents an index from disclosing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw SkipLoad SkipEdge SkipTrace RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {n : ℕ} {s : Slots I I n} {G : I → I → Prop}
variable {x : Bits I} {d y : I → Bits A}

variable {K V : Type*} {e : (I → Bits A) → V} {F : K → Finset V}

theorem solo (hs : Listing s G) (hp : Legal G x) (e : (I → Bits A) → V)
    (d : I → Bits A) : Isolation.Alone (modelsAt (At s x) e d) (e d) := by
  intro v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact congrArg e (hs.locality.legal d x z hp hz)
  rintro rfl
  exact ⟨_,center s x d,rfl⟩

def Shared (s : Slots I I n) (p x : Bits I) (e : (I → Bits A) → V)
    (F : K → Finset V) (d : I → Bits A) :=
  ∃ k, Isolation.Success (modelsAt (At s p) e d) F k ∧
       Isolation.Success (modelsAt (At s x) e d) F k

theorem shared_iff {p : Bits I} (hs : Listing s G) (hp : Legal G p) :
    (∀ d, Shared s p x e F d) ↔ Anchors (At s x) e F := by
  unfold Shared Anchors
  simp_rw [Isolation.alone_success (solo hs hp _ _)]

theorem augment {X J : Type*} {B : X → V → Prop} (F : K → Finset V)
    (L : J → Finset V) (hv : Isolation.Valid B L) :
    Isolation.Valid B (Sum.elim F L) := by
  intro x hx
  obtain ⟨j,hj⟩ := hv x hx
  exact ⟨Sum.inr j,hj⟩

theorem obstruction [Fintype I] [Fintype A] {S : Finset I} (h : Covers G x S)
    (hs : Listing s G) (he : Function.Injective e)
    {X J : Type*} {B : X → V → Prop} {L : J → Finset V} (hv : Isolation.Valid B L) :
    ∃ U : ((S → Bits A) ⊕ J) → Finset V, Isolation.Valid B U ∧
      ∀ p, Legal G p → ∀ d, Shared s p x e U d := by
  obtain ⟨F,hF⟩ := h.upper hs he
  refine ⟨_,augment F L hv,?_⟩
  intro p hp d
  obtain ⟨k,hk,hk'⟩ := (shared_iff hs hp).mpr hF d
  exact ⟨Sum.inl k,hk,hk'⟩

theorem exposes [Fintype I] [Fintype A] [Fintype K] (hs : Listing s G)
    (he : Function.Injective e) (F : K → Finset V)
    (hk : Fintype.card K < largest (neighborBit G) x ^ Fintype.card A) :
    ∃ d, ∀ p, Legal G p → ¬ Shared s p x e F d := by
  have hn : ¬ Anchors (At s x) e F := fun h => hk.not_ge (graph_lower hs h he)
  unfold Anchors at hn
  obtain ⟨d,hd⟩ := not_forall.mp hn
  refine ⟨d,fun p hp hh => hd ?_⟩
  obtain ⟨k,ha,hk⟩ := hh
  exact ⟨k,(Isolation.alone_success (solo hs hp _ _) F k).mp ha,hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
