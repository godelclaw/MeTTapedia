import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision

/-!
# Decoding only the two sides of a promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J Q A : Type*} {M : Machine J Q} {p : Wiring I J}
variable {ok : Bits I → A → Prop} {out : Q → A} {yes : A → Prop}
variable {P U : Bits I → Prop} {r b : ℕ}

/-- The positive set must be accepted. Any acceptance must belong to the
outer set. Inside the difference even two successful indices of a single
input may legitimately decode to different bits. -/
def Separates (ok : Bits I → A → Prop) (yes : A → Prop) (P U : Bits I → Prop) :=
  ∀ x a, ok x a → (P x → yes a) ∧ (yes a → U x)

theorem separates_iff (ok : Bits I → A → Prop) (P U : Bits I → Prop) :
    (∃ yes, Separates ok yes P U) ↔
      ∀ x y a, ok x a → ok y a → P x → U y := by
  constructor
  · rintro ⟨yes,h⟩ x y a hx hy hp
    exact (h y a hy).2 ((h x a hx).1 hp)
  · intro h
    refine ⟨fun a => ∃ x, ok x a ∧ P x,?_⟩
    intro x a hx
    exact ⟨fun hp => ⟨x,hx,hp⟩,fun ⟨y,hy,hp⟩ => h y x a hy hx hp⟩

theorem exact_iff : Separates ok yes P P ↔ Decodes ok yes P := by
  constructor
  · exact fun h x a ha => ⟨(h x a ha).2,(h x a ha).1⟩
  · exact fun h x a ha => ⟨(h x a ha).mpr,(h x a ha).mp⟩

variable [Fintype Q]

def Between (N : Machine I Q) (P U : Bits I → Prop) (r : ℕ) :=
  (∀ x t, accept N (run N x N.start t) → U x) ∧
  ∀ x, P x → Within N x N.start r

theorem transfer (hd : Separates ok yes P U)
    (hs : ∀ x, ¬ U x → ∀ l z, Halt M (p.bit x) M.start l z → ok x (out z))
    (ht : ∀ x, P x → ∃ l z, Halt M (p.bit x) M.start l z ∧ ok x (out z) ∧
      Wiring.repeats l + p.duplicates l.toFinset ≤ r + Wiring.repeats (p.silent l)) :
    Between (p.pull (relabel M (yes ∘ out))) P U r := by
  constructor
  · intro x t ha
    by_contra hn
    have hw : Within (p.pull (relabel M (yes ∘ out))) x M.start t :=
      ⟨t,ha,Nat.le_add_left _ _⟩
    obtain ⟨l,z,h,hz,_⟩ := Wiring.cost_iff.mp hw
    exact hn ((hd x _ (hs x hn l z (Halt.relabel_iff.mp h))).2 hz)
  · intro x hx
    obtain ⟨l,z,h,hz,hr⟩ := ht x hx
    exact Wiring.cost_iff.mpr ⟨l,z,Halt.relabel_iff.mpr h,(hd x _ hz).1 hx,hr⟩

theorem selector [Fintype J] (hd : Separates ok yes P U)
    (hs : ∀ x, P x ∨ ¬ U x → Selects M out (p.bit x) (ok x) b)
    (hr : b + p.duplicates univ ≤ r) :
    Between (p.pull (relabel M (yes ∘ out))) P U r := by
  apply transfer hd
  · intro x hn l z h
    obtain ⟨l',z',h',hz',_⟩ := hs x (.inr hn)
    obtain ⟨_,rfl⟩ := h.unique h'
    exact hz'
  · intro x hx
    obtain ⟨l,z,h,hz,hb⟩ := hs x (.inl hx)
    exact ⟨l,z,h,hz,((Nat.add_le_add hb (p.duplicates_mono (subset_univ _))).trans hr).trans
      (Nat.le_add_right _ _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
