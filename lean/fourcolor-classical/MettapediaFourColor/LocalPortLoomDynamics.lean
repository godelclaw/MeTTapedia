import MettapediaFourColor.LocalPortLoomFrame

/-!
# Projection and unique lifting of all colour exchange sequences
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V I : Type} {F : Frame V I} {n : I → ℕ} {S : (V → Ink) → Prop}

/-- Only the short graph needs to be examined. Every member of the
class has the two pole colours equal on each chosen strip. -/
structure Closed (F : Frame V I) (S : (V → Ink) → Prop) : Prop where
  start : ∀ ⦃p⦄, S p → F.Tight p
  stable : ∀ ⦃p q s⦄, S p → Phase F.short p q s → S q
  flat : ∀ ⦃p⦄, S p → ∀ i, (F.rail i).Flat p
  first : ∀ ⦃p⦄, Sat F.core p → ∀ i, (F.rail i).holds p

namespace Closed

variable {p r : V → Ink} {q : Site V n → Ink} {s : Ink} {j : ℕ}

theorem extend (c : Closed F S) (h : S p) (n : I → ℕ) :
    F.Wide n (p ∘ F.fold n) :=
  ⟨(c.start h).1, fun i => (c.flat h i).strung (fun k => F.stripe i k)⟩

theorem down (c : Closed F S) (h : S p)
    (e : Phase (F.long n) (p ∘ F.fold n) q s) :
    Phase F.short p (q ∘ Sum.inl) s ∧ S (q ∘ Sum.inl) ∧
      q = (q ∘ Sum.inl) ∘ F.fold n := by
  have v := (c.extend h n).readback e.2.1
  have old : ∀ i, Shift s (p i) ((q ∘ Sum.inl) i) := fun i => e.2.2 (.inl i)
  have short : F.Tight (q ∘ Sum.inl) := by
    refine ⟨v.1, fun i => (c.flat h i).shorten e.1 old ?_ (c.first v.1 i) (v.2 i)⟩
    intro k
    rw [← Frame.stripe (F := F) (n := n) i k]
    let t := cell (V := V) n i k
    exact ⟨⟨e.2.2 t.1.1, e.2.2 t.1.2⟩, ⟨e.2.2 t.2.1.1, e.2.2 t.2.1.2⟩,
      ⟨e.2.2 t.2.2.1, e.2.2 t.2.2.2⟩⟩
  have step : Phase F.short p (q ∘ Sum.inl) s := ⟨e.1,short.proper,old⟩
  have member := c.stable h step
  exact ⟨step,member,Frame.factor (fun i => (c.flat member i).unique (v.2 i)) rfl⟩

theorem up (c : Closed F S) (h : S p) (n : I → ℕ) (e : Phase F.short p r s) :
    Phase (F.long n) (p ∘ F.fold n) (r ∘ F.fold n) s :=
  ⟨e.1, (c.extend (c.stable h e) n).proper, fun v => e.2.2 (F.fold n v)⟩

theorem rounds (c : Closed F S) (h : S p) :
    Rounds (F.long n) j (p ∘ F.fold n) q ↔
      Rounds F.short j p (q ∘ Sum.inl) ∧ S (q ∘ Sum.inl) ∧
        q = (q ∘ Sum.inl) ∘ F.fold n := by
  induction j generalizing p with
  | zero =>
    rw [Rounds, Rounds]
    exact ⟨fun e => by subst q; exact ⟨rfl,h,rfl⟩, fun ⟨e,_,v⟩ => e ▸ v.symm⟩
  | succ j ih =>
    constructor
    · rintro ⟨s,u,e,g⟩
      obtain ⟨step, mem, rep⟩ := c.down h e
      rw [rep] at g
      obtain ⟨rest,w,last⟩ := (ih mem).mp g
      exact ⟨⟨s,_,step,rest⟩,w,last⟩
    · rintro ⟨⟨s,u,e,g⟩,mem,rep⟩
      exact ⟨s,_,c.up h n e,(ih (c.stable h e)).mpr ⟨g,mem,rep⟩⟩

/-- All unbounded sequences are accounted for. The endpoint
is determined exactly by its values on the original vertices. -/
theorem route [Finite V] [Finite I] (c : Closed F S) (h : S p) :
    Vertex.Route (F.long n) (p ∘ F.fold n) q ↔
      Vertex.Route F.short p (q ∘ Sum.inl) ∧ S (q ∘ Sum.inl) ∧
        q = (q ∘ Sum.inl) ∘ F.fold n := by
  constructor
  · intro e
    obtain ⟨k,g⟩ := Binary.collect (c.extend h n).proper e
    obtain ⟨r',w,f⟩ := (c.rounds h).mp g
    exact ⟨r'.route (c.start h).proper,w,f⟩
  · rintro ⟨r',w,f⟩
    obtain ⟨k,g⟩ := Binary.collect (c.start h).proper r'
    exact Rounds.route (c.extend h n).proper ((c.rounds (j := k) h).mpr ⟨g,w,f⟩)

end Closed

end
end FourColor.Augment.Local.Port.Vertex.Loom
