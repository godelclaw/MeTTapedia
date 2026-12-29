import MettapediaFourColor.LocalPortExchangeOffer

/-!
# Localizing a simultaneous exchange to two steps from its active sites
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
variable {W A : Type} {G : SimpleGraph W} {p q s : W → A}
  {o a b c : A} {x y i j u v : W} {K : W → Prop}

/-- After interchanging the names o and b, the default request b
stays at o. The remaining requests have two more layers of effects. -/
def Active (p : W → A) (o b : A) (s : W → A) (i : W) :=
  p i = o ∧ s i ≠ b

def Directly (G : SimpleGraph W) (p : W → A) (o b : A) (s : W → A) (i : W) :=
  p i ≠ b ∧ Ask G p o s i

def Behind (G : SimpleGraph W) (p : W → A) (o b : A) (s : W → A) (i : W) :=
  p i = b ∧ ∃ j, G.Adj i j ∧ Directly G p o b s j

def Support (G : SimpleGraph W) (p : W → A) (o b : A) (s : W → A) (i : W) :=
  Active p o b s i ∨ Directly G p o b s i ∨ Behind G p o b s i

theorem Directly.source (d : Directly G p o b s i) :
    ∃ j, Active p o b s j ∧ G.Adj j i := by
  obtain ⟨n,j,h,e,t⟩ := d
  exact ⟨j,⟨h,fun k => n (t.symm.trans k)⟩,e⟩

theorem Support.near (u : Support G p o b s i) :
    ∃ j, Active p o b s j ∧ (j = i ∨ G.Adj j i ∨ ∃ k, G.Adj j k ∧ G.Adj k i) := by
  rcases u with h|h|⟨_,j,e,d⟩
  · exact ⟨i,h,.inl rfl⟩
  · obtain ⟨x,g,k⟩ := h.source
    exact ⟨x,g,.inr (.inl k)⟩
  obtain ⟨x,g,k⟩ := d.source
  exact ⟨x,g,.inr (.inr ⟨j,k,e.symm⟩)⟩

theorem Offer.vacate (ok : Offer G p o s) (h : Ask G p o s i) : p i ≠ o := by
  obtain ⟨j,g,_,k⟩ := h
  exact fun e => ok.moves j g (k.trans e)

theorem Offer.no_edge (ok : Offer G p o s) (f : Ask G p o s i) (h : Ask G p o s j)
    (e : G.Adj i j) : False := by
  obtain ⟨x,l,z,k⟩ := f
  obtain ⟨y,r,w,t⟩ := h
  exact ok.clear x y ⟨l,r,i,j,z,e,w.symm,k.symm,t.symm⟩

/-- Only neighbours of a direct target have to give up b. -/
def patch (G : SimpleGraph W) (p : W → A) (o b : A) (s : W → A) (i : W) :=
  if Active p o b s i then s i
  else if Directly G p o b s i then b
  else if Behind G p o b s i then o else p i

structure Localized (G : SimpleGraph W) (p : W → A) (o b : A) (s q : W → A) : Prop where
  proper : ∀ ⦃i j⦄, G.Adj i j → q i ≠ q j
  inside : ∀ i, p i = o → q i = if s i = b then o else s i
  buffer : ∀ i, p i = b → q i = b ∨ q i = o
  field : ∀ i, p i ≠ o → p i ≠ b → q i = p i ∨ q i = b

theorem on_source (ok : Offer G p o s) (bo : b ≠ o) (hi : p i = o) :
    patch G p o b s i = if s i = b then o else s i := by
  unfold patch
  by_cases h : s i = b
  · rw [ite_eq_right (fun k => k.2 h),ite_eq_right (fun k => ok.vacate k.2 hi),
      ite_eq_right (fun k => bo (k.1.symm.trans hi)),ite_eq_left h,hi]
  rw [ite_eq_left (show Active p o b s i from ⟨hi,h⟩),ite_eq_right h]

theorem on_direct (ok : Offer G p o s) (e : Directly G p o b s i) :
    patch G p o b s i = b := by
  rw [patch,ite_eq_right (fun h => ok.vacate e.2 h.1),ite_eq_left e]

theorem on_behind (bo : b ≠ o) (h : p i = b) :
    patch G p o b s i = if Behind G p o b s i then o else b := by
  rw [patch,ite_eq_right (fun r => bo (h.symm.trans r.1)),
    ite_eq_right (fun r => r.1 h),h]

theorem on_field (out : p i ≠ o) (n : p i ≠ b) :
    patch G p o b s i = if Ask G p o s i then b else p i := by
  rw [patch,ite_eq_right (fun k => out k.1)]
  simp [Directly,n,Behind]

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
