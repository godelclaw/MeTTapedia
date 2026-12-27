import MettapediaFourColor.StraightContact

/-!
# Projecting the exterior onto the two contracted stars
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

theorem left_label {i} (h : i ≤ 1) : s.label (s.l i) = s.label (s.c i) :=
  s.grouped.mpr (.inr ⟨⟨i,by omega⟩,.inr (.inl rfl),.inl rfl⟩)

theorem right_label {i} (h : i ≤ 1) : s.label (s.r i) = s.label (s.c i) :=
  s.grouped.mpr (.inr ⟨⟨i,by omega⟩,.inr (.inr rfl),.inl rfl⟩)

variable {s} (t : s.Seat)
include t

theorem project {i j : V} (ij : G.Adj i j) (ne : s.label i ≠ s.label j) :
    ∃ x y, s.opened.Adj x y ∧ s.label x = s.label i ∧ s.label y = s.label j := by
  let w := s.window t
  have lu := s.left_label (Nat.zero_le _)
  have rv := s.right_label (Nat.zero_le _)
  have lj := s.left_label le_rfl
  have rk := s.right_label le_rfl
  have hit {u v} (e : G.Adj u v) (off : ¬s.Off u) (distinct : s.label u ≠ s.label v) :
      ∃ x y, s.opened.Adj x y ∧ s.label x = s.label u ∧ s.label y = s.label v := by
    unfold Off at off
    push Not at off
    obtain ⟨a,h,rfl⟩ := off
    interval_cases a
    · rcases s.back v e with rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,_,w.uj,lu,lj⟩
      · exact (distinct lu.symm).elim
      · exact (distinct rv.symm).elim
      · exact ⟨_,_,w.vz,rv,rfl⟩
      exact ⟨_,_,w.wu.symm,lu,rfl⟩
    rcases s.step 0 (by decide) v e with rfl|rfl|rfl|rfl|rfl|⟨l,_⟩|⟨_,rfl⟩
    · exact ⟨_,_,w.uj.symm,lj,lu⟩
    · exact ⟨_,_,w.uj.symm,lj,rfl⟩
    · exact ⟨_,_,w.kv,rk,rfl⟩
    · exact (distinct lj.symm).elim
    · exact (distinct rk.symm).elim
    · omega
    exact ⟨_,_,w.jb,lj,rfl⟩
  by_cases a : s.Off i
  · by_cases b : s.Off j
    · exact ⟨i,j,⟨ij,a,b⟩,rfl,rfl⟩
    obtain ⟨x,y,h,r,l⟩ := hit ij.symm b ne.symm
    exact ⟨_,_,h.symm,l,r⟩
  exact hit ij a ne

theorem edge_iff {a b : s.Label} :
    s.quotient.Adj a b ↔ ∃ i j, s.opened.Adj i j ∧ s.label i = a ∧ s.label j = b := by
  constructor
  · rintro ⟨ne,i,j,h,rfl,rfl⟩
    exact project t h ne
  rintro ⟨i,j,e,rfl,rfl⟩
  apply map_adj_apply' e.1
  intro eq
  obtain ⟨k,a,b⟩ := (s.grouped.mp eq).resolve_left e.1.ne
  rcases a with a|a|a
  · exact e.2.1 k (by omega) a.symm
  · rcases b with b|b|b
    · exact e.2.2 k (by omega) b.symm
    · exact e.1.ne (a.trans b.symm)
    exact s.gap k (by omega) (by rw [← a,← b]; exact e.1)
  rcases b with b|b|b
  · exact e.2.2 k (by omega) b.symm
  · exact s.gap k (by omega) (by rw [← b,← a]; exact e.1.symm)
  exact e.1.ne (a.trans b.symm)

end Strip

end
end FourColor.Augment.Local.Straight
