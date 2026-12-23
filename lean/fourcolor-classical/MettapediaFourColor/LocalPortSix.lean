import MettapediaFourColor.LocalVertexKempe

/-!
# Choosing a common opening through a Kempe move

Colour changes use one pair of colours. If an untouched colour occurs at
most once, put it in the centre and open its one possible conflict. If
both untouched colours occur twice or more, at most two active positions
remain on a boundary of length at most six. Open one of them and choose
the centre in the active pair opposite the other position, before and
after the move. Thus all surviving differences keep the same support for
the fixed edge colour. The positions can have repeated neighbours.
-/
namespace FourColor.Augment.Local.Port
open Mettapedia.GraphTheory.FourColor
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 12
variable {I : Type} {s : Finset I} {p q : I → Ink} {a r : Ink}

def Active (a r c : Ink) := c = r ∨ c = r + a

def Guard (s : Finset I) (p q : I → Ink) (a : Ink) (m : I) (b c : Ink) :=
  ∀ i ∈ s, i ≠ m → b ≠ p i ∧ c ≠ q i ∧ (b + p i = a ↔ c + q i = a)

theorem shelter (small : s.card ≤ 6) (ne : s.Nonempty) (nz : a ≠ 0)
    (step : ∀ i, q i = p i ∨ (Active a r (p i) ∧ q i = p i + a)) :
    ∃ m ∈ s, ∃ b c, Guard s p q a m b c := by
  classical
  have rare (b : Ink) (out : ¬Active a r b)
      (one : (s.filter fun i => p i = b).card ≤ 1) :
      ∃ m ∈ s, ∃ b c, Guard s p q a m b c := by
    have place : ∃ m ∈ s, ∀ i ∈ s, p i = b → i = m := by
      by_cases z : ∃ i ∈ s, p i = b
      · obtain ⟨i,u,v⟩ := z
        exact ⟨i,u,fun j w e => Finset.card_le_one.mp one j
          (Finset.mem_filter.mpr ⟨w,e⟩) i (Finset.mem_filter.mpr ⟨u,v⟩)⟩
      obtain ⟨i,u⟩ := ne
      exact ⟨i,u,fun j w e => False.elim (z ⟨j,w,e⟩)⟩
    obtain ⟨m,mem,place⟩ := place
    refine ⟨m,mem,b,b,fun i hi n => ?_⟩
    have d : b ≠ p i := fun e => n (place i hi e.symm)
    rcases step i with e|⟨u,e⟩
    · rw [e]
      exact ⟨d,d,Iff.rfl⟩
    rw [e]
    exact (show ∀ a r b z : Ink, ¬(b = r ∨ b = r+a) → (z = r ∨ z = r+a) →
      b ≠ z ∧ b ≠ z+a ∧ (b+z = a ↔ b+(z+a) = a) by decide +kernel) _ _ _ _ out u
  obtain ⟨b,c,bout,cout,bc⟩ := (show ∀ a r : Ink, ∃ b c : Ink,
    ¬(b = r ∨ b = r+a) ∧ ¬(c = r ∨ c = r+a) ∧ b ≠ c by decide +kernel) a r
  let B := s.filter fun i => p i = b
  let C := s.filter fun i => p i = c
  by_cases u : B.card ≤ 1
  · exact rare b bout u
  by_cases v : C.card ≤ 1
  · exact rare c cout v
  let A := s.filter fun i => Active a r (p i)
  have size : A.card ≤ 2 := by
    have d : Disjoint B C := by
      apply Finset.disjoint_left.mpr
      exact fun _ h k => bc ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp k).2)
    have h : Disjoint A (B ∪ C) := by
      apply Finset.disjoint_left.mpr
      intro i g l
      have e := (Finset.mem_filter.mp g).2
      rcases Finset.mem_union.mp l with f|f
      · exact bout ((Finset.mem_filter.mp f).2 ▸ e)
      exact cout ((Finset.mem_filter.mp f).2 ▸ e)
    have t : A ∪ (B ∪ C) ⊆ s := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have z := Finset.card_le_card t
    rw [Finset.card_union_of_disjoint h,Finset.card_union_of_disjoint d] at z
    omega
  have place : ∃ m ∈ s, (A.erase m).card ≤ 1 := by
    by_cases w : A.Nonempty
    · obtain ⟨m,mem⟩ := w
      exact ⟨m,(Finset.mem_filter.mp mem).1,by rw [Finset.card_erase_of_mem mem]; omega⟩
    obtain ⟨m,mem⟩ := ne
    exact ⟨m,mem,by simp [Finset.not_nonempty_iff_eq_empty.mp w]⟩
  obtain ⟨m,mem,one⟩ := place
  have avoid (t : I → Ink) : ∃ z, Active a r z ∧ ∀ i ∈ A.erase m, z ≠ t i := by
    by_cases w : (A.erase m).Nonempty
    · obtain ⟨i,hi⟩ := w
      by_cases e : r = t i
      · refine ⟨r+a,.inr rfl,fun j hj => ?_⟩
        rw [Finset.card_le_one.mp one j hj i hi,← e]
        exact fun h => nz (add_left_cancel (h.trans (add_zero _).symm))
      exact ⟨r,.inl rfl,fun j hj => by rw [Finset.card_le_one.mp one j hj i hi]; exact e⟩
    exact ⟨r,.inl rfl,fun j hj => False.elim (w ⟨j,hj⟩)⟩
  obtain ⟨x,hx,ax⟩ := avoid p
  obtain ⟨y,hy,ay⟩ := avoid q
  refine ⟨m,mem,x,y,fun i hi n => ?_⟩
  by_cases z : Active a r (p i)
  · have u : i ∈ A.erase m := Finset.mem_erase.mpr ⟨n,Finset.mem_filter.mpr ⟨hi,z⟩⟩
    have sum (x t : Ink) (h : Active a r x) (w : Active a r t) (l : x ≠ t) : x+t = a :=
      (show ∀ x t r a : Ink, (x = r ∨ x = r+a) → (t = r ∨ t = r+a) →
        x ≠ t → x+t = a by decide +kernel) _ _ _ _ h w l
    have k : Active a r (q i) := by
      rcases step i with e|⟨_,e⟩
      · rwa [e]
      rw [e]
      exact (show ∀ x r a : Ink, (x = r ∨ x = r+a) →
        x+a = r ∨ x+a = r+a by decide +kernel) _ _ _ z
    exact ⟨ax i u,ay i u,iff_of_true (sum _ _ hx z (ax i u)) (sum _ _ hy k (ay i u))⟩
  rw [(step i).resolve_right (fun h => z h.1)]
  have out (t) (l : Active a r t) : t ≠ p i ∧ t+p i ≠ a :=
    (show ∀ t w r a : Ink, (t = r ∨ t = r+a) → ¬(w = r ∨ w = r+a) →
      t ≠ w ∧ t+w ≠ a by decide +kernel) _ _ _ _ l z
  exact ⟨(out x hx).1,(out y hy).1,iff_of_false (out x hx).2 (out y hy).2⟩

end FourColor.Augment.Local.Port
