import MettapediaFourColor.LocalPortLabelChain

/-!
# Reconstructing the chain from the common smaller colouring

There is no bound on the number, lengths or parities of the
components. The two-name list theorem treats them together.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → U} {p : U → Ink} {i j k : V} {a b c : U}

theorem Chain.phase (s : Chain G A H l r) (ok : Reads H l r p) :
    ∃ γ : V → F2, ∀ ⦃i j⦄, (equalEdges G A H (reading l r p)).Adj i j → γ i ≠ γ j := by
  let d := reading l r p
  let t := fun i j => bit (d i) (p (shared l r i j))
  apply SideBit.two (t := t)
  constructor
  · rintro i j ⟨e,u,v,h⟩
    obtain ⟨x,_,uniq⟩ := s.meets u v e
    have same := (uniq _ (s.incident u v e)).trans (uniq _ (s.incident v u e.symm).symm).symm
    unfold t d
    rw [h,same]
  rintro i j k ⟨e,u,v,h⟩ ⟨f,_,w,_⟩ eq
  have a := s.incident u v e
  have b := s.incident v w f
  unfold t d at eq
  rw [h] at eq
  by_contra ne
  exact flip_bit _ _ _ (s.read ok v) (ends a.2 b.1 (fun z =>
    ne (s.turns u v w e f a.1 a.2 (z.symm ▸ b.2))) p) eq

theorem Chain.assign [Finite V] (s : Chain G A H l r) (ok : Reads H l r p) :
    ∃ q : V → Ink, (∀ i, loose A H i → q i ∈ allowed (reading l r p i)) ∧
      ∀ ⦃i j⦄, loose A H i → loose A H j → G.Adj i j → q i ≠ q j := by
  let _ := Fintype.ofFinite V
  let S := Finset.univ.filter (loose A H)
  have mem (i) : i ∈ S ↔ loose A H i := by simp [S]
  have thin : Thin G S := by
    intro i hi
    obtain ⟨t,c,d⟩ := s.thin ((mem _).mp hi)
    apply le_trans _ c
    apply Finset.card_le_card
    intro j h
    obtain ⟨u,v⟩ := mem_near.mp h
    exact d j ((mem _).mp u) v
  let L := fun i => allowed (reading l r p i)
  have plenty : Plenty L S := fun _ h => (choices _ (s.read ok ((mem _).mp h))).1.ge
  obtain ⟨γ,col⟩ := s.phase ok
  have alternate : ∀ ⦃i j⦄, i ∈ S → j ∈ S → G.Adj i j → L i = L j →
      chooseName (reading l r p i) (γ i) ≠ chooseName (reading l r p j) (γ j) := by
    intro i j mi mj e eq
    have a := (mem _).mp mi
    have b := (mem _).mp mj
    have u := same_ban _ _ (s.read ok a) (s.read ok b) eq
    rw [u]
    exact split_name _ _ _ (col ⟨e,a,b,u⟩)
  obtain ⟨q,m,e⟩ := Ring.fill thin plenty (fun i => chooseName (reading l r p i) (γ i))
    (fun _ h => (choices _ (s.read ok ((mem _).mp h))).2.1 _)
    alternate
  exact ⟨q,fun i h => m i ((mem _).mpr h),fun _ _ h k => e ((mem _).mpr h) ((mem _).mpr k)⟩

theorem Chain.lift [Finite V] (s : Chain G A H l r) (ok : Reads H l r p) :
    Lifts G A H l r p := by
  obtain ⟨q,m,e⟩ := s.assign ok
  let d := reading l r p
  let b := fun i => if A i then 0 else if H i then d i else q i
  have kept (i) (h : H i) : b i = d i := by simp [b,s.away h,h]
  have set (i) (h : loose A H i) : b i = q i := by simp [b,h.1,h.2]
  have only (i) (h : loose A H i) : q i ≠ 0 ∧ q i ≠ d i :=
    (choices _ (s.read ok h)).2.2 _ (m i h)
  have side (i j) (u : loose A H i) (v : H j) (a : G.Adj i j) : b i ≠ b j := by
    rw [set i u,kept j v]
    exact fun eq => (only i u).2 (eq.trans ((s.agrees u v a).value p))
  have zero (i) : b i = 0 ↔ A i := by
    by_cases h : A i
    · exact iff_of_true (ite_eq_left h) h
    apply iff_of_false _ h
    by_cases u : H i
    · rw [kept _ u]
      exact nonzero ok u
    rw [set _ ⟨h,u⟩]
    exact (only _ ⟨h,u⟩).1
  refine ⟨b,?_,zero,kept⟩
  intro i j a eq
  have u : ¬ A i := fun h => s.free a h ((zero j).mp (eq.symm.trans ((zero i).mpr h)))
  have v : ¬ A j := fun h => u ((zero i).mp (eq.trans ((zero j).mpr h)))
  by_cases f : H i
  · by_cases g : H j
    · rw [kept i f,kept j g] at eq
      exact (s.neighbours f g a).separate ok eq
    exact side _ _ ⟨v,g⟩ f a.symm eq.symm
  by_cases g : H j
  · exact side _ _ ⟨u,f⟩ g a eq
  rw [set _ ⟨u,f⟩,set _ ⟨v,g⟩] at eq
  exact e ⟨u,f⟩ ⟨v,g⟩ a eq

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
