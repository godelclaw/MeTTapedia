import MettapediaFourColor.LocalPortChamberOpposite

/-!
# An obstruction to every partial change of the low bit

Use all exterior colourings, allowing the high bit to change at every
vertex. Choose opposite obstructions at minimum low-bit distance.
Any third viable low bit between them would strictly reduce that distance.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}


def Between (b c d : W → F2) := ∀ x, d x = b x ∨ d x = c x

structure Tight (H : SimpleGraph W) (z : Fin 6 → W) (b c : W → F2) : Prop where
  left : Side H z false b
  right : Side H z true c
  jump : ∀ d, Between b c d → Viable H d → d = b ∨ d = c

theorem same_rim (u : Alternates z b) (v : Alternates z c) (i : Fin 6) :
    b (z i) = c (z i) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := u
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := v
  fin_cases i <;> simp [a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5]

theorem inherit_rim {d : W → F2} (u : Alternates z b) (v : Alternates z c)
    (w : Between b c d) : Alternates z d := by
  have eq (i) : d (z i) = b (z i) := (w (z i)).elim id (fun e => e.trans (same_rim u v i).symm)
  exact ⟨(eq 0).trans u.a,(eq 1).trans u.b1,(eq 2).trans u.c,
    (eq 3).trans u.d,(eq 4).trans u.e,(eq 5).trans u.f⟩

private def gap [Fintype W] (b c : W → F2) := Finset.univ.filter fun x => b x ≠ c x

private theorem smaller [Fintype W] {d : W → F2} (w : Between b c d) (ne : d ≠ c) :
    (gap b d).card < (gap b c).card := by
  apply Finset.card_lt_card
  have spec (a u : W → F2) (x) : x ∈ gap a u ↔ a x ≠ u x := by simp [gap]
  constructor
  · intro x h
    rw [spec] at h ⊢
    exact fun e => h ((w x).elim Eq.symm fun t => e.trans t.symm)
  intro sub
  apply ne
  funext x
  by_contra no
  have eq := (w x).resolve_right no
  exact (spec b d x).mp (sub ((spec b c x).mpr (by rwa [← eq]))) eq.symm

theorem minimize [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (ok : Vertex.Proper H p) : ∃ b c, Tight H z b c := by
  let _ := Fintype.ofFinite W
  let S := Finset.univ.filter fun t : (W → F2) × (W → F2) =>
    Side H z false t.1 ∧ Side H z true t.2
  obtain ⟨a,k,h⟩ := both disk no ok
  have ne : S.Nonempty := ⟨(a,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨⟨b,c⟩,mem,least⟩ := S.exists_min_image (fun t => (gap t.1 t.2).card) ne
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨b,c,u,v,fun d w feasible => ?_⟩
  have rim := inherit_rim u.2.1 v.2.1 w
  rcases split disk.divides no feasible rim with l|r
  · left
    by_contra ne
    have e := smaller (b := c) (c := b) (d := d) (fun x => (w x).symm) ne
    have flip (x y : W → F2) : gap x y = gap y x := by ext; simp [gap,ne_comm]
    rw [flip c d,flip c b] at e
    exact e.not_ge (least (d,c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,v⟩))
  right
  exact Classical.byContradiction fun ne =>
    (smaller w ne).not_ge (least (b,d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,r⟩))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
