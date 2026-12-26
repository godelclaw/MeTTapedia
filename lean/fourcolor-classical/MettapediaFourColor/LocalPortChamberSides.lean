import MettapediaFourColor.LocalPortChamberLayer

/-!
# A hand test for a fixed first bit at two pentagons

In an alternating boundary, a high-bit choice can fill the two
centres iff the upper even and lower odd pairs can be made equal,
or the upper odd and lower even pairs can. Equalities in opposite
layers are independent. If both choices fail, planarity forces the
obstruction entirely into one of the two layers.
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


structure Alternates (z : Fin 6 → W) (b : W → F2) : Prop where
  a : b (z 0) = 0
  b1 : b (z 1) = 1
  c : b (z 2) = 0
  d : b (z 3) = 1
  e : b (z 4) = 0
  f : b (z 5) = 1

abbrev Wins (H : SimpleGraph W) (z : Fin 6 → W) (b : W → F2) :=
  ∃ p, Lift H b p ∧ Fill (p ∘ z)

abbrev Left (H : SimpleGraph W) (z : Fin 6 → W) (b : W → F2) :=
  Forced H b (z 0) (z 2) ∧ Forced H b (z 0) (z 4)

abbrev Right (H : SimpleGraph W) (z : Fin 6 → W) (b : W → F2) :=
  Forced H b (z 1) (z 3) ∧ Forced H b (z 3) (z 5)

private theorem test :
    ∀ a b c d e f : F2,
      Fill ![(a,0),(b,1),(c,0),(d,1),(e,0),(f,1)] ↔
       (a = c ∧ d = f) ∨ (a = e ∧ b = d) := by
  decide +kernel

theorem fill_iff (alt : Alternates z b) (l : Lift H b p) :
    Fill (p ∘ z) ↔ (p (z 0) = p (z 2) ∧ p (z 3) = p (z 5)) ∨
      (p (z 0) = p (z 4) ∧ p (z 1) = p (z 3)) := by
  have lab (i : Fin 6) : p (z i) = ((p (z i)).1,b (z i)) :=
    Prod.ext rfl ((bit_eq _).symm.trans (l.2 _))
  have eq : p ∘ z = ![p (z 0),p (z 1),p (z 2),p (z 3),p (z 4),p (z 5)] := by
    funext j
    fin_cases j <;> rfl
  rw [eq,lab 0,lab 1,lab 2,lab 3,lab 4,lab 5,alt.a,alt.b1,alt.c,alt.d,alt.e,alt.f,test]
  simp

theorem win_iff (alt : Alternates z b) :
    Wins H z b ↔ (¬ Forced H b (z 0) (z 2) ∧ ¬ Forced H b (z 3) (z 5)) ∨
      (¬ Forced H b (z 0) (z 4) ∧ ¬ Forced H b (z 1) (z 3)) := by
  constructor
  · rintro ⟨p,h,f⟩
    rcases (fill_iff alt h).mp f with ⟨a,d⟩|⟨a,d⟩
    · exact .inl ⟨fun no => no p h a,fun no => no p h d⟩
    · exact .inr ⟨fun no => no p h a,fun no => no p h d⟩
  rintro (⟨e,f⟩|⟨e,f⟩)
  · obtain ⟨p,h,d,g⟩ := paste e f alt.a alt.c alt.d alt.f
    exact ⟨p,h,(fill_iff alt h).mpr (.inl ⟨d,g⟩)⟩
  obtain ⟨p,h,d,g⟩ := paste e f alt.a alt.e alt.b1 alt.d
  exact ⟨p,h,(fill_iff alt h).mpr (.inr ⟨d,g⟩)⟩

private theorem locked (disk : Divides H z) (v : Viable H b) (alt : Alternates z b) :
    (¬ (Forced H b (z 0) (z 2) ∧ Forced H b (z 1) (z 3))) ∧
    (¬ (Forced H b (z 0) (z 4) ∧ Forced H b (z 3) (z 5))) := by
  constructor
  · rintro ⟨x,y⟩
    have le : graph H b ≤ H := fun _ _ e => e.1
    obtain ⟨_,i,j⟩ := intersect disk le le (forces_path v (alt.a.trans alt.c.symm) x)
      (forces_path v (alt.b1.trans alt.d.symm) y)
    exact zero_ne_one (alt.a.symm.trans ((mono i).trans ((mono j).symm.trans alt.b1)))
  rintro ⟨x,y⟩
  have even := forces_path v (alt.a.trans alt.e.symm) x
  have odd := forces_path v (alt.d.trans alt.f.symm) y
  obtain ⟨p,l⟩ := v
  have turn : Turn (p ∘ z) (ink 2) 3 := by
    change bit (ink 2) (p (z 3)) ≠ bit (ink 2) (p (z 4))
    rw [l.2,l.2,alt.d,alt.e]
    exact one_ne_zero
  obtain ⟨k,ne,_,f,flat,read⟩ := disk p _ _ turn
  have same {u v} (h : (graph H b).Reachable u v) : f u = f v := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (flat e.1 (by rw [l.2,l.2,e.2]))
  have bad : ∀ k : Fin 6, k ≠ 3 → (between 3 k 0 ↔ between 3 k 4) →
      ¬ (between 3 k 3 ↔ between 3 k 5) := by decide
  exact bad k ne (by rw [← read,← read,same even]) (by rw [← read,← read,same odd])

theorem classify (disk : Divides H z) (v : Viable H b) (alt : Alternates z b) :
    ¬ Wins H z b ↔ Left H z b ∨ Right H z b := by
  rw [win_iff alt]
  have h := locked disk v alt
  unfold Left Right
  tauto

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
