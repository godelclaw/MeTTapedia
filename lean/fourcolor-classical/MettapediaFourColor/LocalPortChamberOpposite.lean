import MettapediaFourColor.LocalPortChamberSides

/-!
# Both ways to block the two centres actually occur

The starting point can be any proper exterior field. Assuming no
exterior field permits filling, both kinds of obstruction occur with
one and the same ordered boundary. They use different low bits.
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


def Side (H : SimpleGraph W) (z : Fin 6 → W) (i : Bool) (b : W → F2) :=
  Viable H b ∧ Alternates z b ∧ (if i then Right H z b else Left H z b)

abbrev Stuck (H : SimpleGraph W) (z : Fin 6 → W) :=
  ∀ p, Vertex.Proper H p → ¬ Fill (p ∘ z)

abbrev low (p : W → Ink) := bit (ink 2) ∘ p

theorem alt_meet (h : p ∘ z = meet) : Alternates z (low p) := by
  have tag (i) : low p (z i) = bit (ink 2) (meet i) :=
    congrArg (bit (ink 2)) (congrFun h i)
  constructor <;> rw [tag] <;> decide +kernel

theorem opposed (disk : Divides H z) (u : Side H z false b) (v : Side H z true c) :
    ∃ x, x ∉ Set.range z ∧ b x = 0 ∧ c x = 1 ∧
      (graph H b).Reachable (z 0) x ∧ (graph H c).Reachable (z 1) x := by
  have a : Left H z b := u.2.2
  have d : Right H z c := v.2.2
  have e := forces_path u.1 (u.2.1.a.trans u.2.1.c.symm) a.1
  have f := forces_path v.1 (v.2.1.b1.trans v.2.1.d.symm) d.1
  obtain ⟨x,h,k⟩ := intersect disk (fun _ _ (j : (graph H b).Adj _ _) => j.1)
    (fun _ _ (j : (graph H c).Adj _ _) => j.1) e f
  have l := (mono h).symm.trans u.2.1.a
  have r := (mono k).symm.trans v.2.1.b1
  refine ⟨x,?_,l,r,h,k⟩
  rintro ⟨i,rfl⟩
  have ⟨a0,a1,a2,a3,a4,a5⟩ := u.2.1
  have ⟨b0,b1,b2,b3,b4,b5⟩ := v.2.1
  have same : b (z i) = c (z i) := by
    fin_cases i <;> simp [a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5]
  exact zero_ne_one (l.symm.trans (same.trans r))

theorem split (disk : Divides H z) (no : Stuck H z) (v : Viable H b) (alt : Alternates z b) :
    Side H z false b ∨ Side H z true b := by
  have e : ¬ Wins H z b := fun ⟨_,u,f⟩ => no _ u.1 f
  rcases (classify disk v alt).mp e with h|h
  · exact .inl ⟨v,alt,h⟩
  · exact .inr ⟨v,alt,h⟩

theorem both [Finite W] (disk : PlanarCuts H z) (no : Stuck H z)
    (ok : Vertex.Proper H p) :
    ∃ b c, Side H z false b ∧ Side H z true c := by
  obtain ⟨q,r,t,s,w,v,x,y,_⟩ := conflict disk ok
    (fun _ h => no _ (Vertex.route_proper ok h))
  have oq : Lift H (low q) q := ⟨Vertex.route_proper ok t,fun _ => rfl⟩
  have or' : Lift H (low r) r := ⟨Vertex.route_proper ok s,fun _ => rfl⟩
  have a := alt_meet w
  have d := alt_meet v
  refine ⟨low q,low r,?_,?_⟩
  · refine (split disk.divides no ⟨q,oq⟩ a).resolve_right fun h => ?_
    have side : Right H z (low q) := h.2.2
    have first := (disk.strands oq.1 (by decide +kernel : ink 2 ≠ 0) x.1 x.2).2.symm
    rw [underlying oq] at first
    have second := forces_path h.1 (a.b1.trans a.d.symm) side.1
    have le : graph H (low q) ≤ H := fun _ _ e => e.1
    obtain ⟨_,e,f⟩ := intersect disk.divides le le first second
    exact zero_ne_one (a.a.symm.trans ((mono e).trans ((mono f).symm.trans a.b1)))
  refine (split disk.divides no ⟨r,or'⟩ d).resolve_left fun h => ?_
  have side : Left H z (low r) := h.2.2
  have first := forces_path h.1 (d.a.trans d.c.symm) side.1
  have second := (disk.strands or'.1 (by decide +kernel : ink 2 ≠ 0) y.1 y.2).1
  rw [underlying or'] at second
  have le : graph H (low r) ≤ H := fun _ _ e => e.1
  obtain ⟨_,e,f⟩ := intersect disk.divides le le first second
  exact zero_ne_one (d.a.symm.trans ((mono e).trans ((mono f).symm.trans d.b1)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
