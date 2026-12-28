import MettapediaFourColor.LocalPortRimPocket

/-!
# Composing a change of boundary with whole-component exchanges
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

/-- The contact graph and one field realise the entire requested word. -/
def Can (H : SimpleGraph W) (z : Fin k → W) (P : Word k → Prop) :=
  ∃ q, Vertex.Proper H q ∧ P (q ∘ z)

theorem Pocket.can (r : Pocket H z j t) :
    Can (remove H (z j)) (put j t z) (Lift j P) ↔ Can H z P := by
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨q,_,good,done⟩ := (r.exact hp).mp u
    exact ⟨q,good,done⟩
  rintro ⟨p,hp,u⟩
  exact ⟨p,restrict hp _,(r.exact (restrict hp _)).mpr ⟨p,fun _ _ => rfl,hp,u⟩⟩

/-- Conditions can refer to the availability of a further exchange
after restoration. This equivalence is about existence of a colouring. -/
theorem can_reach [Finite W] (cut : Divides H z) :
    Can H z (Reaches P) ↔ Can H z P := by
  constructor
  · rintro ⟨p,hp,next⟩
    obtain ⟨q,path,u⟩ := next cut p hp rfl
    exact ⟨q,Vertex.route_proper hp path,u⟩
  rintro ⟨p,hp,u⟩
  exact ⟨p,hp,stop u⟩

def Tracks (H : SimpleGraph W) (z : Fin k → W) := ∀ i, H.Adj (z i) (z (i+1))

theorem Pocket.outside (r : Pocket H z j t)
    (left : H.Adj (z (j-1)) t) (right : H.Adj t (z (j+1))) :
    Tracks (remove H (z j)) (put j t z) := by
  have off (i) : put j t z i ≠ z j := by
    unfold put
    split
    · exact r.edge.ne.symm
    next h => exact mt (r.unique i) h
  intro i
  refine ⟨off _,off _,?_⟩
  by_cases a : i = j
  · subst i
    have ne : j+1 ≠ j := fun e => (r.ring j).ne (by rw [e])
    simpa [put,ne] using right
  by_cases b : i+1 = j
  · rw [show j-1 = i by rw [← b,add_sub_cancel_right]] at left
    simpa [put,a,b] using left
  simpa [put,a,b] using r.ring i

theorem Pocket.transport [Finite W] (r : Pocket H z j t) (cut : Divides H z) :
    Can (remove H (z j)) (put j t z) (Reaches (Lift j (Reaches P))) ↔ Can H z P :=
  (can_reach (r.move cut)).trans (r.can.trans (can_reach cut))

theorem Pocket.apply [Finite W] (r : Pocket H z j t) (cut : Divides H z)
    (left : H.Adj (z (j-1)) t) (right : H.Adj t (z (j+1)))
    (hp : Vertex.Proper H p) (law : ∀ w, Proper w → Reaches (Lift j P) w) :
    Can H z P := by
  have hp' := restrict hp (z j)
  exact r.can.mp ((can_reach (r.move cut)).mp
    ⟨p,hp',law _ (fun i => hp' (r.outside left right i))⟩)

end
end FourColor.Augment.Local.Port.Dual.RimStep
