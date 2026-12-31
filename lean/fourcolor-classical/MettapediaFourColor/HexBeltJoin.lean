import MettapediaFourColor.HexBeltThree

/-!
# An adaptive join of arbitrary caps on a hexagonal belt

Ask the right cap for three distinct alternating colours. A periodic
answer uses the other triangle. A four-colour answer with an equal
opposite pair uses one prescribed equality across the belt. The
remaining case needs a third query only if the reply to its first
equality uses all four colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {x y : Rim} {a b c d e f g h t m n u v : Ink}

def rot {T : Type} (j : Fin 6) (p : Fin 6 → T) (i : Fin 6) := p (j+i)

theorem Proper.rotated (p : Proper x) (j) : Proper (rot j x) := by
  intro i
  simp only [rot,← add_assoc]
  exact p (j+i)

theorem Wide.rotated (p : Wide x) (j) : Wide (rot j x) := by
  intro a
  obtain ⟨i,rfl⟩ := p a
  exact ⟨i-j,by simp [rot]⟩

theorem Together.cross (j : Fin 6)
    (h : Together (rot j y) (rot (j + 1) x)) : Together x y := by
  obtain ⟨σ,l⟩ := h
  refine ⟨σ.symm,fun i => ?_⟩
  have one : σ (y i) ≠ x i := by
    have := (l (i-j-1)).2
    simpa only [rot,show j + (i-j-1+1) = i by abel,
      show j+1+(i-j-1) = i by abel] using this
  have two : σ (y i) ≠ x (i+1) := by
    have := (l (i-j)).1
    simpa only [rot,show j+(i-j) = i by abel,
      show j+1+(i-j) = i+1 by abel] using this
  exact ⟨fun e => one (σ.eq_symm_apply.mp e.symm),
    fun e => two (σ.eq_symm_apply.mp e.symm)⟩

variable {L R : Rim → Prop}

theorem enough (l : ∀ u, L u → Proper u) (r : ∀ v, R v → Proper v)
    (first : ∃ v, R v ∧ Three v)
    (second : ∃ u, L u ∧ Three (rot 1 u))
    (left : ∀ j, ∃ u, L u ∧ Opp u j)
    (right : ∃ v, R v ∧ Opp v 1) :
    ∃ u v, L u ∧ R v ∧ Together u v := by
  obtain ⟨v,hv,t⟩ := first
  rcases trichotomy (r v hv) t with per|mono|⟨all,j,eq⟩
  · obtain ⟨u,hu,m⟩ := second
    have z : rot 0 v = v := funext fun _ => by simp [rot]
    refine ⟨u,v,hu,hv,Together.cross 0 ?_⟩
    rw [z,zero_add]
    exact periodic (r _ hv) ((l _ hu).rotated _) per m
  · obtain ⟨u,hu,e⟩ := left 0
    by_cases large : Wide u
    · obtain ⟨w,hw,a⟩ := right
      exact ⟨u,w,hu,hw,wide (l _ hu) (r _ hw) e large a⟩
    exact ⟨u,v,hu,hv,flat (l _ hu) (r _ hv) e large t mono⟩
  obtain ⟨u,hu,m⟩ := left (j+1+1)
  have a : Opp (rot j v) 0 := by simpa [rot,Opp] using eq
  have b : Opp (rot (j+1) u) 1 := by simpa only [Opp,rot,← add_assoc] using m
  exact ⟨u,v,hu,hv,Together.cross j (wide ((r _ hv).rotated _)
    ((l _ hu).rotated _) a (all.rotated _) b)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
