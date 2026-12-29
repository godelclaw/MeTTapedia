import MettapediaFourColor.LocalPortPinnedBarrier

/-!
# One common anchored crossing or four distinct intersections
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
variable {K L R S : SimpleGraph W} {x : W}

theorem pairs (word : p ∘ z = doubleWord)
    (disk : Divides H z) (u : Joins H p z 1 K) (v : Joins H p z 2 L) :
    ∃ x, K.Reachable (z 1) x ∧ L.Reachable (z 2) x ∧ p x = ink 3 ∧ Rays H p x := by
  obtain ⟨x,a,b,c,_,e,f⟩ := crossing disk word word (.inl ⟨rfl,rfl⟩) u v
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  exact ⟨x,a,b,c,e.changeField u.subgraph (fun _ h => h),f.changeField v.subgraph
    (fun _ h => h)⟩

theorem rays (h : Rays H (mirror H p z) x) : Rays H p x :=
  ⟨h.1.changeField le_rfl (fun _ u => (at_colour (Or.inl rfl)).mp u),
   h.2.changeField le_rfl (fun _ u => (at_colour (Or.inr rfl)).mp u)⟩

def Shared (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (K L : SimpleGraph W) :=
  ∃ x, K.Reachable (z 1) x ∧ L.Reachable (z 2) x ∧ Guard H p z x

/-- K and L are the two original paths, R and S the new paths.
All four local neighbour tests use the original field. -/
def Square (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (K L R S : SimpleGraph W) :=
  ∃ a b c d,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    K.Reachable (z 1) a ∧ S.Reachable (z 2) a ∧ Guard H p z a ∧
    R.Reachable (z 1) b ∧ L.Reachable (z 2) b ∧ Guard H p z b ∧
    K.Reachable (z 1) c ∧ L.Reachable (z 2) c ∧ Rays H p c ∧
    p c = ink 3 ∧ ¬ Anchor H p z c ∧
    R.Reachable (z 1) d ∧ S.Reachable (z 2) d ∧ Rays H p d ∧
    p d = 0 ∧ ¬ Anchor H p z d

theorem square (disk : Divides H z) (w : p ∘ z = doubleWord)
    (u : Joins H p z 1 K) (v : Joins H p z 2 L)
    (s : Joins H (mirror H p z) z 1 R) (t : Joins H (mirror H p z) z 2 S) :
    Shared H p z K L ∨ Shared H p z R S ∨ Square H p z K L R S := by
  obtain ⟨a,ka,sa,ga⟩ := guard_crossing disk w (.inl ⟨rfl,rfl⟩) u t
  obtain ⟨b,lb,rb,gb⟩ := guard_crossing disk w (.inr ⟨rfl,rfl⟩) v s
  obtain ⟨c,kc,lc,pc,hc⟩ := pairs w disk u v
  obtain ⟨d,rd,sd,qd,hd⟩ := pairs (at_rim w) disk s t
  by_cases e : a = b
  · exact .inl ⟨a,ka,e.symm ▸ lb,ga⟩
  by_cases ac : Anchor H p z c
  · exact .inl ⟨c,kc,lc,pc,hc,ac⟩
  by_cases ad : Anchor H p z d
  · have h : ¬change H p z d := fun k => k.2 ad
    rw [mirror,ite_eq_right h] at qd
    exact .inr (.inl ⟨d,rd,sd,qd,rays hd,ad⟩)
  have pd : p d = 0 := by
    unfold mirror at qd
    split at qd
    · exact (show ∀ x : Ink, x + ink 3 = ink 3 → x = 0 by decide +kernel) _ qd
    rename_i out
    exact (out ⟨.inr qd,ad⟩).elim
  have ne : c ≠ d := fun h =>
    (show ink 3 ≠ 0 by decide +kernel) (pc.symm.trans ((congrArg p h).trans pd))
  refine .inr (.inr ⟨a,b,c,d,e,?_,?_,?_,?_,ne,ka,sa,ga,rb,lb,gb,kc,lc,hc,pc,ac,
    rd,sd,rays hd,pd,ad⟩)
  · exact fun h => ac (h ▸ ga.2.2)
  · exact fun h => ad (h ▸ ga.2.2)
  · exact fun h => ac (h ▸ gb.2.2)
  exact fun h => ad (h ▸ gb.2.2)

end
end FourColor.Augment.Local.Port.Vertex.Pinned
