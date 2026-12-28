import MettapediaFourColor.LocalPortThreeFivesOpposed

/-!
# Forcing a common path by rephasing away from the boundary
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


open Binary

def block (H J : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (d a : Ink) (s t : Literal W) :=
  ban H p z d a a (fun _ => False) (fun _ => False) s t ∨
    J.Adj s.1 t.1 ∧
      (if s.2 then p s.1 + d else p s.1) +
        (if t.2 then p t.1 + d else p t.1) ≠ a

variable {J : SimpleGraph W} {d : Ink} {c : W → Bool}

theorem reads_path (sub : J ≤ H) : Reads (block H J p z d a) c ↔
    Phase H p z d c ∧ J ≤ chains H (field p d c) a := by
  constructor
  · intro h
    have read : Reads (ban H p z d a a (fun _ => False) (fun _ => False)) c :=
      fun x y e => h x y (.inl e)
    exact ⟨(reads_iff.mp read).1,fun x y e =>
      ⟨sub e,Classical.byContradiction fun no => h x y (.inr ⟨e,no⟩)⟩⟩
  rintro ⟨h,edges⟩ x y (bad|⟨e,ne⟩)
  · exact reads_iff.mpr ⟨h,fun _ _ _ l => l,fun _ _ _ l => l,fun _ _ _ l => l.elim⟩ x y bad
  exact ne (edges e).2

def Corridor (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (d a : Ink) (i j : Fin 6) :=
  ∃ J : SimpleGraph W, J ≤ H ∧ J.Reachable (z i) (z j) ∧ ¬Binary.Clash (block H J p z d a)

theorem corridor_iff [Finite W] : Corridor H p z d a i j ↔
    ∃ c, Phase H p z d c ∧ Linked H (field p d c) z a i j := by
  constructor
  · rintro ⟨J,sub,walk,no⟩
    obtain ⟨c,h⟩ := Binary.solve no
    obtain ⟨ready,edges⟩ := (reads_path sub).mp h
    exact ⟨c,ready,walk.mono edges⟩
  rintro ⟨c,ready,path⟩
  have sub : chains H (field p d c) a ≤ H := fun _ _ e => e.1
  exact ⟨_,sub,path,satisfiable.mp ⟨c,(reads_path sub).mpr ⟨ready,le_rfl⟩⟩⟩

def LinkUp (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ d a i j, d ≠ 0 ∧ Free a ∧ Tip i ∧ Tip j ∧ i ≠ j ∧ Corridor H p z d a i j

def CutOff (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∀ d a i j, d ≠ 0 → Free a → Tip i → Tip j → i ≠ j →
    ∀ J : SimpleGraph W, J ≤ H → J.Reachable (z i) (z j) →
      ∃ x, Way (block H J p z d a) x (rev x) ∧ Way (block H J p z d a) (rev x) x

theorem cutOff_iff : CutOff H p z ↔ ¬LinkUp H p z := by
  constructor
  · intro h
    rintro ⟨d,a,i,j,n,f,u,v,ne,J,sub,r,no⟩
    exact no (h d a i j n f u v ne J sub r)
  intro h d a i j n f u v ne J sub r
  exact Classical.byContradiction fun no => h ⟨d,a,i,j,n,f,u,v,ne,J,sub,r,no⟩

theorem FullClass.cutOff [Finite W] (full : FullClass H z p) (ok : Vertex.Proper H q)
    (r : Vertex.Route H p q) (e : q ∘ z = stripe) : CutOff H q z := by
  apply cutOff_iff.mpr
  rintro ⟨d,a,i,j,n,f,u,v,ne,corr⟩
  obtain ⟨c,h,link⟩ := corridor_iff.mp corr
  have net := full.at_stripe _ (r.trans (h.route ok n)) (h.rim.trans e)
  exact net.separate _ f _ _ u v ne link

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
