import MettapediaFourColor.LocalPortBinaryFrom

/-!
# Reconstructing every sequence with at least three phases
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- The middle direction can avoid both prescribed endpoint directions. -/
theorem three (ok : Vertex.Proper H q)
    (na : a ≠ 0) (nb : b ≠ 0)
    (l : Fits H (bit a ∘ p) Y) (r : Fits H Y (bit b ∘ q)) :
    Rounds H 3 p q := by
  obtain ⟨c,nc,ac,cb⟩ :=
    (show ∀ a b : Ink, ∃ c : Ink, c ≠ 0 ∧ a ≠ c ∧ c ≠ b by decide +kernel) a b
  obtain ⟨u,ux,ua,uc⟩ := write l na nc ac
  obtain ⟨v,vx,vc,vb⟩ := write r nc nb cb
  exact ⟨a,u,(stays ux na).mpr ua.symm,
         c,v,(stays vx nc).mpr (uc.trans vc.symm),
         b,q,(stays ok nb).mpr vb,rfl⟩

theorem Span.lift (ok : Vertex.Proper H q) (s : Span H (n + 1) p q) :
    Rounds H (n + 3) p q := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,b,na,nb,x,f,t⟩ := s
    exact three ok na nb f t
  | succ n ih =>
    obtain ⟨a,b,na,nb,x,f,t⟩ := s
    obtain ⟨c,nc,d⟩ :=
      (show ∀ a : Ink, ∃ c : Ink, c ≠ 0 ∧ a ≠ c by decide +kernel) a
    obtain ⟨u,g,h,v⟩ := write f na nc d
    refine ⟨a,u,(stays g na).mpr h.symm,ih ⟨c,b,nc,nb,?_⟩⟩
    rwa [v]

/-- Both endpoint colourings, including the names of all colours, are fixed. -/
theorem exact_steps (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Rounds H (n + 3) p q ↔ Span H (n + 1) p q :=
  ⟨fun h => Rounds.project (n := n+1) ok h,Span.lift finish⟩

theorem realize [Finite W] (ok : Vertex.Proper H p) (finish : Vertex.Proper H q)
    (s : Span H (n + 1) p q) : Vertex.Route H p q :=
  (s.lift finish).route ok

end
end FourColor.Augment.Local.Port.Vertex.Binary
