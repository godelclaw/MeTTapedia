import MettapediaFourColor.FacialBoundaryProfile
import MettapediaFourColor.StripBoundaryOperations

/-!
# Finite profile choices with one actual retained source witness

Every exterior colouring supplies bounded component labels. Any Boolean
choice on these labels is interpreted as a whole-component physical phase
and reaches a common five-vertex source witness on the actual three-hole
map. The labels also retain the joint spherical noncrossing constraint.
Useful choice selection and full source restoration remain separate.
-/

namespace FourColor.StripBoundaryProfile

open SimpleGraph Color StripHighPortExample KempeBoundaryProfile
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-- The boundary profile is supplied for every proper exterior input;
an active label has fewer than eleven possible values. -/
theorem labels_bounded (C : exterior.Coloring Color) (a b : Color) (i : Fin 11)
    (active : C (port i) = a ∨ C (port i) = b) :
    label C a b port i < 11 :=
  (label_bound C a b port i active).trans_le (components_length C a b port)

def next (i : Fin 11) : Fin 11 := ⟨(i.val+1)%11,Nat.mod_lt _ (by decide)⟩

theorem ring_edges : ∀ i : Fin 11, exterior.Adj (port i) (port (next i)) :=
  by decide +kernel

/-- The actual exterior ring forces each active run to share a decision,
including the edge from the last port back to the first. -/
theorem run_step (C : exterior.Coloring Color) (a b : Color) (i : Fin 11)
    (active : C (port i) = a ∨ C (port i) = b)
    (following : C (port (next i)) = a ∨ C (port (next i)) = b) :
    label C a b port i = label C a b port (next i) :=
  adjacent C a b port i (next i) (ring_edges i) active following

theorem same_pair (C : exterior.Coloring Color) (a b : Color)
    (u x v y : Fin 11) (ux : u < x) (xv : x < v) (vy : v < y)
    (au : C (port u) = a ∨ C (port u) = b)
    (ax : C (port x) = a ∨ C (port x) = b)
    (av : C (port v) = a ∨ C (port v) = b)
    (ay : C (port y) = a ∨ C (port y) = b)
    (uv : label C a b port u = label C a b port v)
    (xy : label C a b port x = label C a b port y) :
    label C a b port u = label C a b port x :=
  FacialBoundaryProfile.same_pair StripBoundaryCollar.collar
    StripBoundaryCollar.cyclic StripBoundaryCollar.connected StripBoundaryCollar.planar
      C a b u x v y ux xv vy au ax av ay uv xy

theorem complementary (C : exterior.Coloring Color) (a b c d : Color)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (u x v y : Fin 11) (ux : u < x) (xv : x < v) (vy : v < y)
    (au : C (port u) = a ∨ C (port u) = b)
    (ax : C (port x) = c ∨ C (port x) = d)
    (av : C (port v) = a ∨ C (port v) = b)
    (ay : C (port y) = c ∨ C (port y) = d)
    (uv : label C a b port u = label C a b port v)
    (xy : label C c d port x = label C c d port y) : False :=
  FacialBoundaryProfile.complementary StripBoundaryCollar.collar
    StripBoundaryCollar.cyclic StripBoundaryCollar.connected StripBoundaryCollar.planar
      C a b c d apart u x v y ux xv vy au ax av ay uv xy

/-- A finite-profile choice changes the actual graph exactly as observed
at the ports, and retains one compatible internal witness at that endpoint. -/
theorem joint_phase (C : exterior.Coloring Color) (a b : Color) (bits : ℕ → Bool) :
    ∃ old target : StripBoundaryOperations.partialMap.Coloring Color,
      old.comp StripBoundaryOperations.realization.observe = C ∧
      target.comp StripBoundaryOperations.realization.observe = realize C a b port bits ∧
      Nonempty (History old target) ∧
      StripSourceExtension.ProperBoundary (update C a b port bits) ∧
      ∃ x y, StripPuncturedExtension.r5 StripPartialColouring.holes
        (update C a b port bits) x y := by
  obtain ⟨old,target,first,last,history,proper,restored⟩ :=
    StripBoundaryOperations.joint_phase C a b (choices C a b port bits)
  have observed :
      (fun i => KempeComponentChoices.choose C a b (choices C a b port bits) (port i)) =
        update C a b port bits := funext (readback C a b port bits)
  rw [observed] at proper restored
  exact ⟨old,target,first,last,history,proper,restored⟩

end FourColor.StripBoundaryProfile
