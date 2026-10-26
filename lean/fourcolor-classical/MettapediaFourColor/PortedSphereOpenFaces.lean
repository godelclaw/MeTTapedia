import MettapediaFourColor.PortedSphereOpenBoundary

/-! # Open-disk face rotation inherited from the filled sphere -/

namespace FourColor.PortedSphereOpen

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Fin 5 → CapData)

theorem template_next_commutes (turn : Column) (side : Bool) (u : Vertex M T)
    (v : HalfVertex M T) (member : v ∈ template M T turn side u) :
    (PortedSphereAssembly.rows M (filled T)).next (embed M T u) (expand M T turn side v) =
      expand M T turn side ((template M T turn side u).formPerm v) := by
  change (PortedSphereAssembly.star M (filled T) (embed M T u)).formPerm _ = _
  rw [← template_commutes M T turn side u]
  exact ListRotationTransport.next_map (expand M T turn side)
    (expand_injective M T turn side) _ (template_nodup M T turn side u) v member

theorem half_next_commutes (turn : Column) (side : Bool) (u v : HalfVertex M T)
    (admitted : halfAdmitted M T turn side v u) :
    (PortedSphereAssembly.rows M (filled T)).next
        (expand M T turn side u) (expand M T turn side v) =
      expand M T turn side (halfNext M T turn side u v) := by
  rcases u with u | c
  · apply template_next_commutes
    rcases v with v | d
    · exact (template_caps M T turn side u v).mpr admitted.symm
    · exact (template_row M T turn side u d).mpr admitted
  · let d := rootColumn turn side c
    rcases v with v | e
    · rcases (boundary_adjacent M T turn side v c).mpr admitted with rfl | rfl
      · have reading := PortedSphereAssembly.child_next M (filled T) 0
          (ConeCapTemplate.rim d) (.inr (d+15)) (ConeCapTemplate.rim_members d).1
        rw [show (filled T 0).template = ConeCapTemplate.template from rfl] at reading
        erw [(ConeCapTemplate.rim_turns d).1] at reading
        simpa [expand,halfNext,boundary,embed,PortedSphereAssembly.lift,d] using reading
      · have reading := PortedSphereAssembly.child_next M (filled T) 0
          (ConeCapTemplate.rim d) (.inr d) (ConeCapTemplate.rim_members d).2.1
        rw [show (filled T 0).template = ConeCapTemplate.template from rfl] at reading
        erw [(ConeCapTemplate.rim_turns d).2.1] at reading
        have different := (boundary_distinct M T turn side c).symm
        simp only [halfNext,ite_eq_right different]
        simpa [expand,boundary,embed,PortedSphereAssembly.lift,rootColumn_step,d] using reading
    · have step : rootColumn turn side e+1 = d := by
        change c = e+if side then 1 else 15 at admitted
        dsimp only [d]
        rw [admitted,rootColumn_step]
      have previous : rootColumn turn side e = d+15 := by
        exact (by decide +kernel : ∀ x y : Column, x+1 = y → x = y+15) _ _ step
      have reading := PortedSphereAssembly.child_next M (filled T) 0
        (ConeCapTemplate.rim d) (.inl (ConeCapTemplate.rim (d+15)))
        (ConeCapTemplate.rim_members d).2.2
      rw [show (filled T 0).template = ConeCapTemplate.template from rfl] at reading
      erw [(ConeCapTemplate.rim_turns d).2.2] at reading
      simpa [expand,halfNext,boundary,embed,PortedSphereAssembly.lift,previous,d] using reading

def expandPair (turn : Column) (side : Bool) (e : HalfVertex M T × HalfVertex M T) :
    World M T × World M T := (expand M T turn side e.1,expand M T turn side e.2)

theorem pair_injective (turn : Column) (side : Bool) :
    Function.Injective (expandPair M T turn side) := by
  intro a b same
  exact Prod.ext (expand_injective M T turn side (congrArg Prod.fst same))
    (expand_injective M T turn side (congrArg Prod.snd same))

theorem half_face_commutes (turn : Column) (side : Bool)
    (e : HalfVertex M T × HalfVertex M T) (admitted : halfAdmitted M T turn side e.1 e.2) :
    PortedSphereAssembly.facePair M (filled T) (expandPair M T turn side e) =
      expandPair M T turn side (halfFace M T turn side e) :=
  Prod.ext rfl (half_next_commutes M T turn side e.2 e.1 admitted)

theorem admitted_expands (turn : Column) (side : Bool) (u v : HalfVertex M T)
    (admitted : halfAdmitted M T turn side u v) :
    (PortedSphereAssembly.graph M (filled T)).Adj
      (expand M T turn side u) (expand M T turn side v) := by
  rcases u with u | c
  · rcases v with v | d
    · exact admitted
    · exact admitted
  · rcases v with v | d
    · exact admitted.symm
    · change d = c+if side then 1 else 15 at admitted
      subst d
      change (PortedSphereAssembly.graph M (filled T)).Adj
        (PortedSphereAssembly.child M (filled T) 0 _)
        (PortedSphereAssembly.child M (filled T) 0 _)
      rw [PortedSphereAssembly.child_adj,rootColumn_step]
      exact (ConeCapTemplate.rim_edges _).2

theorem half_triangles (turn : Column) (side : Bool) (u v : HalfVertex M T)
    (admitted : halfAdmitted M T turn side u v) :
    halfFace M T turn side (halfFace M T turn side (halfFace M T turn side (u,v))) = (u,v) := by
  have first := half_closed M T turn side u v admitted
  have second := half_closed M T turn side _ _ first
  apply pair_injective M T turn side
  rw [← half_face_commutes M T turn side _ second,
    ← half_face_commutes M T turn side _ first,
    ← half_face_commutes M T turn side _ admitted]
  exact PortedSphereAssembly.face_cube M (filled T) _ _ (admitted_expands M T turn side u v admitted)

end FourColor.PortedSphereOpen
