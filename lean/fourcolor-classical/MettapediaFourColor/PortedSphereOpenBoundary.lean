import MettapediaFourColor.PortedSphereOpen

/-! # The ordered boundary exposed by removing the root cone -/

namespace FourColor.PortedSphereOpen

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Fin 5 → CapData)

def attach (turn : Column) (side : Bool) (u : Vertex M T) (c : Column) : Prop :=
  (PortedSphereAssembly.graph M (filled T)).Adj (embed M T u) (expand M T turn side (.inr c))
instance (turn : Column) (side : Bool) : DecidableRel (attach M T turn side) := fun _ _ =>
  inferInstanceAs (Decidable ((PortedSphereAssembly.graph M (filled T)).Adj _ _))

def boundary (turn : Column) (side : Bool) (c : Column) : Vertex M T × Vertex M T :=
  (.inl (M.ring 0 (rootColumn turn side c+15)),.inl (M.ring 0 (rootColumn turn side c)))

theorem boundary_distinct (turn : Column) (side : Bool) (c : Column) :
    (boundary M T turn side c).1 ≠ (boundary M T turn side c).2 := by
  intro same
  have equal : ((0 : Port),rootColumn turn side c+15) = (0,rootColumn turn side c) :=
    ring_injective M (Sum.inl.inj same)
  exact (by decide +kernel : ∀ c : Column, c+15 ≠ c) _ (congrArg Prod.snd equal)

theorem boundary_adjacent (turn : Column) (side : Bool) (u : Vertex M T) (c : Column) :
    (u = (boundary M T turn side c).1 ∨ u = (boundary M T turn side c).2) ↔
      attach M T turn side u c := by
  rcases u with u | ⟨p,v⟩
  · constructor
    · rintro (same | same)
      · have at_root : u = M.ring 0 (rootColumn turn side c+15) := Sum.inl.inj same
        subst u
        exact ⟨rootColumn turn side c+15,rfl,
          (ConeCapTemplate.rim_attachment _ _).mpr (Or.inr rfl)⟩
      · have at_root : u = M.ring 0 (rootColumn turn side c) := Sum.inl.inj same
        subst u
        exact ⟨rootColumn turn side c,rfl,
          (ConeCapTemplate.rim_attachment _ _).mpr (Or.inl rfl)⟩
    · rintro ⟨d,same,attached⟩
      rcases (ConeCapTemplate.rim_attachment _ _).mp attached with at_root | at_root
      · exact Or.inr (congrArg Sum.inl (same.trans (congrArg (M.ring 0) at_root)))
      · exact Or.inl (congrArg Sum.inl (same.trans (congrArg (M.ring 0) at_root)))
  · simp [boundary,attach,expand,embed,PortedSphereAssembly.child,
      PortedSphereAssembly.graph,PortedSphereAssembly.adjacent,Fin.succ_ne_zero]

theorem template_caps (turn : Column) (side : Bool) (u v : Vertex M T) :
    .inl v ∈ template M T turn side u ↔ (graph M T).Adj u v :=
  template_adjacent M T turn side u (.inl v)
theorem template_row (turn : Column) (side : Bool) (u : Vertex M T) (c : Column) :
    .inr c ∈ template M T turn side u ↔ attach M T turn side u c :=
  template_adjacent M T turn side u (.inr c)

def halfAdmitted (turn : Column) (side : Bool) : HalfVertex M T → HalfVertex M T → Prop
  | .inl u,.inl v => (graph M T).Adj u v
  | .inl u,.inr c | .inr c,.inl u => attach M T turn side u c
  | .inr c,.inr d => d = c+if side then 1 else 15

def halfNext (turn : Column) (side : Bool) : HalfVertex M T → HalfVertex M T → HalfVertex M T
  | .inl u,v => (template M T turn side u).formPerm v
  | .inr c,.inl u => if u = (boundary M T turn side c).1
      then .inl (boundary M T turn side c).2 else .inr (c+if side then 1 else 15)
  | .inr c,.inr _ => .inl (boundary M T turn side c).1
def halfFace (turn : Column) (side : Bool) (e : HalfVertex M T × HalfVertex M T) :
    HalfVertex M T × HalfVertex M T := (e.2,halfNext M T turn side e.2 e.1)

theorem admitted_from_cap (turn : Column) (side : Bool) (u : Vertex M T) (v : HalfVertex M T) :
    halfAdmitted M T turn side (.inl u) v ↔ v ∈ template M T turn side u := by
  rcases v with v | c
  · exact (template_caps M T turn side u v).symm
  · exact (template_row M T turn side u c).symm

theorem half_closed (turn : Column) (side : Bool) (u v : HalfVertex M T)
    (admitted : halfAdmitted M T turn side u v) :
    halfAdmitted M T turn side (halfFace M T turn side (u,v)).1
      (halfFace M T turn side (u,v)).2 := by
  rcases v with v | c
  · apply (admitted_from_cap M T turn side v _).mpr
    apply List.formPerm_apply_mem_of_mem
    rcases u with u | d
    · exact (template_caps M T turn side v u).mpr admitted.symm
    · exact (template_row M T turn side v d).mpr admitted
  · rcases u with u | d
    · rcases (boundary_adjacent M T turn side u c).mpr admitted with rfl | rfl
      · simp only [halfFace,halfNext,ite_true]
        exact (boundary_adjacent M T turn side _ c).mp (Or.inr rfl)
      · simp only [halfFace,halfNext,ite_eq_right (boundary_distinct M T turn side c).symm]
        rfl
    · exact (boundary_adjacent M T turn side _ c).mp (Or.inl rfl)

theorem rootColumn_step : ∀ turn c : Column, ∀ side : Bool,
    rootColumn turn side (c+if side then 1 else 15) = rootColumn turn side c+1 := by decide +kernel

end FourColor.PortedSphereOpen
