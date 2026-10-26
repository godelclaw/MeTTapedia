import MettapediaFourColor.PortedSphereGeometry
import MettapediaFourColor.ConeCapTemplate

/-!
# Exposing one mesh frontier

Fill five holes with independently certified disks and the root hole with
a geometric cone. Removing that cone exposes one ordered boundary. The
root parameter rotates its column order; it does not choose a colouring.
All nonboundary stars are inherited from the same spherical assembly.
-/

namespace FourColor.PortedSphereOpen

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

abbrev CapData := AnnularCapData.Certified
variable (M : PortedSphereData.Certified) (T : Fin 5 → CapData)

abbrev filled : Port → CapData := Fin.cases ConeCapTemplate.certified T
abbrev Vertex := Core M.toRaw ⊕ ((p : Fin 5) × Fin (T p).size)
abbrev HalfVertex := Vertex M T ⊕ Column
abbrev World := PortedSphereAssembly.Vertex M (filled T)

def embed : Vertex M T → World M T
  | .inl u => .inl u
  | .inr ⟨p,v⟩ => PortedSphereAssembly.child M (filled T) p.succ v
def apex : World M T := PortedSphereAssembly.child M (filled T) 0 0

def rootColumn (turn : Column) (side : Bool) (c : Column) : Column :=
  turn-ConeCapTemplate.facing side c
def expand (turn : Column) (side : Bool) : HalfVertex M T → World M T
  | .inl v => embed M T v
  | .inr c => PortedSphereAssembly.child M (filled T) 0
      (ConeCapTemplate.rim (rootColumn turn side c))

def retractCap (turn : Column) (side : Bool) :
    (p : Port) → Fin (filled T p).size → HalfVertex M T :=
  Fin.cases (fun v => if v=0 then .inr 0 else
    .inr (ConeCapTemplate.facing side (turn-ConeCapTemplate.column v)))
    (fun p v => .inl (.inr ⟨p,v⟩))
def retract (turn : Column) (side : Bool) : World M T → HalfVertex M T
  | .inl u => .inl (.inl u)
  | .inr ⟨p,v⟩ => retractCap M T turn side p v

theorem column_cancel : ∀ turn c : Column, ∀ side : Bool,
    ConeCapTemplate.facing side (turn-rootColumn turn side c) = c := by decide +kernel
theorem column_cancel' : ∀ turn c : Column, ∀ side : Bool,
    rootColumn turn side (ConeCapTemplate.facing side (turn-c)) = c := by decide +kernel

theorem retract_expand (turn : Column) (side : Bool) (v : HalfVertex M T) :
    retract M T turn side (expand M T turn side v) = v := by
  rcases v with (u | ⟨p,v⟩) | c
  · rfl
  · rfl
  · simp only [expand,PortedSphereAssembly.child,retract,retractCap,filled,Fin.cases_zero,
      ConeCapTemplate.rim_nonzero,ite_false,ConeCapTemplate.column_rim,column_cancel]
    split
    · rename_i same
      exact (ConeCapTemplate.rim_nonzero _ same).elim
    · rfl

theorem expand_injective (turn : Column) (side : Bool) :
    Function.Injective (expand M T turn side) :=
  Function.LeftInverse.injective (retract_expand M T turn side)

theorem embed_injective : Function.Injective (embed M T) := by
  intro u v same
  exact Sum.inl.inj (expand_injective M T 0 false same)

theorem expand_retract (turn : Column) (side : Bool) (v : World M T) :
    expand M T turn side (retract M T turn side v) = v ∨ v = apex M T := by
  rcases v with u | ⟨p,v⟩
  · exact Or.inl rfl
  · cases p using Fin.cases with
    | zero =>
      by_cases at_apex : v = 0
      · subst v
        exact Or.inr rfl
      · apply Or.inl
        simp only [retract,retractCap,Fin.cases_zero,if_neg at_apex,expand,column_cancel']
        exact congrArg (PortedSphereAssembly.child M (filled T) 0)
          (ConeCapTemplate.rim_column v at_apex)
    | succ p => exact Or.inl rfl

theorem apex_not_adjacent (u : Vertex M T) :
    ¬(PortedSphereAssembly.graph M (filled T)).Adj (embed M T u) (apex M T) := by
  rcases u with u | ⟨p,v⟩
  · rintro ⟨c,_,attached⟩
    exact ConeCapTemplate.apex_unattached c attached
  · simp [embed,apex,PortedSphereAssembly.child,PortedSphereAssembly.graph,
      PortedSphereAssembly.adjacent,Fin.succ_ne_zero]

def graph : SimpleGraph (Vertex M T) := (PortedSphereAssembly.graph M (filled T)).comap (embed M T)
instance : DecidableRel (graph M T).Adj := inferInstanceAs
  (DecidableRel (fun u v => (PortedSphereAssembly.graph M (filled T)).Adj (embed M T u) (embed M T v)))

def template (turn : Column) (side : Bool) (u : Vertex M T) : List (HalfVertex M T) :=
  (PortedSphereAssembly.star M (filled T) (embed M T u)).map (retract M T turn side)

theorem template_commutes (turn : Column) (side : Bool) (u : Vertex M T) :
    (template M T turn side u).map (expand M T turn side) =
      PortedSphereAssembly.star M (filled T) (embed M T u) := by
  unfold template
  rw [List.map_map]
  have pointwise : ∀ v ∈ PortedSphereAssembly.star M (filled T) (embed M T u),
      expand M T turn side (retract M T turn side v) = v := by
    intro v member
    rcases expand_retract M T turn side v with same | at_apex
    · exact same
    · subst v
      exact (apex_not_adjacent M T u
        ((PortedSphereAssembly.star_adjacent M (filled T) _ _).mp member)).elim
  exact (List.map_congr_left pointwise).trans (List.map_id _)

theorem template_nodup (turn : Column) (side : Bool) (u : Vertex M T) :
    (template M T turn side u).Nodup := by
  have distinct := PortedSphereAssembly.star_nodup M (filled T) (embed M T u)
  rw [← template_commutes M T turn side u] at distinct
  exact distinct.of_map

theorem template_adjacent (turn : Column) (side : Bool) (u : Vertex M T) (v : HalfVertex M T) :
    v ∈ template M T turn side u ↔
      (PortedSphereAssembly.graph M (filled T)).Adj (embed M T u) (expand M T turn side v) := by
  rw [← List.mem_map_of_injective (expand_injective M T turn side),template_commutes,
    PortedSphereAssembly.star_adjacent]

end FourColor.PortedSphereOpen
