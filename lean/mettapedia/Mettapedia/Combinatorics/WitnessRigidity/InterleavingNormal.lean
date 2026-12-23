import Mettapedia.Combinatorics.WitnessRigidity.InterleavingCross

/-!
# Two orders for resolving one effectivity function
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
abbrev options (a : Profile X) := {u : X → Prop // a u}

instance (a : Profile X) : Nonempty (options a) := ⟨⟨_,a.all⟩⟩

abbrev member {a : Profile X} (s : options a) := {x : X // s.val x}

instance {a : Profile X} (s : options a) : Nonempty (member s) :=
  let ⟨x,hx⟩ := Profile.mem s.property
  ⟨⟨x,hx⟩⟩

/-- Commit to a guarantee and then learn which outcome is realized. -/
def early (a : Profile X) : Tree X :=
  .choose (inferInstance : Nonempty (options a)) fun s =>
    .reveal (inferInstance : Nonempty (member s)) fun x => .done x.val

/-- Learn an unavoidable set and then select a member. -/
def late (a : Profile X) : Tree X :=
  .reveal (inferInstance : Nonempty (options a.dual)) fun s =>
    .choose (inferInstance : Nonempty (member s)) fun x => .done x.val

@[simp] theorem early_profile (a : Profile X) : (early a).summary = a := by
  ext p
  constructor
  · rintro ⟨s,h⟩
    exact a.mono (fun x hx => h ⟨x,hx⟩) s.property
  intro h
  exact ⟨⟨p,h⟩,fun x => x.property⟩

@[simp] theorem late_profile (a : Profile X) : (late a).summary = a := by
  ext p
  constructor
  · intro h
    apply Profile.transversal.mpr
    intro q hq
    obtain ⟨x,hx⟩ := h ⟨q,hq⟩
    exact ⟨x.val,x.property,hx⟩
  intro h s
  obtain ⟨x,hx,hs⟩ := Profile.meet h s.property
  exact ⟨⟨x,hs⟩,hx⟩

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
