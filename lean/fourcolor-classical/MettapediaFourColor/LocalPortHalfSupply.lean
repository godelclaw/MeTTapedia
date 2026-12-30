import MettapediaFourColor.LocalPortHalfReach
/-!
# Geometric selection and terminal components
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}


variable [G.LocallyFinite] {S : V → Prop} {A : Finset V} {a z : V}

/-- Every component reached from a offers a continuation to A
or there is a terminal component. The vertices in A need not
be supplied with colours, edge choices, or a decomposition. -/
def Terminal (R : Data G) (S : V → Prop) (A : Finset V) (a : V) :=
  ∀ ⦃y z⦄, Reach R S a y → Link R S y z → z ∉ A

def Circuit (R : Data G) (S : V → Prop) :=
  ∃ y z, Link R S y z ∧ Reach R S z y

theorem terminal_or_return (R : Data G) (S : V → Prop) (A : Finset V) (start : a ∈ A) :
    (∃ i ∈ A, Reach R S a i ∧ Terminal R S A i) ∨ Circuit R S := by
  classical
  let cone (t : V) := A.filter (Reach R S t)
  have mem (t : V) (h : t ∈ A) : t ∈ cone t := Finset.mem_filter.mpr ⟨h, .refl⟩
  obtain ⟨i, hi, least⟩ := (cone a).exists_min_image (fun z => (cone z).card) ⟨a, mem a start⟩
  obtain ⟨ia, path⟩ := Finset.mem_filter.mp hi
  by_cases done : Terminal R S A i
  · exact .inl ⟨i, ia, path, done⟩
  right
  unfold Terminal at done
  push Not at done
  obtain ⟨y, z, walk, e, za⟩ := done
  have move : Reach R S i z := walk.tail (.inr e)
  have sub : cone z ⊆ cone i := by
    intro w hw
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨u, move.trans v⟩
  have eq := Finset.eq_of_subset_of_card_le sub (least z (Finset.mem_filter.mpr
    ⟨za, path.trans move⟩))
  have iz : i ∈ cone z := eq.symm ▸ mem i ia
  exact ⟨y, z, e, (Finset.mem_filter.mp iz).2.trans walk⟩

theorem circuit_of_supply (ne : A.Nonempty)
    (supply : ∀ a ∈ A, ∃ y z, Reach R S a y ∧ Link R S y z ∧ z ∈ A) :
    Circuit R S := by
  obtain ⟨a, ha⟩ := ne
  rcases terminal_or_return R S A ha with ⟨i, hi, _, stop⟩|done
  · obtain ⟨y, z, p, t, hz⟩ := supply i hi
    exact (stop p t hz).elim
  exact done

theorem Circuit.repair [Finite V] (net : Circuit R S)
    (cuts : Disks R) (atlas : Triple.Atlas R) :
    ∃ h l, G.Adj h l ∧ S h ∧ ∀ p, Defect G h l p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  obtain ⟨y, z, step, path⟩ := net
  obtain ⟨_, h, b, _, _, _, _, e, _, _, sh, _, repair⟩ := step.returning path cuts atlas
  exact ⟨h, b 6, e, sh, repair⟩

/-- A nonempty supply of geometric continuations suffices. Paths,
cycles and the selected edge are all found before receiving p. -/
theorem supply_repair [Finite V] (ne : A.Nonempty)
    (supply : ∀ a ∈ A, ∃ y z, Reach R S a y ∧ Link R S y z ∧ z ∈ A)
    (cuts : Disks R) (atlas : Triple.Atlas R) :
    ∃ h l, G.Adj h l ∧ S h ∧ ∀ p, Defect G h l p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q :=
  (circuit_of_supply ne supply).repair cuts atlas

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
