import MettapediaFourColor.SeparatedPaletteRepair

/-!
# Separator geometry supplies simultaneous palette compatibility

Regions in different components of the actual separator complement cannot
approach each other without crossing the separator. If every prescribed
vertex is at least four edges from it, the regions are eight edges apart.
This supplies the disjoint interpolation supports used by the joint repair.

The result applies to a supplied three-coloured flat patch. It does not
assert that an arbitrary odd-degree core supplies such a patch.
-/
namespace FourColor.SeparatedPaletteSupply
open SimpleGraph TriangularColourFlux
open JunctionStripPatterns (Phase permutation)
noncomputable section

variable {V : Type*} (G : SimpleGraph V) (separator : Set V)

private theorem avoiding_walk {a b : V} (p : G.Walk a b) :
    ∀ (ha : a ∉ separator) (hb : b ∉ separator),
      (∀ v ∈ p.support, v ∉ separator) →
      (G.induce separatorᶜ).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil =>
    intro ha hb _
    exact Reachable.refl _
  | @cons a z b edge tail ih =>
    intro ha hb avoid
    have hz : z ∉ separator := avoid z
      (List.mem_cons_of_mem a tail.start_mem_support)
    have lifted : (G.induce separatorᶜ).Adj ⟨a,ha⟩ ⟨z,hz⟩ := edge
    exact lifted.reachable.trans (ih hz hb
      (fun v member => avoid v (List.mem_cons_of_mem a member)))

theorem between_components (connected : G.Connected) {a b : V}
    (ha : a ∉ separator) (hb : b ∉ separator)
    (different : ¬(G.induce separatorᶜ).Reachable ⟨a,ha⟩ ⟨b,hb⟩)
    (r : ℕ) (left : ∀ s ∈ separator, r ≤ G.dist a s)
    (right : ∀ s ∈ separator, r ≤ G.dist b s) : 2*r ≤ G.dist a b := by
  obtain ⟨p,shortest⟩ := connected.exists_walk_length_eq_dist a b
  have crossing : ∃ s, s ∈ p.support ∧ s ∈ separator := by
    by_contra absent
    exact different (avoiding_walk G separator p ha hb
      (fun v member inside => absent ⟨v,member,inside⟩))
  obtain ⟨s,member,inside⟩ := crossing
  obtain ⟨q,t,decomp⟩ := Walk.mem_support_iff_exists_append.mp member
  have first := G.dist_le q
  have second := G.dist_le t.reverse
  have low := left s inside
  have high := right s inside
  have lengths := congrArg Walk.length decomp
  simp only [Walk.length_append] at lengths
  simp only [Walk.length_reverse] at second
  omega

variable {I : Type*} (connected : G.Connected)
  (regions : I → Finset V) (nonempty : ∀ i, (regions i).Nonempty)
  (outside : ∀ i, ∀ v ∈ regions i, v ∉ separator)
  (margin : ∀ i, ∀ v ∈ regions i, ∀ s ∈ separator, 4 ≤ G.dist v s)
  (components : ∀ i j, i ≠ j → ∀ a (ha : a ∈ regions i) b (hb : b ∈ regions j),
    ¬(G.induce separatorᶜ).Reachable ⟨a,outside i a ha⟩ ⟨b,outside j b hb⟩)

include connected margin components in
theorem supplied_separation :
    ∀ i j, i ≠ j → ∀ a ∈ regions i, ∀ b ∈ regions j, 8 ≤ G.dist a b := by
  intro i j different a ha b hb
  exact between_components G separator connected (outside i a ha) (outside j b hb)
    (components i j different a ha b hb) 4 (margin i a ha) (margin j b hb)

/-- No independently selected port marginals occur: every prescribed
palette is reconstructed by this one complete colouring. -/
def colouring (source : G.Coloring Hue) (palettes : I → Phase) : G.Coloring Colour :=
  SeparatedPaletteRepair.colouring G connected regions nonempty
    (supplied_separation G separator connected regions outside margin components) source palettes

theorem boundary_contract (source : G.Coloring Hue) (palettes : I → Phase)
    (i : I) {v : V} (member : v ∈ regions i) :
    colouring G separator connected regions nonempty outside margin components source palettes v =
      (permutation (palettes i) (source v)).castSucc :=
  SeparatedPaletteRepair.boundary_contract G connected regions nonempty
    (supplied_separation G separator connected regions outside margin components)
    source palettes i member

end
end FourColor.SeparatedPaletteSupply
