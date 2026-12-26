import MettapediaFourColor.LocalPortChamberCross

/-!
# Seven two-colour choices in the same class

Keep the six spokes in cyclic order. The first three belong to
one pentagon and the last three to the other. The supported pairs
are the union of two rectangles, with common entry (1,4).
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def requests : Fin 7 → Fin 6 × Fin 6 :=
  ![(0,4),(0,5),(1,4),(1,5),(1,3),(2,3),(2,4)]

def cell : Fin 7 → Fin 18 := ![9,8,16,17,11,1,4]

abbrev Offers (P : (W → Ink) → Prop) (z : Fin 6 → W) :=
  ∀ i, ∃ p, P p ∧ PairAt (p ∘ z) (requests i).1 (requests i).2

private theorem cells :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → ¬ Fill w → ∀ i, signature w = signatures (cell i) →
      PairAt w (requests i).1 (requests i).2 := by
  unfold PairAt
  decide +kernel

theorem read_cell (ok : Proper w) (all : ¬ Fill w) (i : Fin 7)
    (sig : signature w = signatures (cell i)) : PairAt w (requests i).1 (requests i).2 := by
  refine reduce (fun v => signature v = signatures (cell i) →
    PairAt v (requests i).1 (requests i).2) ?_ ?_ ok all sig
  · intro x y v ih h
    apply (fixed_pair x y _ _).mp
    apply ih
    by_contra bad
    have r := fixed_entry (w := v) x y (cell i)
    simp [entry,h,bad] at r
  · exact fun x y z t a b => cells x y z t a b i

theorem seven (disk : Divides H z) (cl : Closed H S) (ne : S.Nonempty)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, ¬ Fill (p ∘ z)) :
    Offers (· ∈ S) z := by
  obtain ⟨t,n,eq⟩ := rigid disk cl rim all
  have := Finset.card_pos.mpr ne
  have pos : 0 < t := by omega
  intro i
  have yes : 0 < frequency S z (cell i) := by
    fin_cases i <;> simp [eq,counts,cell] <;> omega
  obtain ⟨p,h,s⟩ := witness yes
  exact ⟨p,h,read_cell (rim p h) (all p h) i s⟩

theorem routes [Finite W] (disk : Divides H z) (ok : Vertex.Proper H p)
    (side : ∀ i, H.Adj (z i) (z (i + 1))) :
    (∃ q, Vertex.Route H p q ∧ Fill (q ∘ z)) ∨ Offers (Vertex.Route H p) z := by
  classical
  let := Fintype.ofFinite W
  by_cases win : ∃ q, Vertex.Route H p q ∧ Fill (q ∘ z)
  · exact .inl win
  push Not at win
  let S := Finset.univ.filter (Vertex.Route H p)
  have path {q} (h : q ∈ S) : Vertex.Route H p q := (Finset.mem_filter.mp h).2
  have cl : Closed H S := ⟨fun _ h => Vertex.route_proper ok (path h),
    fun _ h _ s => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(path h).tail s⟩⟩
  have ne : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  refine .inr fun i => ?_
  obtain ⟨q,h,b⟩ := seven disk cl ne (fun q h j => cl.good q h (side j))
    (fun q h => win q (path h)) i
  exact ⟨q,path h,b⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
