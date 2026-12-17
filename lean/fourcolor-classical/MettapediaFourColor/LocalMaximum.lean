import MettapediaFourColor.LocalCooling
import MettapediaFourColor.LocalOpt

/-!
# Near a maximum cut

Reversing a matched vertex can cost at most one edge. Reversing a free
vertex costs at most three. Each unstable neighbour then repays one
edge, and triangle-freeness makes these repayments independent.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {x y z : V}

def Peak (G : SimpleGraph V) (p : V → F2) :=
  ∀ r, (edges G p).card ≤ (edges G r).card

theorem peak_exists (G : SimpleGraph V) : ∃ p, Peak G p := by
  obtain ⟨p,_,h⟩ := Finset.univ.exists_min_image (fun p => (edges G p).card)
    Finset.univ_nonempty
  exact ⟨p,fun _ => h _ (Finset.mem_univ _)⟩

omit [Fintype V] in
theorem enter_hot {a : V} (e : G.Adj x y) (d : p x ≠ p y) (h : (req G p).Adj y a) :
    Hot G (turn p x) y := by
  have n : x ≠ a := fun k => d (k.symm ▸ h.2.symm)
  have f : ∀ b c : F2, b ≠ c → b + 1 = c := by decide +kernel
  exact ⟨x,a,⟨e.symm,by rw [turn_off p e.ne.symm]; simp [turn,f _ _ d]⟩,
    ⟨h.1,by rw [turn_off p e.ne.symm,turn_off p n.symm,h.2]⟩,n⟩

omit [Fintype V] in
theorem elsewhere (e : ¬G.Adj x y) (n : y ≠ x) (h : Hot G p y) :
    Hot G (turn p x) y := untouched h n fun a => e a.1

omit [Fintype V] in
theorem remote {a b : V} (l : a ≠ x) (r : b ≠ x) :
    (req G (turn p x)).Adj a b ↔ (req G p).Adj a b := by
  change (G.Adj a b ∧ _ = _) ↔ G.Adj a b ∧ _ = _
  rw [turn_off p l,turn_off p r]

variable [DecidableRel G.Adj]

theorem Peak.stable (g : Geometry G) (h : Peak G p) : Good G p :=
  Local.stable.mpr fun _ l => (drop g l).not_ge (h _)

theorem initial_cost (g : Geometry G) (p : V → F2) (x : V) :
    (edges G (turn p x)).card ≤ (edges G p).card + 3 := by
  let A := (G.neighborFinset x).image (fun i => s(x,i))
  have c : A.card ≤ 3 := Finset.card_image_le.trans_eq
    ((G.card_neighborFinset_eq_degree x).trans (g.cubic _))
  have hit {j : V} (e : G.Adj x j) : s(x,j) ∈ A :=
    Finset.mem_image.mpr ⟨j,(G.mem_neighborFinset _ _).mpr e,rfl⟩
  have sub : edges G (turn p x) ⊆ edges G p ∪ A := by
    rintro ⟨i,j⟩ k
    have d := mem.mp k
    apply Finset.mem_union.mpr
    by_cases u : i = x
    · subst i; exact .inr (hit d.1)
    by_cases v : j = x
    · subst j
      right
      change s(i,x) ∈ A
      rw [Sym2.eq_swap]
      exact (hit d.1.symm)
    exact .inl (mem.mpr ((remote u v).mp d))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left c _))

theorem matched_cost (g : Geometry G) (m : (req G p).Adj x y) :
    (edges G (turn p x)).card ≤ (edges G p).card + 1 := by
  let E := (edges G p).erase s(x,y)
  let A := ((G.neighborFinset x).erase y).image (fun i => s(x,i))
  have c : A.card ≤ 2 := by
    refine Finset.card_image_le.trans ?_
    have h := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr m.1)
    rw [card_neighborFinset_eq_degree,g.cubic] at h
    omega
  have hit {j : V} (e : (req G (turn p x)).Adj x j) : s(x,j) ∈ A :=
    Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr
      ⟨fun a => remove m (a ▸ e),(G.mem_neighborFinset _ _).mpr e.1⟩,rfl⟩
  have sub : edges G (turn p x) ⊆ E ∪ A := by
    rintro ⟨i,j⟩ k
    have d := mem.mp k
    apply Finset.mem_union.mpr
    by_cases u : i = x
    · subst i; exact .inr (hit d)
    by_cases v : j = x
    · subst j
      right
      change s(i,x) ∈ A
      rw [Sym2.eq_swap]
      exact (hit d.symm)
    refine .inl (Finset.mem_erase.mpr ⟨?_,mem.mpr ((remote u v).mp d)⟩)
    intro e
    rcases Sym2.eq_iff.mp e with a|a
    · exact u a.1
    exact v a.2
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b : E.card + 1 = (edges G p).card := Finset.card_erase_add_one (mem.mpr m)
  omega

theorem Peak.no_three (g : Geometry G) (h : Peak G p)
    {a b d : V} (m : (req G p).Adj x a)
    (l : G.Adj x y) (r : G.Adj x z) (n : y ≠ z) (u : y ≠ a) (v : z ≠ a)
    (o : (req G p).Adj y b) (t : (req G p).Adj z d) : False := by
  have s := Peak.stable g h
  have i := enter_hot l (fun e => u (s.unique ⟨l,e⟩ m)) o
  have j := enter_hot r (fun e => v (s.unique ⟨r,e⟩ m)) t
  have k := elsewhere (fun e => g.triangle l e r.symm) n.symm j
  have c := matched_cost g m
  have d1 := drop g i
  have d2 := drop g k
  have d3 := h (turn (turn (turn p x) y) z)
  omega

theorem Peak.exit (g : Geometry G) (h : Peak G p)
    (m : (req G p).Adj x y) : ∃ z, G.Adj x z ∧ Free (req G p) z := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans (g.cubic x))
  have atX : ∀ u, G.Adj x u ↔ u = a ∨ u = b ∨ u = c := by
    intro u
    rw [← mem_neighborFinset,e]
    simp
  by_contra! no
  have ban {u v} (l : G.Adj x u) (r : G.Adj x v) (n : u ≠ v)
      (i : u ≠ y) (j : v ≠ y) : False := by
    obtain ⟨_,f⟩ := not_forall_not.mp (no u l)
    obtain ⟨_,k⟩ := not_forall_not.mp (no v r)
    exact Peak.no_three g h m l r n i j f k
  have a' := (atX a).mpr (.inl rfl)
  have b' := (atX b).mpr (.inr (.inl rfl))
  have c' := (atX c).mpr (.inr (.inr rfl))
  rcases (atX y).mp m.1 with k|k|k <;> subst y
  · exact ban b' c' bc ab.symm ac.symm
  · exact ban a' c' ac ab bc.symm
  exact ban a' b' ab ac bc

end
end FourColor.Augment.Local
