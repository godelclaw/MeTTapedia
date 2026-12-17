import MettapediaFourColor.LocalStrict

/-!
# Localizing a sweep through completed cycles

When every edge crossing the section belongs to the target matching,
no turn can enter the completed region. Restoring the original signs
there gives a competitor to the maximum cut. Only the crossing edges
can affect the comparison, giving a bound on the number of turns.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G N : SimpleGraph V} {p q r : V → F2}
  {S : Finset V} {w k : ℕ} {c : V}

def splice (S : Finset V) (q p : V → F2) (i : V) := if i ∈ S then q i else p i

def Sealed (G N : SimpleGraph V) (S : Finset V) :=
  ∀ i j, G.Adj i j → i ∈ S → j ∉ S → N.Adj i j

def NearSection (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) :=
  ∀ i j, G.Adj i j → i ∈ S → j ∉ S → G.dist c j ≤ k

omit [Fintype V] in
theorem Sealed.hold (d : Sealed G N S) (t : State G N q) (l : Cool G (splice S q p) r) :
    ∀ x ∈ S, r x = q x := by
  induction l with
  | refl => intro x e; simp [splice,e]
  | @tail a b _ i ih =>
    obtain ⟨x,⟨j,l,h,u,n⟩,rfl⟩ := i
    have out : x ∉ S := by
      intro hx
      have m (y) (e : (req G a).Adj x y) : N.Adj x y := by
        by_cases f : y ∈ S
        · exact forced t ⟨e.1,by rw [← ih _ hx,← ih _ f]; exact e.2⟩
        exact d x y e.1 hx f
      exact n (t.unique (m j h) (m l u))
    intro y hy
    rw [turn_off a (fun z : y = x => out (z ▸ hy)),ih y hy]

theorem Peak.seam_energy (peak : Peak G p) (e : Seam G w S)
    (fix : ∀ i ∈ S, r i = q i) :
    (edges G (splice S q p)).card ≤ (edges G r).card + 2*w := by
  let A := edges G (splice S q p)
  let B := edges G (splice S p r)
  let C := edges G p
  let D := edges G r
  obtain ⟨E,k,h⟩ := e
  have cmp (i j) (z : G.Adj i j) (n : s(i,j) ∉ E) :
      (s(i,j) ∈ A ↔ s(i,j) ∈ C) ∧ (s(i,j) ∈ B ↔ s(i,j) ∈ D) ∨
      (s(i,j) ∈ A ↔ s(i,j) ∈ D) ∧ (s(i,j) ∈ B ↔ s(i,j) ∈ C) := by
    have swap (U : Finset V) (a b f : V → F2) (x : splice U a b i = f i)
        (y : splice U a b j = f j) :
        s(i,j) ∈ edges G (splice U a b) ↔ s(i,j) ∈ edges G f := by
      rw [mem,mem]
      change (_ ∧ splice U a b i = splice U a b j) ↔ _ ∧ f i = f j
      rw [x,y]
    by_cases u : i ∈ S
    · have v : j ∈ S := Classical.byContradiction fun m => n (h i j ⟨z,u,m⟩)
      exact .inr ⟨swap S q p r (by simp [splice,u,fix i u]) (by simp [splice,v,fix j v]),
        swap S p r p (by simp [splice,u]) (by simp [splice,v])⟩
    have v : j ∉ S := fun m => n (by rw [Sym2.eq_swap]; exact h j i ⟨z.symm,m,u⟩)
    exact .inl ⟨swap S q p p (by simp [splice,u]) (by simp [splice,v]),
      swap S p r r (by simp [splice,u]) (by simp [splice,v])⟩
  have upper : A ∪ B ⊆ C ∪ D ∪ E := by
    rintro ⟨i,j⟩ b
    apply Finset.mem_union.mpr
    apply or_iff_not_imp_right.mpr
    intro n
    have a := Finset.mem_union.mp b
    have z : G.Adj i j := a.elim (fun v => (mem.mp v).1) (fun v => (mem.mp v).1)
    apply Finset.mem_union.mpr
    rcases cmp i j z n with f|f
    · exact a.imp f.1.mp f.2.mp
    exact (a.imp f.1.mp f.2.mp).symm
  have lower : A ∩ B ⊆ C ∩ D ∪ E := by
    rintro ⟨i,j⟩ b
    apply Finset.mem_union.mpr
    apply or_iff_not_imp_right.mpr
    intro n
    obtain ⟨a,m⟩ := Finset.mem_inter.mp b
    apply Finset.mem_inter.mpr
    rcases cmp i j (mem.mp a).1 n with f|f
    · exact ⟨f.1.mp a,f.2.mp m⟩
    exact ⟨f.2.mp m,f.1.mp a⟩
  have le : C.card ≤ B.card := peak _
  have x := (Finset.card_le_card upper).trans (Finset.card_union_le _ _)
  have y := (Finset.card_le_card lower).trans (Finset.card_union_le _ _)
  have m := Finset.card_union_add_card_inter A B
  have u := Finset.card_union_add_card_inter C D
  change E.card ≤ w at k
  change A.card ≤ D.card + 2*w
  omega

variable [DecidableRel G.Adj]

theorem Sealed.propagation (g : Geometry G) (d : Sealed G N S) (t : State G N q)
    (peak : Peak G p) (e : NearSection G S c k) (l : Cool G (splice S q p) r) :
    ∀ x, r x ≠ splice S q p x →
      G.dist c x + (edges G r).card ≤ k + (edges G (splice S q p)).card := by
  induction l with
  | refl => exact fun _ n => (n rfl).elim
  | @tail a b path i ih =>
    obtain ⟨x,h,rfl⟩ := i
    have low := drop g h
    intro y ne
    by_cases changed : a y ≠ splice S q p y
    · have := ih y changed
      omega
    have eq : y = x := Classical.byContradiction fun z =>
      ne ((turn_off _ z).trans (not_not.mp changed))
    subst y
    have out : x ∉ S := fun u => ne ((d.hold t (.tail path ⟨x,h,rfl⟩) x u).trans
      (by simp [splice,u]))
    obtain ⟨j,m,f,v,n⟩ := h
    have old := not_not.mp changed
    have le : (edges G a).card ≤ (edges G (splice S q p)).card := by
      clear ne low ih changed f v old
      induction path with
      | refl => exact le_rfl
      | tail _ i k =>
        obtain ⟨_,u,rfl⟩ := i
        exact (drop g u).le.trans k
    by_cases done : G.dist c x + (edges G (turn a x)).card ≤ k + (edges G (splice S q p)).card
    · exact done
    have compulsory (z : V) (u : (req G a).Adj x z) : (req G p).Adj x z := by
      have outside : z ∉ S := fun hz => by
        have := e z x u.1.symm hz out
        omega
      have still : a z = splice S q p z := by
        by_contra no
        have := ih _ no
        have jx := next_dist g (le_refl (G.dist c z)) u.1.symm
        omega
      exact ⟨u.1,by simpa only [old,still,splice,ite_eq_right out,ite_eq_right outside] using u.2⟩
    exact (n ((peak.stable g).unique (compulsory _ f) (compulsory _ v))).elim

theorem Sealed.localized (g : Geometry G) (d : Sealed G N S) (t : State G N q)
    (peak : Peak G p) (seam : Seam G w S) (l : Cool G (splice S q p) r)
    (e : NearSection G S c k) :
    ∀ x, r x ≠ splice S q p x → G.dist c x ≤ k + 2*w := by
  have a := peak.seam_energy seam (d.hold t l)
  intro x n
  have b := d.propagation g t peak e l x n
  omega

end
end FourColor.Augment.Local
