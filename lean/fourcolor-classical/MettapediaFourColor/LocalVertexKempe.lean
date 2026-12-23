import MettapediaFourColor.LocalPortFreedom

/-!
# Changing a vertex colouring by Kempe components

For a fixed nonzero Klein difference, its edges are the disjoint
union of the two complementary bichromatic subgraphs. Isolated
vertices count too. Any shift by this difference that is constant
on each component can be implemented one component at a time.
-/
namespace FourColor.Augment.Local.Port.Vertex
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 12
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink} {r i j : W}

def Proper (H : SimpleGraph W) (p : W → Ink) :=
  ∀ ⦃i j⦄, H.Adj i j → p i ≠ p j

def chains (H : SimpleGraph W) (p : W → Ink) (a : Ink) : SimpleGraph W where
  Adj i j := H.Adj i j ∧ p i + p j = a
  symm := by
    constructor
    intro i j e
    exact ⟨e.1.symm,(add_comm _ _).trans e.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def flip (H : SimpleGraph W) (p : W → Ink) (a : Ink) (r i : W) :=
  if (chains H p a).Reachable r i then p i + a else p i

def Step (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ a : Ink, a ≠ 0 ∧ ∃ r, q = flip H p a r

def Route (H : SimpleGraph W) := Relation.ReflTransGen (Step H)

theorem two_colours (e : (chains H p a).Reachable r i) :
    p i = p r ∨ p i = p r + a := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => exact .inl rfl
  | tail _ d ih =>
    exact (show ∀ x y z a : Ink, y + z = a → (y = x ∨ y = x + a) →
      z = x ∨ z = x + a by decide +kernel) _ _ _ _ d.2 ih

theorem flip_at (d : Proper H p) (e : H.Adj i j) :
    flip H p a r i ≠ flip H p a r j ∧
    (p i + p j = a ↔ flip H p a r i + flip H p a r j = a) := by
  have cov (t : p i + p j = a) :
      (chains H p a).Reachable r i ↔ (chains H p a).Reachable r j := by
    have u : (chains H p a).Adj i j := ⟨e,t⟩
    exact ⟨fun h => h.trans u.reachable,fun h => h.trans u.symm.reachable⟩
  unfold flip
  split_ifs with h k k
  · exact (show ∀ x y a : Ink, x ≠ y →
      x+a ≠ y+a ∧ (x+y = a ↔ x+a+(y+a) = a) by decide +kernel) _ _ _ (d e)
  · have ne := fun t => k ((cov t).mp h)
    exact (show ∀ x y a : Ink, x ≠ y → x+y ≠ a →
      x+a ≠ y ∧ (x+y = a ↔ x+a+y = a) by decide +kernel) _ _ _ (d e) ne
  · have ne := fun t => h ((cov t).mpr k)
    exact (show ∀ x y a : Ink, x ≠ y → x+y ≠ a →
      x ≠ y+a ∧ (x+y = a ↔ x+(y+a) = a) by decide +kernel) _ _ _ (d e) ne
  exact ⟨d e,Iff.rfl⟩

theorem flip_proper (d : Proper H p) : Proper H (flip H p a r) :=
  fun _ _ e => (flip_at d e).1

theorem route_proper (d : Proper H p) (t : Route H p q) : Proper H q := by
  induction t with
  | refl => exact d
  | tail _ step ih =>
    obtain ⟨_,_,_,rfl⟩ := step
    exact flip_proper ih

variable [Finite W]

private def pending [Fintype W] (p q : W → Ink) := Finset.univ.filter fun i => p i ≠ q i

theorem translate (d : Proper H p) (nz : a ≠ 0)
    (diff : ∀ i, p i = q i ∨ p i + a = q i)
    (same : ∀ ⦃i j⦄, H.Adj i j → (p i + p j = a ↔ q i + q j = a)) :
    Route H p q := by
  let _ := Fintype.ofFinite W
  induction p using WellFounded.induction (measure (fun p => (pending p q).card)).wf with
  | _ p ih =>
    by_cases ne : ∃ r, p r ≠ q r
    · obtain ⟨r,b⟩ := ne
      have spread (i) (t : (chains H p a).Reachable r i) : p i + a = q i := by
        rw [reachable_iff_reflTransGen] at t
        induction t with
        | refl => exact (diff r).resolve_left b
        | @tail j k _ e h =>
          exact (show ∀ x y z w a : Ink, x+y = a → z+w = a → x+a = z →
            y+a = w by decide +kernel) _ _ _ _ _ e.2 ((same e.1).mp e.2) h
      have sub : pending (flip H p a r) q ⊂ pending p q := by
        simp only [pending,Finset.ssubset_def,Finset.subset_iff,Finset.mem_filter,
          Finset.mem_univ,true_and]
        refine ⟨?_,fun u => u b ?_⟩
        · intro i n
          unfold flip at n
          split at n
          next t => exact False.elim (n (spread i t))
          exact n
        simp [flip,spread r (.refl r)]
      refine .head ⟨a,nz,r,rfl⟩ (ih _ (Finset.card_lt_card sub) (flip_proper d) ?_ ?_)
      · intro i
        unfold flip
        split
        next t => exact .inl (spread i t)
        exact diff i
      exact fun _ _ e => (flip_at d e).2.symm.trans (same e)
    have h : p = q := funext fun i => Classical.byContradiction fun t => ne ⟨i,t⟩
    rw [h]
    exact .refl

/-- If the two paintings have the same edges of difference a, the
differences of the vertex values have one coset modulo {0,a} on
each connected component. Translate by a representative first.
The remaining shifts use only the two colour pairs of difference a. -/
theorem from_support (d : Proper H p) (e : Proper H q) (nz : a ≠ 0)
    (same : ∀ ⦃i j⦄, H.Adj i j → (p i + p j = a ↔ q i + q j = a)) :
    Route H p q := by
  let b : Ink := if a = (0,1) then (1,0) else (0,1)
  have nb : b ≠ 0 := by unfold b; split <;> decide
  have ba : b ≠ a := by
    unfold b
    split
    next t => rw [t]; decide
    next t => exact Ne.symm t
  let outside (i) := p i ≠ q i ∧ p i + a ≠ q i
  have sync (i j) (ij : H.Adj i j) : outside i ↔ outside j :=
    (show ∀ x y z w a : Ink, a ≠ 0 → x ≠ y → z ≠ w → (x+y = a ↔ z+w = a) →
      (x ≠ z ∧ x+a ≠ z ↔ y ≠ w ∧ y+a ≠ w) by decide +kernel)
      _ _ _ _ _ nz (d ij) (e ij) (same ij)
  let t (i) := if outside i then p i + b else p i
  have keep (i j) (ij : H.Adj i j) : t i + t j = p i + p j := by
    simp only [t,sync i j ij]
    split
    · exact (show ∀ x y z : Ink, x+z+(y+z) = x+y by decide +kernel) _ _ _
    rfl
  have first : Route H p t := by
    refine translate d nb ?_ (fun _ _ h => by rw [keep _ _ h])
    intro i
    unfold t
    split
    · exact .inr rfl
    exact .inl rfl
  refine first.trans (translate (route_proper d first) nz ?_
    (fun _ _ h => by rw [keep _ _ h]; exact same h))
  intro i
  unfold t
  split
  next v =>
    exact (show ∀ x y u v : Ink, u ≠ 0 → v ≠ 0 → v ≠ u → x ≠ y → x+u ≠ y →
      x+v = y ∨ x+v+u = y by decide +kernel) _ _ _ _ nz nb ba v.1 v.2
  next v => exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun t => v ⟨h,t⟩

end
end FourColor.Augment.Local.Port.Vertex
