import MettapediaFourColor.KempeShortBlock
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
# Closing an adjacent cap in a boundary matching

Adding a cap between two ports closes their existing component when they
are already paired. Otherwise it joins their two former partners. The
resulting matching is obtained by conjugating with one transposition.
Deleting the closed pair then retains the residual boundary matching.

Selections retain the original matching: coherence on the spliced matching
must include the colour choice on the erased original edge. Forgetting
that choice would allow switches that do not lift to original components.
-/

namespace FourColor.KempeCupSplice

open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

variable {α β : Type*} [DecidableEq α]

/-- Pair the cap ports and splice their former partners together. -/
def close (mate : α → α) (a b : α) (x : α) : α :=
  Equiv.swap a (mate b) (mate (Equiv.swap a (mate b) x))

theorem involutive (mate : α → α) (hinv : Function.Involutive mate) (a b : α) :
    Function.Involutive (close mate a b) := by
  intro x
  simp only [close, Equiv.swap_apply_self]
  rw [hinv, Equiv.swap_apply_self]

theorem fixedPointFree (mate : α → α) (hfree : ∀ x, mate x ≠ x) (a b : α) :
    ∀ x, close mate a b x ≠ x := by
  intro x h
  have hs := congrArg (Equiv.swap a (mate b)) h
  simp only [close, Equiv.swap_apply_self] at hs
  exact hfree _ hs

theorem cap_left (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) :
    close mate a b a = b := by
  simp only [close, Equiv.swap_apply_left]
  rw [hinv]
  exact Equiv.swap_apply_of_ne_of_ne hab.symm (hfree b).symm

theorem cap_right (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) :
    close mate a b b = a := by
  have h := congrArg (close mate a b) (cap_left mate hinv hfree a b hab)
  simpa only [(involutive mate hinv a b) a] using h.symm

theorem former_left (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) :
    close mate a b (mate a) = mate b := by
  unfold close
  rw [Equiv.swap_apply_of_ne_of_ne (hfree a) (hinv.injective.ne hab), hinv,
    Equiv.swap_apply_left]

theorem former_right (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) :
    close mate a b (mate b) = mate a := by
  have h := congrArg (close mate a b) (former_left mate hinv hfree a b hab)
  simpa only [(involutive mate hinv a b) (mate a)] using h.symm

theorem unchanged (mate : α → α) (hinv : Function.Involutive mate)
    (a b x : α) (ha : x ≠ a) (hb : x ≠ b)
    (hma : x ≠ mate a) (hmb : x ≠ mate b) :
    close mate a b x = mate x := by
  unfold close
  rw [Equiv.swap_apply_of_ne_of_ne ha hmb]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hma ((hinv x).symm.trans (congrArg mate h))
  · exact hinv.injective.ne hb

theorem edge_cases (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) (x : α) :
    (close mate a b x = mate x ∧ x ≠ a ∧ x ≠ b ∧ mate x ≠ a ∧ mate x ≠ b) ∨
    (x = a ∧ close mate a b x = b) ∨
    (x = b ∧ close mate a b x = a) ∨
    (x = mate a ∧ close mate a b x = mate b) ∨
    (x = mate b ∧ close mate a b x = mate a) := by
  by_cases ha : x = a
  · exact Or.inr (Or.inl ⟨ha, ha ▸ cap_left mate hinv hfree a b hab⟩)
  by_cases hb : x = b
  · exact Or.inr (Or.inr (Or.inl ⟨hb, hb ▸ cap_right mate hinv hfree a b hab⟩))
  by_cases hma : x = mate a
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hma, hma ▸ former_left mate hinv hfree a b hab⟩)))
  by_cases hmb : x = mate b
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hmb, hmb ▸ former_right mate hinv hfree a b hab⟩)))
  refine Or.inl ⟨unchanged mate hinv a b x ha hb hma hmb, ha, hb, ?_, ?_⟩
  · intro h
    exact hma ((hinv x).symm.trans (congrArg mate h))
  · intro h
    exact hmb ((hinv x).symm.trans (congrArg mate h))

/-- A joint observation is constant on each selected original component. -/
def Coherent (mate : α → α) (observation : α → β) : Prop :=
  ∀ x, observation (mate x) = observation x

theorem coherent_close (mate : α → α) (a b : α) (observation : α → β)
    (horiginal : Coherent mate observation) (hcap : observation a = observation b) :
    Coherent (close mate a b) observation := by
  have hs (x) : observation (Equiv.swap a (mate b) x) = observation x :=
    Equiv.apply_swap_eq_self (hcap.trans (horiginal b).symm) x
  intro x
  rw [close, hs, horiginal, hs]

/-- Exact readback keeps the erased original edge's choice. -/
theorem coherent_iff (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b)
    (observation : α → β) :
    (Coherent mate observation ∧ observation a = observation b) ↔
      (Coherent (close mate a b) observation ∧ observation a = observation (mate a)) := by
  constructor
  · rintro ⟨horiginal, hcap⟩
    exact ⟨coherent_close mate a b observation horiginal hcap, (horiginal a).symm⟩
  · rintro ⟨hclosed, hretained⟩
    have hcap : observation a = observation b := by
      simpa only [cap_left mate hinv hfree a b hab] using (hclosed a).symm
    have hpartners : observation (mate b) = observation (mate a) := by
      simpa only [former_left mate hinv hfree a b hab] using hclosed (mate a)
    have hs (x) : observation (Equiv.swap a (mate b) x) = observation x :=
      Equiv.apply_swap_eq_self (hretained.trans hpartners.symm) x
    refine ⟨?_, hcap⟩
    intro x
    have h := hclosed (Equiv.swap a (mate b) x)
    simpa only [close, Equiv.swap_apply_self, hs] using h

/-- Original component edges together with one retained cap connection. -/
def Joined (mate : α → α) (a b x y : α) : Prop :=
  y = mate x ∨ (x = a ∧ y = b)

abbrev Connected (mate : α → α) (a b x y : α) :=
  Relation.EqvGen (Joined mate a b) x y

omit [DecidableEq α] in
theorem observation_constant (mate : α → α) (a b : α) (observation : α → β)
    (hcomponents : Coherent mate observation) (hcap : observation a = observation b)
    {x y : α} (h : Connected mate a b x y) : observation x = observation y := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨rfl, rfl⟩
    · subst y
      exact (hcomponents x).symm
    · exact hcap
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The full component relation is unchanged when the erased edge is retained.
On surviving ports this describes the same paths through the original cap. -/
theorem connected_iff (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b) (x y : α) :
    Connected mate a b x y ↔ Connected (close mate a b) a (mate a) x y := by
  constructor
  · intro h
    let observed := Quot.mk (Joined (close mate a b) a (mate a))
    have hc : Coherent (close mate a b) observed := by
      intro z
      exact (Quot.sound (show Joined (close mate a b) a (mate a) z
        (close mate a b z) from Or.inl rfl)).symm
    have he : observed a = observed (mate a) :=
      Quot.sound (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨ho, hp⟩ := (coherent_iff mate hinv hfree a b hab observed).mpr ⟨hc, he⟩
    exact Quot.eqvGen_exact (observation_constant mate a b observed ho hp h)
  · intro h
    let observed := Quot.mk (Joined mate a b)
    have ho : Coherent mate observed := by
      intro z
      exact (Quot.sound (show Joined mate a b z (mate z) from Or.inl rfl)).symm
    have hp : observed a = observed b := Quot.sound (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨hc, he⟩ := (coherent_iff mate hinv hfree a b hab observed).mp ⟨ho, hp⟩
    exact Quot.eqvGen_exact
      (observation_constant (close mate a b) a (mate a) observed hc he h)

variable {n : ℕ}

theorem adjacent_noncross (a b x y : Fin n) (hadj : b.val = a.val + 1) :
    ¬ ChordsCross a b x y := by
  unfold ChordsCross
  omega

/-- Splicing two neighbouring boundary arcs cannot cross a retained chord. -/
theorem partners_noncross (a b A B x y : Fin n) (hadj : b.val = a.val + 1)
    (ha : ¬ ChordsCross a A x y) (hb : ¬ ChordsCross b B x y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    ¬ ChordsCross A B x y := by
  have xa : x.val ≠ a.val := fun h => hxa (Fin.ext h)
  have xb : x.val ≠ b.val := fun h => hxb (Fin.ext h)
  have ya : y.val ≠ a.val := fun h => hya (Fin.ext h)
  have yb : y.val ≠ b.val := fun h => hyb (Fin.ext h)
  unfold ChordsCross at *
  omega

theorem crossing_left_swap (a b x y : Fin n) :
    ChordsCross b a x y ↔ ChordsCross a b x y := by
  simp only [ChordsCross, min_comm, max_comm]

theorem crossing_right_swap (a b x y : Fin n) :
    ChordsCross a b y x ↔ ChordsCross a b x y := by
  simp only [ChordsCross, min_comm, max_comm]

theorem crossing_symm (a b x y : Fin n) :
    ChordsCross x y a b ↔ ChordsCross a b x y := by
  unfold ChordsCross
  exact or_comm

/-- The cap and all retained components admit the same cyclic embedding. -/
theorem noncrossing (mate : Fin n → Fin n) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (hplanar : IsNoncrossingMatching mate)
    (a b : Fin n) (hadj : b.val = a.val + 1) :
    IsNoncrossingMatching (close mate a b) := by
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have cap := adjacent_noncross a b
  have join (z : Fin n) (ha : z ≠ a) (hb : z ≠ b)
      (hma : mate z ≠ a) (hmb : mate z ≠ b) :
      ¬ ChordsCross (mate a) (mate b) z (mate z) :=
    partners_noncross a b _ _ z _ hadj (hplanar a z) (hplanar b z) ha hb hma hmb
  have same : ¬ ChordsCross (mate a) (mate b) (mate a) (mate b) := by
    unfold ChordsCross
    omega
  have joined (x : Fin n) : ¬ ChordsCross x (close mate a b x) (mate a) (mate b) := by
    rcases edge_cases mate hinv hfree a b hab x with
      ⟨hx, hxa, hxb, hmxa, hmxb⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ |
      ⟨hx0, hx⟩ | ⟨hx0, hx⟩
    · rw [hx]
      exact fun h => join x hxa hxb hmxa hmxb ((crossing_symm ..).mp h)
    · subst x
      rw [hx]
      exact cap _ _ hadj
    · subst x
      rw [hx]
      exact fun h => cap _ _ hadj ((crossing_left_swap ..).mp h)
    · subst x
      rw [hx]
      exact same
    · subst x
      rw [hx]
      exact fun h => same ((crossing_left_swap ..).mp h)
  have original (x y : Fin n) (hya : y ≠ a) (hyb : y ≠ b)
      (hmya : mate y ≠ a) (hmyb : mate y ≠ b) :
      ¬ ChordsCross x (close mate a b x) y (mate y) := by
    rcases edge_cases mate hinv hfree a b hab x with
      ⟨hx, _, _, _, _⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ |
      ⟨hx0, hx⟩ | ⟨hx0, hx⟩
    · rw [hx]
      exact hplanar x y
    · subst x
      rw [hx]
      exact cap _ _ hadj
    · subst x
      rw [hx]
      exact fun h => cap _ _ hadj ((crossing_left_swap ..).mp h)
    · subst x
      rw [hx]
      exact join y hya hyb hmya hmyb
    · subst x
      rw [hx]
      exact fun h => join y hya hyb hmya hmyb ((crossing_left_swap ..).mp h)
  intro x y
  rcases edge_cases mate hinv hfree a b hab y with
    ⟨hy, hya, hyb, hmya, hmyb⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ |
    ⟨hy0, hy⟩ | ⟨hy0, hy⟩
  · rw [hy]
    exact original x y hya hyb hmya hmyb
  · subst y
    rw [hy]
    exact fun h => cap _ _ hadj ((crossing_symm ..).mp h)
  · subst y
    rw [hy]
    exact fun h => cap _ _ hadj
      ((crossing_left_swap a b x (close mate a b x)).mp
        ((crossing_symm b a x (close mate a b x)).mp h))
  · subst y
    rw [hy]
    exact joined x
  · subst y
    rw [hy]
    exact fun h => joined x ((crossing_right_swap ..).mp h)

/-- Closing and deleting an adjacent cap works at every boundary width. -/
theorem delete_cap {k : ℕ} (mate : Fin (2 * k + 2) → Fin (2 * k + 2))
    (hinv : Function.Involutive mate) (hfree : ∀ x, mate x ≠ x)
    (hplanar : IsNoncrossingMatching mate) (t : Fin (2 * k + 1)) :
    ∃ small : Fin (2 * k) → Fin (2 * k),
      (∀ i, KempeShortBlock.skip t (small i) =
        close mate t.castSucc t.succ (KempeShortBlock.skip t i)) ∧
      Function.Involutive small ∧ (∀ i, small i ≠ i) ∧ IsNoncrossingMatching small := by
  apply KempeShortBlock.delete_pair (close mate t.castSucc t.succ)
    (involutive mate hinv _ _) (fixedPointFree mate hfree _ _)
    (noncrossing mate hinv hfree hplanar _ _ rfl) t
  apply cap_left mate hinv hfree
  intro h
  have h := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at h
  omega

theorem skip_parity {k : ℕ} (t : Fin (2 * k + 1)) (i : Fin (2 * k)) :
    (KempeShortBlock.skip t i).val % 2 = i.val % 2 := by
  change (if i.val < t.val then i.val else i.val + 2) % 2 = i.val % 2
  split_ifs <;> omega

/-- Matched endpoints have opposite parity at every boundary width. -/
theorem endpoint_parity (k : ℕ) :
    ∀ (mate : Fin (2 * k) → Fin (2 * k)), Function.Involutive mate →
      (∀ x, mate x ≠ x) → IsNoncrossingMatching mate →
      ∀ x, (mate x).val % 2 ≠ x.val % 2 := by
  induction k with
  | zero => intro mate hinv hfree hplanar x; exact Fin.elim0 x
  | succ k ih =>
    intro mate hinv hfree hplanar x
    obtain ⟨v, _, _, adjacent⟩ := exists_adjacent_within mate hinv hfree hplanar
      Finset.univ (by intros; exact Finset.mem_univ _)
      ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
    let t : Fin (2 * k + 1) := ⟨v.val, by have := (mate v).isLt; omega⟩
    have vt : t.castSucc = v := Fin.ext rfl
    have edge : mate t.castSucc = t.succ := by
      apply Fin.ext
      simpa only [vt, Fin.val_succ] using adjacent
    obtain ⟨small, lift, inv, free, planar⟩ :=
      KempeShortBlock.delete_pair mate hinv hfree hplanar t edge
    by_cases hl : x = t.castSucc
    · subst x
      rw [edge]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    by_cases hr : x = t.succ
    · subst x
      have reverse : mate t.succ = t.castSucc := by rw [← edge, hinv]
      rw [reverse]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    obtain ⟨i, hi⟩ := KempeShortBlock.skip_covers t x hl hr
    rw [← hi, ← lift, skip_parity, skip_parity]
    exact ih small inv free planar i

/-- Cap splicing preserves the opposite-parity invariant. -/
theorem close_parity (mate : Fin n → Fin n)
    (hparity : ∀ x, (mate x).val % 2 ≠ x.val % 2)
    (a b : Fin n) (hadj : b.val = a.val + 1) :
    ∀ x, (close mate a b x).val % 2 ≠ x.val % 2 := by
  have same : a.val % 2 = (mate b).val % 2 := by
    have h := hparity b
    omega
  have hs (x) : (Equiv.swap a (mate b) x).val % 2 = x.val % 2 :=
    Equiv.apply_swap_eq_self (v := fun z : Fin n => z.val % 2) same x
  intro x
  change (Equiv.swap a (mate b) (mate (Equiv.swap a (mate b) x))).val % 2 ≠ x.val % 2
  rw [hs, ← hs x]
  exact hparity _

/-- An even-start cap cannot create an odd-start adjacent pair to its right.
Such a residual corner component was already present in the original matching. -/
theorem right_corner_readback (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ x, mate x ≠ x)
    (hplanar : IsNoncrossingMatching mate)
    (hparity : ∀ x, (mate x).val % 2 ≠ x.val % 2)
    (a b r s : Fin n) (hcap : b.val = a.val + 1) (hright : b.val < r.val)
    (heven : a.val % 2 = 0) (hodd : r.val % 2 = 1) (hcorner : s.val = r.val + 1)
    (hclosed : close mate a b r = s) : mate r = s := by
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  rcases edge_cases mate hinv hfree a b hab r with
    ⟨h, _, _, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
  · exact h.symm.trans hclosed
  · have := congrArg Fin.val h
    omega
  · have := congrArg Fin.val h
    omega
  · have ha : mate a = r := h.symm
    have hb : mate b = s := hp.symm.trans hclosed
    exfalso
    apply hplanar a b
    rw [ha, hb]
    unfold ChordsCross
    omega
  · have ha : mate a = s := hp.symm.trans hclosed
    have parity := hparity a
    rw [ha] at parity
    omega

/-- Successive cap attachments retain the same ordered port domain. -/
def closeMany (mate : α → α) : List (α × α) → α → α
  | [] => mate
  | (a,b) :: caps => closeMany (close mate a b) caps

theorem closeMany_involutive (mate : α → α) (hinv : Function.Involutive mate)
    (caps : List (α × α)) : Function.Involutive (closeMany mate caps) := by
  induction caps generalizing mate with
  | nil => exact hinv
  | cons cap caps ih => exact ih _ (involutive mate hinv cap.1 cap.2)

/-- The guarded corner cannot be manufactured by any finite cap history. -/
theorem corner_history_readback (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ x, mate x ≠ x)
    (hplanar : IsNoncrossingMatching mate)
    (hparity : ∀ x, (mate x).val % 2 ≠ x.val % 2)
    (r s : Fin n) (hodd : r.val % 2 = 1) (hcorner : s.val = r.val + 1)
    (caps : List (Fin n × Fin n))
    (guards : ∀ cap ∈ caps,
      cap.2.val = cap.1.val + 1 ∧ cap.2.val < r.val ∧ cap.1.val % 2 = 0)
    (hclosed : closeMany mate caps r = s) : mate r = s := by
  induction caps generalizing mate with
  | nil => exact hclosed
  | cons cap caps ih =>
    have hc := guards cap (by simp)
    have hnext := ih (close mate cap.1 cap.2)
      (involutive mate hinv _ _) (fixedPointFree mate hfree _ _)
      (noncrossing mate hinv hfree hplanar _ _ hc.1)
      (close_parity mate hparity _ _ hc.1)
      (fun c h => guards c (List.mem_cons_of_mem _ h)) hclosed
    exact right_corner_readback mate hinv hfree hplanar hparity _ _ r s
      hc.1 hc.2.1 hc.2.2 hodd hcorner hnext

/-- The seed partner is also read back to the original component. -/
theorem corner_seed_history (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ x, mate x ≠ x)
    (hplanar : IsNoncrossingMatching mate)
    (hparity : ∀ x, (mate x).val % 2 ≠ x.val % 2)
    (r s : Fin n) (hodd : r.val % 2 = 1) (hcorner : s.val = r.val + 1)
    (caps : List (Fin n × Fin n))
    (guards : ∀ cap ∈ caps,
      cap.2.val = cap.1.val + 1 ∧ cap.2.val < r.val ∧ cap.1.val % 2 = 0)
    (hclosed : closeMany mate caps s = r) : mate s = r := by
  have reverse : closeMany mate caps r = s := by
    rw [← hclosed, closeMany_involutive mate hinv]
  have original := corner_history_readback mate hinv hfree hplanar hparity
    r s hodd hcorner caps guards reverse
  rw [← original, hinv]

end FourColor.KempeCupSplice
