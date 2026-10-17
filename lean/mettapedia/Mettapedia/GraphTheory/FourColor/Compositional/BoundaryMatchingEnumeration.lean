import Mathlib.Data.Finset.Sort

/-! # Exhaustive enumeration of matchings on active boundary contacts

An active contact is paired with another active contact. Inactive contacts
are fixed. Recursively removing one pair enumerates every such matching;
the proof is independent of the number of boundary contacts.
-/
namespace Mettapedia.GraphTheory.FourColor.Compositional.BoundaryMatchingEnumeration

set_option autoImplicit false
variable {A : Type*} [LinearOrder A]

def MatchingOn (active : Finset A) (mate : A → A) : Prop :=
  Function.Involutive mate ∧
    (∀ p ∈ active, mate p ∈ active ∧ mate p ≠ p) ∧
    ∀ p ∉ active, mate p = p

def joinPair (p q : A) (rest : A → A) : A → A :=
  fun a => if a = p then q else if a = q then p else rest a

def enumerate : Nat → List A → List (A → A)
  | _,[] => [id]
  | 0,_::_ => []
  | fuel+1,p::rest => rest.flatMap fun q =>
      (enumerate fuel (rest.erase q)).map (joinPair p q)

private theorem remove_pair (active : Finset A) (mate : A → A)
    (matching : MatchingOn active mate) (p : A) (hp : p ∈ active) :
    let q := mate p
    let rest := fun a => if a = p ∨ a = q then a else mate a
    MatchingOn ((active.erase p).erase q) rest ∧ joinPair p q rest = mate := by
  dsimp
  generalize mp : mate p = q
  have hq : q ∈ active := mp ▸ (matching.2.1 p hp).1
  have qne : q ≠ p := mp ▸ (matching.2.1 p hp).2
  have reverse : mate q = p := by rw [← mp];exact matching.1 p
  have unequal (a : A) (ap : a ≠ p) (aq : a ≠ q) : mate a ≠ p ∧ mate a ≠ q := by
    constructor
    · intro same
      exact aq ((matching.1 a).symm.trans ((congrArg mate same).trans mp))
    · intro same
      exact ap ((matching.1 a).symm.trans ((congrArg mate same).trans reverse))
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro a
      by_cases ap : a = p
      · subst a
        simp
      by_cases aq : a = q
      · subst a
        simp
      have ne := unequal a ap aq
      simp only [ap,aq,or_false,ite_false,ne.1,ne.2]
      exact matching.1 a
    · intro a ha
      obtain ⟨aq,ap,ha⟩ := (show a ≠ q ∧ a ≠ p ∧ a ∈ active from by
        simpa only [Finset.mem_erase,and_assoc] using ha)
      have ne := unequal a ap aq
      have ma := matching.2.1 a ha
      simp only [ap,aq,false_or,or_false,ite_false]
      exact ⟨by simp only [Finset.mem_erase];exact ⟨ne.2,ne.1,ma.1⟩,ma.2⟩
    · intro a ha
      by_cases ap : a = p
      · simp [ap]
      by_cases aq : a = q
      · simp [aq]
      have outside : a ∉ active := fun h => ha
        (Finset.mem_erase.mpr ⟨aq,Finset.mem_erase.mpr ⟨ap,h⟩⟩)
      simp only [ap,aq,false_or,or_false,ite_false,matching.2.2 a outside]
  · funext a
    by_cases ap : a = p
    · subst a
      simp only [joinPair,ite_true,mp]
    by_cases aq : a = q
    · subst a
      simp only [joinPair,qne,ite_false,ite_true,reverse]
    simp only [joinPair,ap,aq,false_or,or_false,ite_false]

/-- The fuel is only a termination parameter; every matching is included
once the fuel bounds the number of active contacts. -/
theorem exhaustive (fuel : Nat) (active : List A) (mate : A → A)
    (nodup : active.Nodup) (size : active.length ≤ fuel)
    (matching : MatchingOn active.toFinset mate) : mate ∈ enumerate fuel active := by
  induction fuel generalizing active mate with
  | zero =>
      have empty : active = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst active
      have same : mate = id := funext fun p => matching.2.2 p (by simp)
      simp [enumerate,same]
  | succ fuel ih =>
      cases active with
      | nil =>
        have same : mate = id := funext fun p => matching.2.2 p (by simp)
        simp [enumerate,same]
      | cons p rest =>
        have hp : p ∈ (p::rest).toFinset := by simp
        let q := mate p
        have hq : q ∈ (p::rest).toFinset := (matching.2.1 p hp).1
        have qne : q ≠ p := (matching.2.1 p hp).2
        have hpnot : p ∉ rest := (List.nodup_cons.mp nodup).1
        have restNodup : rest.Nodup := (List.nodup_cons.mp nodup).2
        have qmem : q ∈ rest := by simpa only [List.mem_toFinset,List.mem_cons,qne,false_or] using hq
        obtain ⟨restMatching,join⟩ := remove_pair (p::rest).toFinset mate matching p hp
        let rem := fun a => if a = p ∨ a = q then a else mate a
        have erased : ((p::rest).toFinset.erase p).erase q = (rest.erase q).toFinset := by
          ext a
          simp only [Finset.mem_erase,List.mem_toFinset,List.mem_cons,restNodup.mem_erase_iff]
          constructor
          · rintro ⟨aq,ap,head | ha⟩
            · exact (ap head).elim
            · exact ⟨aq,ha⟩
          · rintro ⟨aq,ha⟩
            exact ⟨aq,fun ap => hpnot (ap ▸ ha),Or.inr ha⟩
        rw [erased] at restMatching
        have subsize : (rest.erase q).length ≤ fuel := by
          have le : (rest.erase q).length ≤ rest.length := List.length_erase_le
          simp only [List.length_cons] at size
          omega
        have member := ih (rest.erase q) rem (restNodup.erase q) subsize restMatching
        rw [enumerate]
        apply List.mem_flatMap.mpr
        exact ⟨q,qmem,List.mem_map.mpr ⟨rem,member,join⟩⟩

end Mettapedia.GraphTheory.FourColor.Compositional.BoundaryMatchingEnumeration
