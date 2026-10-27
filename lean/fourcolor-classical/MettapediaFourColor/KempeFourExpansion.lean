import MettapediaFourColor.KempeFourFan

/-!
# Expanding a four-neighbour boundary relation

The reverse of four-neighbour elimination replaces two boundary edges by
three and retains the joint hidden colour. A universal repair for the short
interface supplies a universal repair for this expansion. The exterior may
change through its own Kempe relation; no old complete colouring is fixed.

The proof first makes four successive exterior vertices omit a colour, then
uses the old repair against the closed four-neighbour relation. Length,
nonzero edge colours and zero total trace are retained throughout.
-/

namespace FourColor.KempeFourExpansion

open Color KempeBoundarySplit

/-- The inverse relation retains both short edges and all three long edges. -/
def Expand (P : List Color → Prop) (et : List Color) : Prop :=
  ∃ a b c d e t, et = c :: d :: e :: t ∧
    KempeFourFan.Related a b c d e ∧ P (a :: b :: t)

private theorem closed_domain {P : List Color → Prop} (closed : KempeClosed P)
    (n : ℕ) :
    KempeClosed (fun et => P et ∧ et.length = n ∧ (0 : Color) ∉ et ∧ et.sum = 0) := by
  rintro et ⟨hp,hlen,hzero,hsum⟩
  obtain ⟨perms,w,hw,all⟩ := closed et hp
  refine ⟨?_,w,hw,?_⟩
  · intro g
    refine ⟨perms g,by simpa using hlen,?_,?_⟩
    · rintro hz
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hz
      apply hzero
      have eqzero : c = 0 := g.apply_injective (eq.trans g.apply_zero.symm)
      simpa only [eqzero] using hc
    · rw [map_sum,hsum,g.apply_zero]
  · intro es hs
    refine ⟨all es hs,?_,matchg_notMem_zero _ [] _ hs,?_⟩
    · exact (matchg_length _ _ _ hs).symm.trans ((matchg_length _ _ _ hw).trans hlen)
    · have balanced : balanced 0 false w := by
        simpa [hsum,Color.lo] using (matchg_balanced hw).2
      exact sum_eq_zero_of_matchg balanced hs

private theorem short_exists : ∀ c d e : Color,
    c ≠ 0 → d ≠ 0 → e ≠ 0 → KempeFourFan.Ready c d e →
    ∃ a b, KempeFourFan.Related a b c d e := by decide +kernel

/-- Every proper zero-sum long word can be prepared in the same exterior
relation, with a compatible short word. No particular initial short word is
required to survive. -/
theorem prepare {P : List Color → Prop} (closed : KempeClosed P) {n : ℕ}
    (et : List Color) (hlen : et.length = n + 4) (hzero : (0 : Color) ∉ et)
    (hsum : et.sum = 0) (start : P et) :
    ∃ a b c d e t, P (c :: d :: e :: t) ∧
      KempeFourFan.Related a b c d e ∧
      (a :: b :: t).length = n + 3 ∧
      (0 : Color) ∉ a :: b :: t ∧ (a :: b :: t).sum = 0 := by
  let Q := fun es => P es ∧ es.length = n + 4 ∧ (0 : Color) ∉ es ∧ es.sum = 0
  have hQ : KempeClosed Q := closed_domain closed (n + 4)
  obtain ⟨word,hw⟩ : ∃ word : Fin (n+4) → Color, List.ofFn word = et := by
    rw [← hlen]
    exact ⟨et.get,List.ofFn_get et⟩
  have initial : Q (List.ofFn word) := hw.symm ▸ ⟨start,hlen,hzero,hsum⟩
  have hz : ∀ i, word i ≠ 0 := by
    intro i hi
    exact initial.2.2.1 (List.mem_ofFn.mpr ⟨i,hi⟩)
  obtain ⟨ds,prepared,ready⟩ := KempeFourFan.prepare hQ word hz initial
  obtain ⟨hp,hl,hz,hs⟩ := prepared
  obtain ⟨c,d,e,t,eq⟩ : ∃ c d e t, List.ofFn ds = c :: d :: e :: t := by
    cases heq : List.ofFn ds with
    | nil =>
      have hh := congrArg List.length heq
      simp only [List.length_ofFn,List.length_nil] at hh
      omega
    | cons c rest =>
      cases rest with
      | nil =>
        have hh := congrArg List.length heq
        simp only [List.length_ofFn,List.length_cons,List.length_nil] at hh
        omega
      | cons d rest =>
        cases rest with
        | nil =>
          have hh := congrArg List.length heq
          simp only [List.length_ofFn,List.length_cons,List.length_nil] at hh
          omega
        | cons e t => exact ⟨c,d,e,t,rfl⟩
  have h0 : ds 0 = c := by
    simpa [List.ofFn_succ] using congrArg (fun l : List Color => l.headD 0) eq
  have h1 : ds 1 = d := by
    simpa [List.ofFn_succ] using congrArg (fun l : List Color => l.tail.headD 0) eq
  have h2 : ds 2 = e := by
    simpa [List.ofFn_succ] using congrArg (fun l : List Color => l.tail.tail.headD 0) eq
  rw [eq] at hp hl hz hs
  have hz' : c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ (0 : Color) ∉ t := by
    simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using hz
  obtain ⟨a,b,rel⟩ := short_exists c d e hz'.1 hz'.2.1 hz'.2.2.1
    (by simpa only [h0,h1,h2] using ready)
  refine ⟨a,b,c,d,e,t,hp,rel,?_,?_,?_⟩
  · simp only [List.length_cons] at hl ⊢
    omega
  · simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using
      And.intro rel.1 (And.intro rel.2.1 hz'.2.2.2)
  · simpa only [List.sum_cons,← add_assoc,rel.2.2.2.2.2.1] using hs

/-- Universal repair is preserved by the reverse four-neighbour relation.
The intersection with the old piece and the long exterior uses one shared
short/long witness, rather than independent marginal possibilities. -/
theorem repairs {P : List Color → Prop} {n : ℕ}
    (base : Repairs P (n + 3)) : Repairs (Expand P) (n + 4) := by
  intro et hlen hzero hsum outside closed start
  obtain ⟨a,b,c,d,e,t,hp,rel,hl,hz,hs⟩ :=
    prepare closed et hlen hzero hsum start
  obtain ⟨es,inside,a',b',c',d',e',t',eq,rel',outside'⟩ :=
    base (a :: b :: t) hl hz hs (KempeFourFan.Fan outside)
      (KempeFourFan.closed closed) ⟨a,b,c,d,e,t,rfl,rel,hp⟩
  exact ⟨c' :: d' :: e' :: t',⟨a',b',c',d',e',t',rfl,rel',eq ▸ inside⟩,outside'⟩

end FourColor.KempeFourExpansion
