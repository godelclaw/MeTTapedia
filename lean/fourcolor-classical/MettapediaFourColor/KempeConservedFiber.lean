import MettapediaFourColor.KempeConservedBlock

/-!
# Joint matching restriction to a conserved boundary block

Every response of the restricted matching lifts through the same complete
outside word. The complementary ports are retained, and the selected ends
remain paired in the original matching. This is stronger than projecting
two independent marginal sets of boundary possibilities.
-/

namespace FourColor.KempeConservedFiber

open Color KempeMatchingChromogram
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

variable {n m : ℕ}

/-- A literal offset preserves the displayed cyclic chord order. -/
theorem offset_order (embed : Fin m → Fin n) (shift : ℕ)
    (values : ∀ i, (embed i).val = i.val + shift) (a b x y : Fin m) :
    ¬ ChordsCross
      (embed a) (embed x) (embed b) (embed y) →
    ¬ ChordsCross a x b y := by
  simp only [ChordsCross,
    values,min_add_add_right,max_add_add_right,Nat.add_lt_add_iff_right,imp_self]

def fill (block : Finset (Fin n)) (rank : Fin n → Fin m)
    (c : Fin n → Color) (d : Fin m → Color) (i : Fin n) : Color :=
  if i ∈ block then d (rank i) else c i

private theorem nonzero {c : Fin n → Color} {w : Chromogram}
    (hm : matchg [] (List.ofFn c) w) (i : Fin n) : c i ≠ 0 := by
  intro eq
  exact (matchg_notMem_zero _ _ _ hm) (by rw [← eq]; exact List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- Restriction keeps the original word and lifts every matching response.
The two maps specify an ordered block representation, not colouring choices. -/
theorem restrict_matching (block : Finset (Fin n))
    (embed : Fin m → Fin n) (rank : Fin n → Fin m)
    (retract : ∀ i, rank (embed i) = i)
    (inside : ∀ i, embed i ∈ block)
    (captured : ∀ i ∈ block, embed (rank i) = i)
    (order : ∀ a b x y,
      ¬ ChordsCross
        (embed a) (embed x) (embed b) (embed y) →
      ¬ ChordsCross a x b y)
    (c : Fin n → Color) (w : Chromogram) (hm : matchg [] (List.ofFn c) w)
    (conserved : ∀ d : Fin n → Color, matchg [] (List.ofFn d) w →
      KempeConservedBlock.total block d = KempeConservedBlock.total block c) :
    ∃ restricted : Chromogram,
      matchg [] (List.ofFn (c ∘ embed)) restricted ∧
      ∀ et, matchg [] et restricted → ∃ d : Fin m → Color,
        et = List.ofFn d ∧ matchg [] (List.ofFn (fill block rank c d)) w := by
  classical
  obtain ⟨cs,hc⟩ := chords_isSome_of_matchg hm
  have length : w.length = n := by simpa using matchg_length (List.ofFn c) [] w hm
  have bounds : ∀ ab ∈ cs, ab.1 < ab.2 ∧ ab.2 < n := by
    simpa only [length] using chords_bounds hc
  let partner : Fin n → Fin n := KempeChromogramMatching.mate cs
  have inv : Function.Involutive partner :=
    KempeChromogramMatching.mate_involutive (chords_disjoint hc)
  have pair_partner {i j : Fin n} (p : KempeChromogramMatching.Pair cs i j) :
      partner i = j :=
    KempeChromogramMatching.pair_unique (chords_disjoint hc)
      (KempeChromogramMatching.mate_pair ⟨j,p⟩) p
  have fixed (i : Fin n) : partner i = i ↔ c i = c1 := by
    rw [KempeChromogramMatching.mate_fixed (fun ab mem => (bounds ab mem).1),
      KempeChromogramMatching.pair_exists_iff_endpoint bounds]
    simpa using not_congr (chords_endpoints_matchg hm hc i.val (by simp))
  have separates (i : Fin n) : i ∈ block ↔ partner i ∈ block := by
    by_cases eq : partner i = i
    · rw [eq]
    have exists_pair : ∃ j, KempeChromogramMatching.Pair cs i j := by
      by_contra no
      exact eq ((KempeChromogramMatching.mate_fixed
        (fun ab mem => (bounds ab mem).1) i).mpr no)
    have pair := KempeChromogramMatching.mate_pair exists_pair
    obtain ⟨ha,hb,same⟩ := KempeConservedBlock.chords_separated block c w hm conserved hc
      (min i.val (partner i).val,max i.val (partner i).val) pair
    rcases le_total i.val (partner i).val with before | after
    · simpa only [min_eq_left before,max_eq_right before,Fin.eta] using same
    · simpa only [min_eq_right after,max_eq_left after,Fin.eta] using same.symm
  let small : Fin m → Fin m := fun i => rank (partner (embed i))
  have lift (i : Fin m) : embed (small i) = partner (embed i) :=
    captured _ ((separates _).mp (inside i))
  have sinv : Function.Involutive small := by
    intro i
    change rank (partner (embed (small i))) = i
    rw [lift,inv,retract]
  have snoncrossing : Noncrossing small := by
    intro a b
    apply order a b
    rw [lift,lift]
    exact KempeChromogramMatching.mate_noncrossing (chords_nonCrossing hc) (embed a) (embed b)
  have sfixed (i : Fin m) : small i = i ↔ (c ∘ embed) i = c1 := by
    change small i = i ↔ c (embed i) = c1
    rw [← fixed (embed i)]
    constructor
    · intro eq; rw [← lift,eq]
    · intro eq; change rank (partner (embed i)) = i; rw [eq,retract]
  obtain ⟨start,responses⟩ := reconstruct small (c ∘ embed) sinv snoncrossing
    (fun i => nonzero hm (embed i)) sfixed
  refine ⟨gram small (c ∘ embed),start,?_⟩
  intro et accepted
  obtain ⟨selected,coherent,word⟩ := responses et accepted
  let d : Fin m → Color := fun i =>
    if i ∈ selected then EdgePerm.e132 (c (embed i)) else c (embed i)
  let selectedWhole : Finset (Fin n) := Finset.univ.filter fun i =>
    i ∈ block ∧ rank i ∈ selected
  have selected_coherent (i : Fin n) : i ∈ selectedWhole ↔ partner i ∈ selectedWhole := by
    by_cases mem : i ∈ block
    · have other := (separates i).mp mem
      have small_rank : small (rank i) = rank (partner i) := by
        simp only [small,captured i mem]
      simpa only [selectedWhole,Finset.mem_filter,Finset.mem_univ,true_and,mem,other,
        true_and,small_rank] using coherent (rank i)
    · have other : partner i ∉ block := fun h => mem ((separates i).mpr h)
      simp [selectedWhole,mem,other]
  have separated : ∀ ab ∈ cs, ∃ ha : ab.1 < n, ∃ hb : ab.2 < n,
      (⟨ab.1,ha⟩ : Fin n) ∈ selectedWhole ↔ (⟨ab.2,hb⟩ : Fin n) ∈ selectedWhole := by
    intro ab mem
    obtain ⟨lt,hb⟩ := bounds ab mem
    have ha : ab.1 < n := by omega
    let a : Fin n := ⟨ab.1,ha⟩
    let b : Fin n := ⟨ab.2,hb⟩
    have pair : KempeChromogramMatching.Pair cs a b := by
      simpa only [KempeChromogramMatching.Pair,a,b,Fin.val_mk,
        min_eq_left (Nat.le_of_lt lt),max_eq_right (Nat.le_of_lt lt)] using mem
    exact ⟨ha,hb,by simpa only [pair_partner pair] using selected_coherent a⟩
  have whole := KempeConservedBlock.swap_matches_of_separated selectedWhole c w hm hc separated
  have same : KempeConservedBlock.swap selectedWhole c = fill block rank c d := by
    funext i
    by_cases mem : i ∈ block
    · simp only [KempeConservedBlock.swap,fill,selectedWhole,Finset.mem_filter,
        Finset.mem_univ,true_and,mem,true_and,ite_true,d,captured i mem]
    · simp [KempeConservedBlock.swap,fill,selectedWhole,mem]
  exact ⟨d,word.symm,by simpa only [same] using whole⟩

/-- A fibre retains exactly the same cap, including its palette phase.
The complete middle is kept as its witness; no marginal supports are mixed. -/
def fiber (P : List Color → Prop) (block : Finset (Fin n))
    (rank : Fin n → Fin m) (cap : Fin n → Color) (et : List Color) : Prop :=
  ∃ d : Fin m → Color, et = List.ofFn d ∧ P (List.ofFn (fill block rank cap d))

/-- A conserved block has an honest Kempe-closed middle fibre, with one
common complementary field throughout every lifted matching response. -/
theorem fiber_closed {P : List Color → Prop} (closed : KempeClosed P)
    (block : Finset (Fin n))
    (embed : Fin m → Fin n) (rank : Fin n → Fin m)
    (retract : ∀ i, rank (embed i) = i)
    (inside : ∀ i, embed i ∈ block)
    (captured : ∀ i ∈ block, embed (rank i) = i)
    (order : ∀ a b x y,
      ¬ ChordsCross
        (embed a) (embed x) (embed b) (embed y) →
      ¬ ChordsCross a x b y)
    (conserved : ∀ c, P (List.ofFn c) → KempeConservedBlock.total block c = 0)
    (cap : Fin n → Color) : KempeClosed (fiber P block rank cap) := by
  rintro _ ⟨d,rfl,start⟩
  constructor
  · intro h
    refine ⟨h ∘ d,by simp only [List.map_ofFn,Function.comp_def],?_⟩
    have perm := KempeConservedBlock.permute_mem closed block conserved h
      (fill block rank cap d) start
    have same : KempeConservedBlock.permute block h (fill block rank cap d) =
        fill block rank cap (h ∘ d) := by
      funext i
      by_cases mem : i ∈ block <;> simp [fill,KempeConservedBlock.permute,mem]
    simpa only [same] using perm
  · obtain ⟨_,w,hm,hall⟩ := closed _ start
    let current := fill block rank cap d
    have projection : current ∘ embed = d := by
      funext i
      simp [current,fill,inside i,retract i]
    obtain ⟨small,initial,responses⟩ := restrict_matching block embed rank retract
      inside captured order current w hm (fun c hc =>
        (conserved c (hall _ hc)).trans (conserved current start).symm)
    refine ⟨small,by simpa only [projection] using initial,?_⟩
    intro et accepted
    obtain ⟨next,rfl,whole⟩ := responses et accepted
    refine ⟨next,rfl,?_⟩
    have overwrite : fill block rank current next = fill block rank cap next := by
      funext i
      by_cases mem : i ∈ block <;> simp [fill,current,mem]
    exact hall _ (by simpa only [overwrite] using whole)

end FourColor.KempeConservedFiber
