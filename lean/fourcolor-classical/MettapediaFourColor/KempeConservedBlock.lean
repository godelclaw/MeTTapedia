import MettapediaFourColor.KempeChromogramMatching

/-!
# A conserved boundary block retains its own component choices

If every response to one chromogram has the same colour sum on a block,
no chord has exactly one endpoint in that block. Consequently all active
colours in the block can be interchanged together, with every complementary
port retained. The block need not be an interval and its size is arbitrary.

Conservation is a property of the entire response relation. A zero sum at
one current word does not imply this separation.
-/

namespace FourColor.KempeConservedBlock

open Color KempeMatchingChromogram
open scoped BigOperators

variable {n : ℕ}

def total (block : Finset (Fin n)) (c : Fin n → Color) : Color :=
  ∑ i ∈ block, c i

def swap (block : Finset (Fin n)) (c : Fin n → Color) (i : Fin n) : Color :=
  if i ∈ block then EdgePerm.e132 (c i) else c i

private theorem swapped_active (c : Color) (hz : c ≠ 0) (ha : c ≠ c1) :
    EdgePerm.e132 c = c + c1 := by
  cases c <;> simp_all [EdgePerm.apply] <;> rfl

theorem single_crossing_changes_sum (block : Finset (Fin n)) (c : Fin n → Color)
    (a b : Fin n) (ha : a ∈ block) (hb : b ∉ block)
    (hz : c a ≠ 0) (active : c a ≠ c1) :
    total block (KempeIntervalRepair.switch c a b) = total block c + c1 := by
  unfold total
  calc
    ∑ i ∈ block, KempeIntervalRepair.switch c a b i =
        ∑ i ∈ block, (c i + if i = a then c1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have ne : i ≠ b := by intro h; subst i; exact hb hi
      by_cases eq : i = a
      · subst i
        simp only [KempeIntervalRepair.switch, true_or, ↓reduceIte]
        exact swapped_active _ hz active
      · simp [KempeIntervalRepair.switch,eq,ne]
    _ = (∑ i ∈ block, c i) + c1 := by
      rw [Finset.sum_add_distrib]
      simp [ha]

private theorem source_nonzero {c : Fin n → Color} {w : Chromogram}
    (hm : matchg [] (List.ofFn c) w) (i : Fin n) : c i ≠ 0 := by
  intro h
  exact (matchg_notMem_zero (List.ofFn c) [] w hm)
    (by rw [← h]; exact List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- Every chord of this same exterior stays on one side of a conserved block. -/
theorem chords_separated (block : Finset (Fin n)) (c : Fin n → Color)
    (w : Chromogram) (hm : matchg [] (List.ofFn c) w)
    (conserved : ∀ d : Fin n → Color, matchg [] (List.ofFn d) w →
      total block d = total block c) {cs : List (ℕ × ℕ)}
    (hc : chords w = some cs) (ab : ℕ × ℕ) (mem : ab ∈ cs) :
    ∃ ha : ab.1 < n, ∃ hb : ab.2 < n,
      (⟨ab.1,ha⟩ : Fin n) ∈ block ↔ (⟨ab.2,hb⟩ : Fin n) ∈ block := by
  have length : w.length = n := by simpa using matchg_length (List.ofFn c) [] w hm
  obtain ⟨lt,bound⟩ := chords_bounds hc ab mem
  have ha : ab.1 < n := by omega
  have hb : ab.2 < n := by omega
  let a : Fin n := ⟨ab.1,ha⟩
  let b : Fin n := ⟨ab.2,hb⟩
  have pair : KempeChromogramMatching.Pair cs a b := by
    simpa only [KempeChromogramMatching.Pair,a,b,Fin.val_mk,
      min_eq_left (Nat.le_of_lt lt),max_eq_right (Nat.le_of_lt lt)] using mem
  have active_a : c a ≠ c1 := by simpa [a,ha] using (chord_facts hm hc mem).2.2.1
  have active_b : c b ≠ c1 := by simpa [b,hb] using (chord_facts hm hc mem).2.2.2.1
  refine ⟨ha,hb,?_⟩
  change a ∈ block ↔ b ∈ block
  have exclude (x y : Fin n) (hx : x ∈ block) (hy : y ∉ block)
      (ax : c x ≠ c1) (p : KempeChromogramMatching.Pair cs x y) : False := by
    have yes := conserved (KempeIntervalRepair.switch c x y)
      (KempeChromogramMatching.pair_switch hm hc p)
    rw [single_crossing_changes_sum block c x y hx hy (source_nonzero hm x) ax] at yes
    have impossible : (c1 : Color) = 0 := add_left_cancel (yes.trans (add_zero _).symm)
    cases impossible
  constructor
  · intro ha
    by_contra hb
    exact exclude a b ha hb active_a pair
  · intro hb
    by_contra ha
    exact exclude b a hb ha active_b (KempeChromogramMatching.pair_symm pair)

private def mask (p : ℕ → Bool) (len : ℕ) : ℕ :=
  ((List.range len).filter p).foldr (fun i m => 2 ^ i ||| m) 0

private theorem mask_bit (p : ℕ → Bool) (len i : ℕ) :
    (mask p len).testBit i = true ↔ i < len ∧ p i = true := by
  have go (xs : List ℕ) :
      (xs.foldr (fun j m => 2 ^ j ||| m) 0).testBit i = true ↔ i ∈ xs := by
    induction xs with
    | nil => simp
    | cons j xs ih => simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; tauto
  simpa only [mask,List.mem_filter,List.mem_range,decide_eq_true_eq] using
    go ((List.range len).filter p)

/-- A union of whole chords can be switched without changing this chromogram. -/
theorem swap_matches_of_separated (block : Finset (Fin n)) (c : Fin n → Color)
    (w : Chromogram) (hm : matchg [] (List.ofFn c) w)
    {cs : List (ℕ × ℕ)} (hc : chords w = some cs)
    (separated : ∀ ab ∈ cs, ∃ ha : ab.1 < n, ∃ hb : ab.2 < n,
      (⟨ab.1, ha⟩ : Fin n) ∈ block ↔ (⟨ab.2, hb⟩ : Fin n) ∈ block) :
    matchg [] (List.ofFn (swap block c)) w := by
  classical
  have length : w.length = n := by simpa using matchg_length (List.ofFn c) [] w hm
  let selected : ℕ → Bool := fun i =>
    if h : i < n then decide ((⟨i,h⟩ : Fin n) ∈ block ∧ c ⟨i,h⟩ ≠ c1) else false
  let m := mask selected n
  have bit (i : ℕ) : m.testBit i = true ↔
      ∃ h : i < n, (⟨i,h⟩ : Fin n) ∈ block ∧ c ⟨i,h⟩ ≠ c1 := by
    rw [mask_bit]
    by_cases h : i < n <;> simp [selected,h]
  have flip : flipOk m 0 [] w = true := by
    apply flipOk_of_chords hc
    · intro i hi skip
      apply testBit_eq_false_of_not bit
      rintro ⟨bound,_,ha⟩
      have eq : c ⟨i,bound⟩ = c1 := by
        have t := (matchg_getD_skip_iff (List.ofFn c) w [] hm i hi).mp skip
        simpa [bound] using t
      exact ha eq
    · intro ab mem
      obtain ⟨ha,hb,same⟩ := separated ab mem
      apply testBit_eq_of_iff bit
      have aa : c ⟨ab.1,ha⟩ ≠ c1 := by simpa [ha] using (chord_facts hm hc mem).2.2.1
      have bb : c ⟨ab.2,hb⟩ ≠ c1 := by simpa [hb] using (chord_facts hm hc mem).2.2.2.1
      constructor
      · rintro ⟨_,inside,_⟩; exact ⟨hb,same.mp inside,bb⟩
      · rintro ⟨_,inside,_⟩; exact ⟨ha,same.mpr inside,aa⟩
  have accepted := matchg_flip m w (List.ofFn c) 0 [] [] hm flip
  have exact_word : flipFromB m 0 (List.ofFn c) = List.ofFn (swap block c) := by
    apply List.ext_getElem
    · simp [length_flipFrom]
    · intro i hi hi'
      have bound : i < n := by simpa using hi'
      have get := getD_flipFrom m 0 (List.ofFn c) i
      rw [List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ (by simpa using bound)] at get
      simp only [Nat.zero_add,List.getElem_ofFn,List.length_ofFn,bound,↓reduceIte] at get ⊢
      rw [get]
      have bits := bit i
      by_cases inside : (⟨i,bound⟩ : Fin n) ∈ block
      · by_cases active : c ⟨i,bound⟩ = c1
        · have mb : m.testBit i = false := testBit_eq_false_of_not bit (by
            rintro ⟨_,_,hne⟩; exact hne active)
          simp [swap,inside,active,mb,flipC,EdgePerm.apply]
        · have mb : m.testBit i = true := bits.mpr ⟨bound,inside,active⟩
          simp only [swap,ite_eq_left inside,mb,flipC]
          cases c ⟨i,bound⟩ <;> rfl
      · have mb : m.testBit i = false := testBit_eq_false_of_not bit (by
          rintro ⟨_,hin,_⟩; exact inside hin)
        simp [swap,inside,mb,flipC]
  simpa only [List.zipWith_nil_left,exact_word] using accepted

/-- Conservation supplies all internal choices together, retaining the original
chromogram rather than choosing a new exterior matching. -/
theorem swap_matches (block : Finset (Fin n)) (c : Fin n → Color)
    (w : Chromogram) (hm : matchg [] (List.ofFn c) w)
    (conserved : ∀ d : Fin n → Color, matchg [] (List.ofFn d) w →
      total block d = total block c) :
    matchg [] (List.ofFn (swap block c)) w := by
  obtain ⟨cs,hc⟩ := chords_isSome_of_matchg hm
  exact swap_matches_of_separated block c w hm hc
    (chords_separated block c w hm conserved hc)

/-- A conservation law for the whole closed relation supplies the joint switch. -/
theorem swap_mem {P : List Color → Prop} (closed : KempeClosed P)
    (block : Finset (Fin n)) (conserved : ∀ c, P (List.ofFn c) → total block c = 0)
    (c : Fin n → Color) (start : P (List.ofFn c)) : P (List.ofFn (swap block c)) := by
  obtain ⟨_,w,hm,hall⟩ := closed _ start
  exact hall _ (swap_matches block c w hm (fun d hd =>
    (conserved d (hall _ hd)).trans (conserved c start).symm))

def permute (block : Finset (Fin n)) (g : EdgePerm) (c : Fin n → Color)
    (i : Fin n) : Color := if i ∈ block then g (c i) else c i

private theorem conjugate_mem {P : List Color → Prop} (closed : KempeClosed P)
    (block : Finset (Fin n)) (conserved : ∀ c, P (List.ofFn c) → total block c = 0)
    (h g : EdgePerm) (involutive : ∀ c, h (h c) = c)
    (conjugate : ∀ c, h (EdgePerm.e132 (h c)) = g c)
    (c : Fin n → Color) (start : P (List.ofFn c)) :
    P (List.ofFn (permute block g c)) := by
  have globally : P (List.ofFn (h ∘ c)) := by
    simpa only [List.map_ofFn,Function.comp_def] using (closed _ start).1 h
  have locally := swap_mem closed block conserved (h ∘ c) globally
  have back := (closed _ locally).1 h
  have same : h ∘ swap block (h ∘ c) = permute block g c := by
    funext i
    by_cases inside : i ∈ block
    · simpa only [Function.comp_apply,swap,permute,ite_eq_left inside] using conjugate (c i)
    · simp only [Function.comp_apply,swap,permute,ite_eq_right inside,involutive]
  simpa only [List.map_ofFn,← Function.comp_def,same] using back

/-- Every shared palette permutation can be made inside the conserved block
while the complementary colours stay exactly fixed. -/
theorem permute_mem {P : List Color → Prop} (closed : KempeClosed P)
    (block : Finset (Fin n)) (conserved : ∀ c, P (List.ofFn c) → total block c = 0)
    (g : EdgePerm) (c : Fin n → Color) (start : P (List.ofFn c)) :
    P (List.ofFn (permute block g c)) := by
  have two_three (c : Fin n → Color) (h : P (List.ofFn c)) :
      P (List.ofFn (permute block .e132 c)) :=
    swap_mem closed block conserved c h
  have one_two (c : Fin n → Color) (h : P (List.ofFn c)) :
      P (List.ofFn (permute block .e213 c)) :=
    conjugate_mem closed block conserved .e321 .e213
      (by decide +kernel) (by decide +kernel) c h
  have one_three (c : Fin n → Color) (h : P (List.ofFn c)) :
      P (List.ofFn (permute block .e321 c)) :=
    conjugate_mem closed block conserved .e213 .e321
      (by decide +kernel) (by decide +kernel) c h
  have compose (a b : EdgePerm) (c : Fin n → Color) :
      permute block a (permute block b c) = permute block (a*b) c := by
    funext i
    by_cases inside : i ∈ block <;> simp [permute,inside,EdgePerm.mul_apply]
  cases g with
  | e123 =>
      have same : permute block EdgePerm.e123 c = c := by
        funext i
        by_cases inside : i ∈ block
        · simp only [permute,ite_eq_left inside]
          cases c i <;> rfl
        · simp only [permute,ite_eq_right inside]
      simpa only [same] using start
  | e132 => exact two_three c start
  | e213 => exact one_two c start
  | e321 => exact one_three c start
  | e231 => simpa only [compose,show EdgePerm.e213 * .e132 = .e231 from rfl] using
      one_two (permute block .e132 c) (two_three c start)
  | e312 => simpa only [compose,show EdgePerm.e132 * .e213 = .e312 from rfl] using
      two_three (permute block .e213 c) (one_two c start)

end FourColor.KempeConservedBlock
