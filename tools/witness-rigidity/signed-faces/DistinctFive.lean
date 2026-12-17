import SixFloor

/-!
# Five-site hypotheses on sets of distinct words

Projection onto five genuine sites collects equal words by adding the
coefficients in each fibre. At equality the projected set is already
as large as the original family, so no coefficients change.
-/

namespace SignedFaces.Six

open Finset Incidence

def Columns : Prop :=
  open Finset Classical in
  let W := Fin 5 → Fin 3
  let s := fun u : Fin 3 => (u.val : ℚ) - 1
  let Span := fun (T : Finset W) (c : ℚ) =>
    ∃ a : W → ℚ, ∀ X : Fin 5 → ℚ,
      (∑ z ∈ T, a z * ∏ j, (1 + s (z j) * X j)) = (∏ j, X j) + c
  let F := fun z : W => ∀ j, z j ≠ 1
  ∀ (c : ℚ) (T : Finset W), c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3 → Span T c → T.card = 14 →
    (T.filter F).card = 8 ∧
    (∀ z ∈ T, ∀ j, (∀ k, k ≠ j → z k ≠ 1) → z j ≠ 1) ∧
    (∃ j, ∀ u : Fin 3, u ≠ 1 → ∃ z ∈ T, ¬F z ∧ z j = u) ∧
    (∀ j, ∀ u : Fin 3, u ≠ 1 → ((T.filter F).filter fun z => z j = u).card = 4)

def Zero : Prop :=
  open Finset Classical in
  let W := Fin 5 → Fin 3
  let s := fun u : Fin 3 => (u.val : ℚ) - 1
  let F := fun z : W => ∀ j, z j ≠ 1
  let D := fun z : W => univ.filter fun j => z j ≠ 1
  ∀ (T : Finset W) (b : W → ℚ), T.card = 14 →
    (∀ X : Fin 5 → ℚ, (∑ z ∈ T, b z * ∏ j, (1 + s (z j) * X j)) = ∏ j, X j) →
    (∀ j k, j ≠ k → ∑ z ∈ T.filter F, s (z j) * s (z k) = 0) ∧
    (∀ z ∈ T, F z ∨ (D z).card ≤ 2) ∧
    (T.filter fun z => (D z).card = 2).card = 4 ∧
    ((∀ z ∈ T, 0 < (D z).card) →
      (∀ z ∈ T, (D z).card = 1 ∨ (D z).card = 2 →
        ∃ y ∈ T, y ≠ z ∧ D y = D z ∧ (∀ x ∈ T, D x = D z → x = y ∨ x = z) ∧
          (∀ j ∈ D z, s (y j) = -s (z j)) ∧
          ((D z).card = 1 → b z - b y = 1 ∨ b z - b y = -1) ∧
          ((D z).card = 2 → b z = b y)) ∧
      ∃ j, ∃ q : ℚ, ∀ z ∈ T.filter F, b z = q * s (z j))

abbrev V := Words 5
abbrev nz (z : V) := univ.filter fun j => z j ≠ 1
abbrev dense (z : V) := ∀ j, z j ≠ 1
abbrev cut (i : I) (z : Z) : V := fun j => z (i.succAbove j)
def gather (T : Row) (i : I) (b : Z → ℚ) (y : V) :=
  ∑ z ∈ T with cut i z = y, b z

variable {T : Row} {i : I} {c : ℚ} {b : Z → ℚ}

theorem reduce_prod (i : I) (f : I → ℚ) :
    ∏ j ∈ univ.erase i, f j = ∏ k, f (i.succAbove k) := by
  have e : univ.erase i = univ.image i.succAbove := by
    rw [Fin.image_succAbove_univ]
    ext x
    simp
  rw [e, prod_image Fin.succAbove_right_injective.injOn]

theorem collect (e : reduced T i b c) (X : Fin 5 → ℚ) :
    (∑ z ∈ T.image (cut i), gather T i b z * face z X) = (∏ j, X j) + c := by
  have maps : ∀ z ∈ T, cut i z ∈ T.image (cut i) := fun _ hz => mem_image_of_mem _ hz
  have h := e (Fin.insertNth (α := fun _ => ℚ) i 0 X)
  simp_rw [reduce_prod] at h
  calc
    _ = ∑ z ∈ T, b z * face (cut i z) X := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_congr rfl
      intro y _
      rw [gather,sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by simpa [face,cut] using h

theorem gather_eq (inj : Set.InjOn (cut i) ↑T) {z : Z} (hz : z ∈ T) :
    gather T i b (cut i z) = b z := by
  apply sum_eq_single z
  · intro y hy n
    exact (n (inj (mem_filter.mp hy).1 hz (mem_filter.mp hy).2)).elim
  exact fun h => (h (mem_filter.mpr ⟨hz,rfl⟩)).elim

theorem reindex (z : Z) : (nz (cut i z)).image i.succAbove = off i z := by
  ext j
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨i.succAbove_ne k,(mem_support _ _).mpr (mem_filter.mp hk).2⟩
  intro h
  obtain ⟨d,m⟩ := mem_erase.mp h
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq d
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_support _ _).mp m⟩,rfl⟩

theorem size_cut (i : I) (z : Z) : (nz (cut i z)).card = (off i z).card := by
  rw [← reindex,card_image_of_injective _ Fin.succAbove_right_injective]

theorem cut_support (i : I) (z y : Z) : nz (cut i z) = nz (cut i y) ↔ off i z = off i y := by
  rw [← reindex, ← reindex, (image_injective Fin.succAbove_right_injective).eq_iff]

theorem dense_cut (i : I) (z : Z) : dense (cut i z) ↔ Wide i z := by
  refine ⟨fun h j ne => ?_,fun h k => h _ (i.succAbove_ne k)⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h k

theorem cut_top (T : Row) (i : I) : (T.image (cut i)).filter dense = (top T i).image (cut i) := by
  rw [filter_image]
  congr 1
  exact filter_congr fun z _ => dense_cut i z

theorem distinct_patterns (cols : Columns) (atZero : Zero) : Five := by
  intro T i b c hc e
  have sp : Span (T.image (cut i)) c := ⟨gather T i b,collect e⟩
  have l := five c _ hc sp
  refine ⟨l.trans card_image_le,fun s => ?_⟩
  have eq : (T.image (cut i)).card = 14 := le_antisymm (card_image_le.trans s.le) l
  have inj := card_image_iff.mp (eq.trans s.symm)
  have it : Set.InjOn (cut i) ↑(top T i) := inj.mono (filter_subset _ _)
  obtain ⟨eight,gap,clash,half⟩ := cols c _ hc sp eq
  have topEq : (T.image (cut i)).filter (fun z => ∀ j, z j ≠ 1) =
      (top T i).image (cut i) := cut_top T i
  have co (h : c = 0) := atZero _ (gather T i b) eq
    (fun X => (collect e X).trans (by rw [h,add_zero]))
  constructor
  · rw [topEq,card_image_iff.mpr it] at eight
    exact eight
  · intro z hz j ne w
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne.symm
    exact gap (cut i z) (mem_image_of_mem _ hz) k fun r d =>
      w (i.succAbove r) (Fin.succAbove_right_injective.ne d)
  · obtain ⟨k,cl⟩ := clash
    refine ⟨_,i.succAbove_ne k,fun u hu => ?_⟩
    obtain ⟨x,hx,n,d⟩ := cl u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨z,hz,(dense_cut i z).not.mp n,d⟩
  · intro j ne u nu
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    have t := half k u nu
    rw [topEq, filter_image, card_image_iff.mpr (it.mono (filter_subset _ _))] at t
    exact t
  · intro shift j k nj nk d
    obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq nj
    obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq nk
    have t := (co shift).1 p q (fun w => d (congrArg i.succAbove w))
    rw [topEq,sum_image it] at t
    exact t
  · intro shift z hz
    rcases (co shift).2.1 (cut i z) (mem_image_of_mem _ hz) with f|f
    · exact .inl ((dense_cut i z).mp f)
    right
    rw [← size_cut]
    exact f
  · intro shift
    have t := (co shift).2.2.1
    rw [filter_image, card_image_iff.mpr (inj.mono (filter_subset _ _))] at t
    have r : level T i 2 = T.filter fun z => (nz (cut i z)).card = 2 := by
      exact filter_congr fun z _ => by rw [size_cut]
    rw [r]
    exact t
  intro shift none
  obtain ⟨mate,j,q,fact⟩ := (co shift).2.2.2 (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (size_cut i z).symm ▸ none z hz)
  constructor
  · intro z hz d
    rw [← size_cut] at d
    obtain ⟨v,hv,ne,r,u,p,t,l⟩ := mate _ (mem_image_of_mem (cut i) hz) d
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    refine ⟨y,hy,fun w => ne (congrArg (cut i) w),(cut_support i y z).mp r,?_,?_,?_,?_⟩
    · intro x hx ex
      rcases u _ (mem_image_of_mem (cut i) hx) ((cut_support i x z).mpr ex) with b'|b'
      · exact .inl (inj hx hy b')
      exact .inr (inj hx hz b')
    · intro k hk
      rw [← reindex] at hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      exact p m hm
    · intro w
      have g := t ((size_cut i z).trans w)
      rwa [gather_eq inj hz,gather_eq inj hy] at g
    · intro w
      have g := l ((size_cut i z).trans w)
      rwa [gather_eq inj hz,gather_eq inj hy] at g
  refine ⟨_,i.succAbove_ne j,q,fun z hz => ?_⟩
  rw [topEq] at fact
  have x := fact (cut i z) (mem_image_of_mem _ hz)
  rw [gather_eq inj (mem_filter.mp hz).1] at x
  exact x

theorem floor_of_minima (cols : Columns) (atZero : Zero)
    (c : ℚ) (S : Row) (hc : allowed c) (hs : Span S c) : 23 ≤ S.card :=
  floor_of_five (distinct_patterns cols atZero) hc hs

#print axioms floor_of_minima

end SignedFaces.Six
