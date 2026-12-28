import Mettapedia.Combinatorics.WitnessRigidity.IsolationWindow

/-!
# One list sharing a successful index for every protected pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead
open scoped Classical

noncomputable section

variable {X Y U J : Type*} [Fintype Y]

/-- Every solution of the first relation admits a gate making the second
a subrelation of the first. -/
def Protected (G : U → Finset (Bits Y)) (A B : Bits Y → Prop) :=
  ∀ y, A y → ∃ u, y ∈ G u ∧ ∀ z ∈ G u, B z → A z

def Together (A B : Bits Y → Prop) (F : J → Finset (Bits Y)) :=
  ∃ k, Success A F k ∧ Success B F k

def DoubleAffine (S : Finset (Bits Y)) :=
  ∃ U V, Affine U ∧ Affine V ∧ S = U ∪ V

def pairs (H : J → Finset (Bits Y)) (i : J × J) := H i.1 ∪ H i.2

theorem common_index {A B : Bits Y → Prop}
    {H : J → Finset (Bits Y)} {k : J}
    (h : Success A H k) (hab : ∀ z ∈ H k, A z ↔ B z) :
    Together A B (pairs H) := by
  have he : Success B H k := by
    obtain ⟨y,⟨hy,hk⟩,hu⟩ := h
    exact ⟨y,⟨(hab _ hk).mp hy,hk⟩,fun z hz => hu z ⟨(hab _ hz.2).mpr hz.1,hz.2⟩⟩
  exact ⟨(k,k),by simpa [Success,pairs] using h,by simpa [Success,pairs] using he⟩

theorem disjoint_index {A : Bits Y → Prop} {H : J → Finset (Bits Y)} {j k : J}
    (h : Success A H j) (hf : ∀ z ∈ H k, ¬ A z) :
    Success A (pairs H) (j,k) := by
  obtain ⟨y,⟨hy,hj⟩,hu⟩ := h
  refine ⟨y,⟨hy,mem_union_left _ hj⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  exact hu z ⟨hz,(mem_union.mp hz').resolve_right (fun hk => hf _ hk hz)⟩

theorem pair_protected (G : U → Finset (Bits Y)) (A B : Bits Y → Prop)
    (H : J → Finset (Bits Y))
    (hi : ∀ R, R = A ∨ R = B → ∀ u v y, R y → y ∈ G u → y ∈ G v →
      ∃ j, Success R H j ∧ H j ⊆ G u ∩ G v)
    (ha : ∃ y, A y) (hb : ∃ y, B y) (hp : Protected G A B) (hq : Protected G B A) :
    Together A B (pairs H) := by
  by_cases he : ∃ y, A y ∧ B y
  · obtain ⟨y,hya,hyb⟩ := he
    obtain ⟨u,hu,hu'⟩ := hp y hya
    obtain ⟨v,hv,hv'⟩ := hq y hyb
    obtain ⟨j,hj,hg⟩ := hi A (.inl rfl) u v y hya hu hv
    apply common_index hj
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp (hg hz)
    exact ⟨hv' z h₂,hu' z h₁⟩
  · obtain ⟨y,hya⟩ := ha
    obtain ⟨z,hzb⟩ := hb
    obtain ⟨u,hu,hu'⟩ := hp y hya
    obtain ⟨v,hv,hv'⟩ := hq z hzb
    obtain ⟨j,hj,hgj⟩ := hi A (.inl rfl) u u y hya hu hu
    obtain ⟨k,hk,hgk⟩ := hi B (.inr rfl) v v z hzb hv hv
    refine ⟨(j,k),disjoint_index hj (fun w hw h =>
      he ⟨w,h,hv' w (mem_inter.mp (hgk hw)).1 h⟩),?_⟩
    have := disjoint_index (k := j) hk (fun w hw h =>
      he ⟨w,hu' w (mem_inter.mp (hgj hw)).1 h,h⟩)
    simpa only [Success,pairs,union_comm] using this

variable [Fintype X] [Fintype U]

abbrev Gated (U : Type*) (n b : ℕ) := U × U × Menu n b

theorem gated {b : ℕ} (R : X → Bits Y → Prop) (G : U → Finset (Bits Y))
    (hg : ∀ u, Affine (G u)) (hx : Fintype.card (X × U × U) ≤ 2^b) :
    ∃ H : Gated U (Fintype.card Y) b → Finset (Bits Y),
      (∀ j, Affine (H j)) ∧ ∀ x u v y, R x y → y ∈ G u → y ∈ G v →
        ∃ j, Success (R x) H j ∧ H j ⊆ G u ∩ G v := by
  let T (a : X × U × U) (y : Bits Y) := R a.1 y ∧ y ∈ G a.2.1 ∩ G a.2.2
  obtain ⟨F,hf,hv⟩ := universal hx T
  refine ⟨fun i => (G i.1 ∩ G i.2.1) ∩ F i.2.2,
    fun j => ((hg _).inter (hg _)).inter (hf _),?_⟩
  intro x u v y hy hu hw
  obtain ⟨k,hk⟩ := hv (x,u,v) ⟨y,hy,mem_inter.mpr ⟨hu,hw⟩⟩
  exact ⟨(u,v,k),by simpa [Success,T,and_assoc] using hk,inter_subset_left⟩

theorem paired {b : ℕ} (R : X → Bits Y → Prop) (G : U → Finset (Bits Y))
    (hg : ∀ u, Affine (G u)) (hx : Fintype.card (X × U × U) ≤ 2^b) :
    ∃ F : Gated U (Fintype.card Y) b × Gated U (Fintype.card Y) b → Finset (Bits Y),
      (∀ j, DoubleAffine (F j)) ∧
        ∀ x z, (∃ y, R x y) → (∃ y, R z y) →
          Protected G (R x) (R z) → Protected G (R z) (R x) →
            Together (R x) (R z) F := by
  obtain ⟨H,ha,hi⟩ := gated R G hg hx
  refine ⟨pairs H,fun j => ⟨_,_,ha j.1,ha j.2,rfl⟩,?_⟩
  intro x z
  apply pair_protected
  rintro _ (rfl|rfl)
  · exact hi x
  · exact hi z

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
